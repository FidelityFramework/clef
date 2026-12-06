$ErrorActionPreference = 'Stop'
$clef = 'C:\wk\ClefWorkspace\Composer\.artifacts\clef.exe'

$pass = 0; $fail = 0

function Run-Test {
    param([string]$Name, [string]$Code, [int]$ExpectExit, [string]$MustMatchMlir, [string]$MustNotMatchMlir = "")
    $srcPath = Join-Path $env:TEMP "$Name.clef"
    $mlirPath = Join-Path $env:TEMP "$Name.mlir"
    $exePath = Join-Path $env:TEMP "$Name.exe"
    Set-Content -Path $srcPath -Value $Code -Encoding utf8
    $null = & $clef compile --emit-ir -o $mlirPath $srcPath 2>&1
    if ($LASTEXITCODE -ne 0) {
        Write-Host "[RED] $Name :: emit-ir failed"
        $script:fail++
        Remove-Item $srcPath, $mlirPath, $exePath -Force -ErrorAction SilentlyContinue
        return
    }
    $mlir = Get-Content $mlirPath -Raw
    if ($MustMatchMlir -ne "" -and ($mlir -notmatch $MustMatchMlir)) {
        Write-Host "[RED] $Name :: MLIR missing expected pattern '$MustMatchMlir'"
        $script:fail++
        Remove-Item $srcPath, $mlirPath, $exePath -Force -ErrorAction SilentlyContinue
        return
    }
    if ($MustNotMatchMlir -ne "" -and ($mlir -match $MustNotMatchMlir)) {
        Write-Host "[RED] $Name :: MLIR unexpectedly matched '$MustNotMatchMlir'"
        $script:fail++
        Remove-Item $srcPath, $mlirPath, $exePath -Force -ErrorAction SilentlyContinue
        return
    }
    $null = & $clef compile -o $exePath $srcPath 2>&1
    if ($LASTEXITCODE -ne 0) {
        Write-Host "[RED] $Name :: native compile failed"
        $script:fail++
        Remove-Item $srcPath, $mlirPath, $exePath -Force -ErrorAction SilentlyContinue
        return
    }
    & $exePath
    $rc = $LASTEXITCODE
    Remove-Item $srcPath, $mlirPath, $exePath -Force -ErrorAction SilentlyContinue
    if ($rc -eq $ExpectExit) {
        Write-Host "[GREEN] $Name (exit=$rc, MLIR verified)"
        $script:pass++
    } else {
        Write-Host "[RED] $Name :: exit=$rc (expected $ExpectExit)"
        $script:fail++
    }
}

# 1. Local octet array with UTF-8 high bytes (128, 200, 255) -> memref<?xi8> + extui (zero sign-ext!)
Run-Test "P2A_01_LocalOctetHighBytes" @"
module T
[<EntryPoint>]
let main (_: string array) : int =
    let buf : int array = Array.zeroCreate 4
    buf.[0] <- 128
    buf.[1] <- 200
    buf.[2] <- 255
    buf.[3] <- (1023 &&& 255)
    let s = buf.[0] + buf.[1] + buf.[2] + buf.[3]
    if s = 838 then 42 else 1
"@ 42 'memref\.alloc\([^)]+\)\s*:\s*memref<\?xi8>'

# 2. Interprocedural octet array passed across function call -> memref<?xi8> param!
Run-Test "P2A_02_InterprocOctetParam" @"
module T
let sumOctets (b: int array) (n: int) : int =
    let mutable acc = 0
    let mutable i = 0
    while i < n do
        acc <- acc + b.[i]
        i <- i + 1
    acc

let fillOctets (b: int array) : unit =
    b.[0] <- 130
    b.[1] <- 250

[<EntryPoint>]
let main (_: string array) : int =
    let buf : int array = Array.zeroCreate 2
    fillOctets buf
    if sumOctets buf 2 = 380 then 77 else 2
"@ 77 '@clef_sumOctets\(%v[0-9]+:\s*memref<\?xi8>'

# 3. Non-octet int array (stores 256 and -1) MUST stay memref<?xi64>!
Run-Test "P2A_03_NonOctetStaysI64" @"
module T
[<EntryPoint>]
let main (_: string array) : int =
    let buf : int array = Array.zeroCreate 2
    buf.[0] <- 256
    buf.[1] <- -1
    if buf.[0] + buf.[1] = 255 then 19 else 3
"@ 19 'memref\.alloc\([^)]+\)\s*:\s*memref<\?xi64>' 'memref\.alloc\([^)]+\)\s*:\s*memref<\?xi8>'

# 4. Mixed Array.blit from octet array -> regular i64 int array preserves unsigned high byte 255!
Run-Test "P2A_04_MixedBlitOctetToI64" @"
module T
[<EntryPoint>]
let main (_: string array) : int =
    let src : int array = Array.zeroCreate 2
    src.[0] <- 255
    src.[1] <- 128
    let dst : int array = Array.zeroCreate 2
    dst.[0] <- 1000
    Array.blit src 0 dst 0 2
    if dst.[0] = 255 && dst.[1] = 128 then 33 else 4
"@ 33 'memref\.alloc\([^)]+\)\s*:\s*memref<\?xi8>'

# 5. Interprocedural return of octet array -> function returns memref<?xi8>!
Run-Test "P2A_05_ReturnOctetArray" @"
module T
let makeBytes (n: int) : int array =
    let b : int array = Array.zeroCreate n
    b.[0] <- 200
    b.[1] <- 255
    b

[<EntryPoint>]
let main (_: string array) : int =
    let xs = makeBytes 2
    if xs.[0] + xs.[1] = 455 then 55 else 5
"@ 55 '@clef_makeBytes\(%v[0-9]+:\s*i64\)\s*->\s*memref<\?xi8>'

# 6. Zero-copy [<ByRef(ReadOnly); Abi(Uint8)>] extern receives physically packed memref<?xi8> directly!
# strlen([10, 200, 255, 0]) == 3 is ONLY possible if elements are physically packed 1-byte i8 in memory!
Run-Test "P2A_06_ZeroCopyUint8Extern" @"
module T
[<FidelityExtern("c", "strlen", Ret = Sint64)>]
val c_strlen ([<ByRef(ReadOnly); Abi(Uint8)>] a: int array) : int

[<EntryPoint>]
let main (_: string array) : int =
    let x : int array = Array.zeroCreate 4
    x.[0] <- 10
    x.[1] <- 200
    x.[2] <- 255
    x.[3] <- 0
    let len = c_strlen x
    if len = 3 then 66 else len
"@ 66 '@clef_c_strlen\(%v[0-9]+:\s*memref<\?xi8>\)[\s\S]*memref\.extract_aligned_pointer_as_index\s+%v0\s*:\s*memref<\?xi8>\s*->\s*index' 'memref\.dim\s+%v0,\s+%v[0-9]+\s*:\s*memref<\?xi64>'

Write-Host "=== PACKED I8 BUFFER SUITE: $pass GREEN / $fail RED ==="
if ($fail -gt 0) { exit 1 }
exit 0
