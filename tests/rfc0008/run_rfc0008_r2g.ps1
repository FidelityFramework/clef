param(
    [string]$ClefExe = (Join-Path $env:LOCALAPPDATA 'Clef\bin\clef.exe'),
    [switch]$ExpectRed
)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$ClefExe = (Get-Item -LiteralPath $ClefExe).FullName
$tempParent = (Get-Item ([IO.Path]::GetTempPath())).FullName.TrimEnd('\', '/')
$work = New-Item -ItemType Directory -Path (Join-Path $tempParent ("clef_rfc0008_" + [guid]::NewGuid().ToString('N')))
$results = [ordered]@{}

function Check([string]$file, [string[]]$options = @('--no-cache')) {
    $stdout = & $ClefExe compile $file --check-only --analysis --diag-format json @options
    $rc = $LASTEXITCODE
    $j = ($stdout -join [Environment]::NewLine) | ConvertFrom-Json
    if ($j.schemaVersion -ne 1 -or $j.ok -isnot [bool] -or $null -eq $j.diagnostics -or
        ($rc -eq 0) -ne $j.ok) {
        throw "Invalid compiler response for $file (exit $rc)"
    }
    return $j
}

function Fixture([string]$id) {
    $files = @(Get-ChildItem -LiteralPath $PSScriptRoot -Filter "R2G_0008_${id}_*.clef")
    if ($files.Count -ne 1) { throw "Expected one fixture for $id" }
    return $files[0].FullName
}

function Record([string]$name, [bool]$pass, [string]$detail) {
    $results.Add($name, $pass)
    $color = if ($pass) { 'GREEN' } else { 'RED' }
    Write-Host "[$color] $name  $detail"
}

function Codes($j) {
    if ($j.diagnostics.Count -eq 0) { return 'clean' }
    return (($j.diagnostics.code | Sort-Object -Unique) -join ',')
}

function CheckClean([string]$name, [string]$file) {
    $j = Check $file
    Record $name ($j.ok -and $j.diagnostics.Count -eq 0) (Codes $j)
}

function NegativeCases([string]$id, $expected) {
    $source = [IO.File]::ReadAllText((Fixture $id))
    $parts = [regex]::Split($source, '(?m)^// case (\w+)\r?\n')
    $seen = @{}
    for ($i = 1; $i -lt $parts.Length; $i += 2) {
        $name = $parts[$i]
        if (!$expected.ContainsKey($name)) { throw "Unexpected case $id/$name" }
        $seen.Add($name, $true)
        $file = Join-Path $work "$name.clef"
        [IO.File]::WriteAllText($file, "module M`n" + $parts[$i + 1])
        $j = Check $file
        $code = $expected[$name]
        $errors = @($j.diagnostics | Where-Object severity -eq 'error')
        $wrong = @($errors | Where-Object code -cne $code)
        Record "$id/$name" (!$j.ok -and $errors.Count -gt 0 -and !$wrong.Count) "expected $code, got $(Codes $j)"
    }
    if ($seen.Count -ne $expected.Count) { throw "Missing case in group $id" }
}

function DocChecks {
    $source = Fixture '06'
    $file = Join-Path $work (Split-Path $source -Leaf)
    Copy-Item -LiteralPath $source -Destination $file
    $j = Check $file
    $wanted = @{ 'let a = oldApi 1' = 'CCS8902'; 'let b = betaApi 2' = 'CCS8901' }
    $lines = [IO.File]::ReadAllLines($file)
    $matched = @{}
    foreach ($d in $j.diagnostics) {
        if ($d.line -lt 1 -or $d.line -gt $lines.Count) { continue }
        $call = $lines[$d.line - 1].Trim()
        if ($d.severity -eq 'warning' -and $wanted[$call] -ceq $d.code) { $matched[$call] = $true }
    }
    Record '06/Lifecycle' ($j.ok -and $matched.Count -eq 2 -and $j.diagnostics.Count -eq 2) (Codes $j)

    # Compile at the same source path with two empty proof caches. The .fnproof
    # certificate includes each function's body digest and its proof summary.
    $snapshots = foreach ($version in 1, 2) {
        if ($version -eq 2) {
            $original = [IO.File]::ReadAllText($file)
            $edited = $original.Replace('/// Returns its argument.', '/// Returns the supplied integer unchanged.')
            if ($edited -ceq $original) { throw 'Missing prose edit anchor' }
            [IO.File]::WriteAllText($file, $edited)
        }
        $cache = New-Item -ItemType Directory -Path (Join-Path $work "cache$version")
        $dossier = Join-Path $work "dossier$version.json"
        $run = Check $file @('--cache-dir', $cache.FullName, '--emit-dossier', $dossier)
        $cert = @(Get-ChildItem -LiteralPath $cache.FullName -Filter '*.fnproof' -File)
        if ($run.ok -and $cert.Count -eq 1 -and $cert[0].Length -gt 0 -and (Test-Path -LiteralPath $dossier)) {
            $report = Get-Content -LiteralPath $dossier -Raw | ConvertFrom-Json
            if ($report.package.callableInterfaceDigest -and $report.summary.contractsProved -gt 0) {
                "$($report.package.callableInterfaceDigest)/$((Get-FileHash $cert[0].FullName).Hash)"
            }
        }
    }
    $snapshots = @($snapshots | Where-Object { $_ })
    Record '06/ProseDigest' ($snapshots.Count -eq 2 -and $snapshots[0] -ceq $snapshots[1]) ($snapshots -join ' vs ')
}

try {
    foreach ($id in '01','02','03','04','05') { CheckClean $id (Fixture $id) }
    $measure = Join-Path $work 'Measure.clef'
    [IO.File]::WriteAllText($measure, "module M`n[<Measure>]`ntype m`n")
    CheckClean '04/Measure' $measure
    DocChecks
    CheckClean '07' (Fixture '07')
    $attrs = @{ UnknownTrait = 'CCS0041' }
    foreach ($name in 'Struct','StructLayout','Literal','ReadOnly','WriteOnly','ByRef','InlineIfLambda',
        'DocGroup','Obsolete','Experimental','Unlisted','Advanced','CeBuilder','Conditional',
        'CompilationRepresentation','DefaultAugmentation','Sealed','Abstract','Extern') {
        $attrs[$name] = 'CCS0040'
    }
    NegativeCases '08' $attrs
    NegativeCases '09' @{
        WriteInref = 'CCS8020'; ReadOutref = 'CCS8021'; ReadWriteOnlyView = 'CCS8021'
        WidenInref = 'CCS8022'; WidenView = 'CCS8022'; WidenJsRef = 'CCS8022'
    }
    $old = Check (Fixture '10')
    $rejections = @($old.diagnostics | Where-Object { $_.severity -eq 'error' -and $_.line -eq 3 -and $_.code -cmatch '^CCS\d{4}$' })
    Record '10' (!$old.ok -and $rejections.Count -gt 0) (Codes $old)

    $green = @($results.Keys | Where-Object { $results[$_] })
    $greenGroups = @(1..10 | Where-Object {
        $id = '{0:D2}' -f $_
        !@($results.Keys | Where-Object { $_.StartsWith($id) -and !$results[$_] }).Count
    })
    Write-Host "Groups: $($greenGroups.Count) GREEN, $(10 - $greenGroups.Count) RED"
    Write-Host "Checks: $($green.Count) GREEN, $($results.Count - $green.Count) RED"
    if ($ExpectRed) {
        $baselineGreen = @('04/Measure','06/ProseDigest','09/WidenView')
        if (Compare-Object $baselineGreen $green) { exit 1 }
    } elseif ($green.Count -ne $results.Count) { exit 1 }
    exit 0
} finally {
    $resolved = Get-Item -LiteralPath $work.FullName
    if ($resolved.Parent.FullName -eq $tempParent -and $resolved.Name -cmatch '^clef_rfc0008_[0-9a-f]{32}$') {
        Remove-Item -LiteralPath $resolved.FullName -Recurse -Force
    }
}
