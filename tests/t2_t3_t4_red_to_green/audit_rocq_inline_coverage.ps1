param(
    [switch]$RequireComplete,
    [switch]$ShowMissing,
    [string]$FolderFilter = ""
)

$ErrorActionPreference = 'Stop'

$specTheories = 'C:\wk\ClefWorkspace\clef-lang-spec\theories'
$clefRoots = @(
    'C:\wk\ClefWorkspace\Fidelity.PHG\src',
    'C:\wk\ClefWorkspace\clef\src',
    'C:\wk\ClefWorkspace\Alex\src',
    'C:\wk\ClefWorkspace\Composer\src',
    'C:\wk\ClefWorkspace\BAREWire\clef'
)

# 1. Collect all canonical Rocq theorem/lemma/corollary IDs
$rocqAll = [System.Collections.Generic.Dictionary[string, string]]::new()
$folderTotals = @{}

Get-ChildItem -Path $specTheories -Recurse -Filter '*.v' | Sort-Object FullName | ForEach-Object {
    $rel = $_.FullName.Substring($specTheories.Length + 1)
    $folder = if ($rel.Contains('\')) { $rel.Split('\')[0] } else { '(root)' }
    if ($FolderFilter -ne "" -and $folder -ne $FolderFilter) { return }
    $modId = $rel.Replace('\', '.').Replace('.v', '')
    $lines = Get-Content -Path $_.FullName
    for ($i = 0; $i -lt $lines.Count; $i++) {
        if ($lines[$i] -match '^\s*(Theorem|Lemma|Corollary)\s+([A-Za-z0-9_]+)') {
            $name = $Matches[2]
            $id = "$modId.$name"
            $rocqAll[$id] = $folder
            if (-not $folderTotals.ContainsKey($folder)) { $folderTotals[$folder] = 0 }
            $folderTotals[$folder]++
        }
    }
}

# 2. Scan Clef source trees for `// Rocq: <Id> [DIRECT|DECIDABLE-MODEL]`
$covered = [System.Collections.Generic.Dictionary[string, hashtable]]::new()
$orphans = [System.Collections.Generic.List[string]]::new()
$dups = [System.Collections.Generic.List[string]]::new()
$unattached = [System.Collections.Generic.List[string]]::new()
$vacuous = [System.Collections.Generic.List[string]]::new()

$directCount = 0
$modelCount = 0
$folderCovered = @{}

foreach ($root in $clefRoots) {
    if (-not (Test-Path $root)) { continue }
    Get-ChildItem -Path $root -Recurse -File -Filter '*.clef' | Sort-Object FullName | ForEach-Object {
        $file = $_.FullName
        $lines = Get-Content -Path $file
        for ($i = 0; $i -lt $lines.Count; $i++) {
            if ($lines[$i] -match '^\s*//\s*Rocq:\s*([A-Za-z0-9_.]+)\s+\[(DIRECT|DECIDABLE-MODEL)\]') {
                $id = $Matches[1]
                $mode = $Matches[2]
                $loc = "$($file):$($i + 1)"

                # Walk past consecutive comment/blank lines to find attached `prove`
                $j = $i + 1
                while ($j -lt $lines.Count -and ($lines[$j] -match '^\s*//' -or $lines[$j] -match '^\s*$')) {
                    $j++
                }
                if ($j -ge $lines.Count -or ($lines[$j] -notmatch '^\s*prove\b')) {
                    $unattached.Add("$id @ $loc (next non-comment line is not a prove)")
                } else {
                    $proveLine = $lines[$j].Trim()
                    if ($proveLine -match '^prove\s*\(\s*(true|not\s+false|1\s*=\s*1|0\s*=\s*0)\s*\)\s*$') {
                        $vacuous.Add("$id @ $loc -> $proveLine")
                    }
                }

                if (-not $rocqAll.ContainsKey($id)) {
                    if ($FolderFilter -eq "") {
                        $orphans.Add("$id @ $loc")
                    }
                    continue
                }
                if ($covered.ContainsKey($id)) {
                    $dups.Add("$id @ $loc (already at $($covered[$id].loc))")
                    continue
                }
                $covered[$id] = @{ mode = $mode; loc = $loc }
                if ($mode -eq 'DIRECT') { $directCount++ } else { $modelCount++ }
                $folder = $rocqAll[$id]
                if (-not $folderCovered.ContainsKey($folder)) { $folderCovered[$folder] = 0 }
                $folderCovered[$folder]++
            }
        }
    }
}

Write-Host "=== Rocq <-> Clef Inlined Proof Coverage Audit ==="
foreach ($f in ($folderTotals.Keys | Sort-Object)) {
    $tot = $folderTotals[$f]
    $cov = if ($folderCovered.ContainsKey($f)) { $folderCovered[$f] } else { 0 }
    $pct = if ($tot -gt 0) { [math]::Round(100.0 * $cov / $tot, 1) } else { 100.0 }
    Write-Host ("  {0,-14} {1,4} / {2,4} ({3,5:N1}%)" -f $f, $cov, $tot, $pct)
}
$totAll = $rocqAll.Count
$covAll = $covered.Count
$pctAll = if ($totAll -gt 0) { [math]::Round(100.0 * $covAll / $totAll, 1) } else { 100.0 }
Write-Host ("  ------------------------------------")
Write-Host ("  TOTAL          {0,4} / {1,4} ({2,5:N1}%)" -f $covAll, $totAll, $pctAll)
Write-Host ("  Classification: DIRECT=$directCount, DECIDABLE-MODEL=$modelCount")
Write-Host ("  Hygiene: orphans=$($orphans.Count), dups=$($dups.Count), unattached=$($unattached.Count), vacuous=$($vacuous.Count)")

if ($orphans.Count -gt 0) {
    Write-Host "`nORPHAN TAGS:"
    $orphans | Select-Object -First 20 | ForEach-Object { Write-Host "  $_" }
}
if ($dups.Count -gt 0) {
    Write-Host "`nDUPLICATE TAGS:"
    $dups | Select-Object -First 20 | ForEach-Object { Write-Host "  $_" }
}
if ($unattached.Count -gt 0) {
    Write-Host "`nUNATTACHED TAGS (no immediately following prove):"
    $unattached | Select-Object -First 20 | ForEach-Object { Write-Host "  $_" }
}
if ($vacuous.Count -gt 0) {
    Write-Host "`nVACUOUS PROVES:"
    $vacuous | Select-Object -First 20 | ForEach-Object { Write-Host "  $_" }
}

if ($ShowMissing) {
    Write-Host "`nMISSING THEOREMS:"
    $rocqAll.Keys | Sort-Object | Where-Object { -not $covered.ContainsKey($_) } | ForEach-Object { Write-Host "  $_" }
}

$bad = $orphans.Count + $dups.Count + $unattached.Count + $vacuous.Count
if ($bad -gt 0) { exit 1 }
if ($RequireComplete -and $covAll -lt $totAll) { exit 1 }
exit 0
