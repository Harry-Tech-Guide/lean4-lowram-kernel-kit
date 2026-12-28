$ErrorActionPreference = "Stop"
$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
Set-Location $RepoRoot

function Strip-LeanComments([string]$text) {
    $noBlock = [regex]::Replace($text, '/-[\s\S]*?-/', '')
    $cleanLines = foreach ($line in ($noBlock -split "`r?`n")) {
        ($line -replace '--.*$', '')
    }
    return ($cleanLines -join "`n")
}

Write-Host "=== [1/4] Scanning .lean sources for forbidden tokens ===" -ForegroundColor Cyan
$leanFiles = Get-ChildItem -Path $RepoRoot -Recurse -Filter *.lean | Where-Object {
    $_.FullName -notmatch '[\\/]\.lake[\\/]' -and
    $_.Name -ne "Challenge.lean" -and
    $_.Name -ne "AxiomCheck.lean"
}

$forbiddenPatterns = @(
    @{ Name = "sorry";         Regex = '\bsorry\b' },
    @{ Name = "axiom";         Regex = '\baxiom\b' },
    @{ Name = "native_decide"; Regex = '\bnative_decide\b' },
    @{ Name = "bv_decide";     Regex = '\bbv_decide\b' },
    @{ Name = "ofReduceBool";  Regex = '\bofReduceBool\b' },
    @{ Name = "trustCompiler"; Regex = '\btrustCompiler\b' }
)

$violations = @()
foreach ($f in $leanFiles) {
    $stripped = Strip-LeanComments (Get-Content -Raw -Path $f.FullName)
    foreach ($pat in $forbiddenPatterns) {
        if ($stripped -match $pat.Regex) {
            $violations += "$($f.FullName) (matched $($pat.Name))"
        }
    }
}

if ($violations.Count -gt 0) {
    Write-Host "ERROR: Forbidden proof tokens detected outside Challenge.lean:" -ForegroundColor Red
    $violations | ForEach-Object { Write-Host "  - $_" -ForegroundColor Red }
    exit 1
}
Write-Host "OK: 0 sorry, 0 axiom, 0 native_decide/ofReduceBool across $($leanFiles.Count) proof modules." -ForegroundColor Green

Write-Host "=== [2/4] Verifying zero-import Challenge.lean & Spec parity ===" -ForegroundColor Cyan
$challengeRaw = (Get-Content -Raw -Path (Join-Path $RepoRoot "Challenge.lean")) -replace "`r`n", "`n"
$specRaw      = (Get-Content -Raw -Path (Join-Path $RepoRoot "Spec.lean")) -replace "`r`n", "`n"

$challengeCode = Strip-LeanComments $challengeRaw
if ($challengeCode -match '(?m)^\s*(public\s+)?import\b') {
    Write-Host "ERROR: Challenge.lean must have zero imports!" -ForegroundColor Red
    exit 1
}

$specBlockRegex = '(?ms)^namespace Spec\b.*?^end Spec\b'
$mSpec = [regex]::Match($specRaw, $specBlockRegex)
$mChal = [regex]::Match($challengeRaw, $specBlockRegex)
if (-not $mSpec.Success -or -not $mChal.Success -or $mSpec.Value -ne $mChal.Value) {
    Write-Host "ERROR: 'namespace Spec ... end Spec' differs between Spec.lean and Challenge.lean!" -ForegroundColor Red
    exit 1
}
Write-Host "OK: Challenge.lean has zero imports and byte-for-byte Spec parity." -ForegroundColor Green

Write-Host "=== [3/4] Building all targets sequentially (low-RAM throttled) ===" -ForegroundColor Cyan
& (Join-Path $PSScriptRoot "build_safe.ps1") Spec Challenge KernelKit Solution SanityChecks
if ($LASTEXITCODE -and $LASTEXITCODE -ne 0) {
    exit $LASTEXITCODE
}

Write-Host "=== [4/4] Auditing transitive kernel axiom footprint ===" -ForegroundColor Cyan
$prevEAP = $ErrorActionPreference
$ErrorActionPreference = "Continue"
$axiomOut = & lake env lean (Join-Path $PSScriptRoot "AxiomCheck.lean") 2>&1
$axiomExit = $LASTEXITCODE
$ErrorActionPreference = $prevEAP

$axiomText = ($axiomOut | Out-String).Trim()
Write-Host $axiomText

if ($axiomExit -ne 0) {
    Write-Host "ERROR: AxiomCheck.lean failed (exit $axiomExit)." -ForegroundColor Red
    exit $axiomExit
}

if ($axiomText -match 'sorryAx|ofReduceBool|trustCompiler') {
    Write-Host "ERROR: Non-standard or unverified kernel axioms detected!" -ForegroundColor Red
    exit 1
}

$permitted = @("propext", "Classical.choice", "Quot.sound")
$matchesAx = [regex]::Matches($axiomText, "depends on axioms: \[([^\]]*)\]")
if ($matchesAx.Count -eq 0) {
    Write-Host "ERROR: Could not parse '#print axioms' output." -ForegroundColor Red
    exit 1
}
foreach ($m in $matchesAx) {
    $items = ($m.Groups[1].Value -split ',') | ForEach-Object { $_.Trim() } | Where-Object { $_ -ne "" }
    foreach ($ax in $items) {
        if ($permitted -notcontains $ax) {
            Write-Host "ERROR: Unpermitted axiom '$ax' detected!" -ForegroundColor Red
            exit 1
        }
    }
}

Write-Host "ALL CHECKS PASSED: Zero sorry, zero native_decide, standard axioms only." -ForegroundColor Green
