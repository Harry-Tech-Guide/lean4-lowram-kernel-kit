param(
    [Parameter(ValueFromRemainingArguments = $true)]
    [string[]]$Targets
)

$ErrorActionPreference = "Stop"
$AffinityMask = if ($env:LEAN_BUILD_AFFINITY) { [int]$env:LEAN_BUILD_AFFINITY } else { 0x03 }
$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..")).Path
Set-Location $RepoRoot

if (-not $Targets -or $Targets.Count -eq 0) {
    $Targets = @("Spec", "Challenge", "KernelKit", "Solution", "SanityChecks")
}

foreach ($target in $Targets) {
    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    Write-Host "[build_safe] Building $target (Priority=BelowNormal, Affinity=0x$($AffinityMask.ToString('X2')))..." -ForegroundColor Cyan

    $p = Start-Process -FilePath "lake" -ArgumentList @("build", $target) -WorkingDirectory $RepoRoot -NoNewWindow -PassThru
    $null = $p.Handle  # Retain Win32 handle in PowerShell 5.1 so $p.ExitCode is populated after WaitForExit().
    try {
        $p.PriorityClass = [System.Diagnostics.ProcessPriorityClass]::BelowNormal
        if ([Environment]::ProcessorCount -ge 2) {
            $p.ProcessorAffinity = [IntPtr]$AffinityMask
        }
    } catch {
        # Process may have already exited if cached (< 50 ms).
    }
    $p.WaitForExit()
    $sw.Stop()

    if ($p.ExitCode -ne 0) {
        $code = if ($null -ne $p.ExitCode) { $p.ExitCode } else { 1 }
        Write-Host "[build_safe] FAILED on $target (exit $code) after $([math]::Round($sw.Elapsed.TotalSeconds, 2))s" -ForegroundColor Red
        exit $code
    }
    Write-Host "[build_safe] OK $target ($([math]::Round($sw.Elapsed.TotalSeconds, 2))s)" -ForegroundColor Green
}
exit 0
