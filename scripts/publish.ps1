# Publish local edits back to the GitHub mirror (network-first: GitHub is the source of truth).
param([string]$Message = "sync artifacts", [string]$Remote = "origin", [string]$Branch = "main")
$ErrorActionPreference = "Stop"
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
$repo = Resolve-Path (Join-Path $here "..")
$git = "git"
& $git -C $repo add -A
& $git -C $repo -c user.name=wufanghan703-commits -c user.email=wufanghan703-commits@users.noreply.github.com commit -m $Message
for ($i = 0; $i -lt 5; $i++) {
  & $git -C $repo push $Remote $Branch
  if ($LASTEXITCODE -eq 0) { Write-Host "pushed"; exit 0 }
  Start-Sleep -Seconds 10
}
Write-Host "push failed after retries"
exit 1
