# Network-first bootstrap: clone upstream, fetch Lean deps + artifacts from the network.
# Local machine only compiles (no authoritative local state).
param(
  [string]$Work = "D:\goldbach-net",
  [string]$Upstream = "https://github.com/CGandGameEngineLearner/goldbach-proofs.git",
  [switch]$SkipLeanCache
)
$ErrorActionPreference = "Stop"
$here = Split-Path -Parent $MyInvocation.MyCommand.Path
$repoRoot = Resolve-Path (Join-Path $here "..")

Write-Host "== 1/4 tools =="
foreach ($t in @("git","python","lake")) {
  $c = Get-Command $t -ErrorAction SilentlyContinue
  if (-not $c) { Write-Host "MISSING tool: $t" }
  else { Write-Host ("ok {0} -> {1}" -f $t, $c.Source) }
}

Write-Host "== 2/4 upstream clone =="
$gb = Join-Path $Work "goldbach-proofs"
if (-not (Test-Path (Join-Path $gb ".git"))) {
  New-Item -ItemType Directory -Force -Path $Work | Out-Null
  git clone $Upstream $gb
} else {
  git -C $gb fetch --no-tags origin main
  git -C $gb reset --hard origin/main
}

Write-Host "== 3/4 Lean deps from network (Mathlib cache) =="
if (-not $SkipLeanCache) {
  Push-Location (Join-Path $gb "lean")
  try { lake exe cache get } finally { Pop-Location }
} else { Write-Host "skipped (-SkipLeanCache)" }

Write-Host "== 4/4 artifacts from GitHub =="
python (Join-Path $here "fetch.py") --dest $Work --manifest (Join-Path $repoRoot "MANIFEST.json")

Write-Host "== done: work root = $Work =="
