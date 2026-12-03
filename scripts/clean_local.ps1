# Remove reproducible local state; keep only what is needed to compute right now.
# Everything deleted here is recoverable from the network (this repo + Mathlib cache).
param(
  [string]$Workspace = "D:\CR400BF-5033\工具\dsh-data\default-workspace",
  [switch]$IncludeLeanCache,
  [switch]$IncludeClone
)
$ErrorActionPreference = "SilentlyContinue"
function SizeOf($p) {
  if (-not (Test-Path $p)) { return 0 }
  $i = Get-Item $p -Force
  if ($i.PSIsContainer) {
    if ($i.LinkType) { return 0 }
    return (Get-ChildItem $p -Recurse -File -ErrorAction SilentlyContinue | Measure-Object Length -Sum).Sum
  }
  return $i.Length
}
$before = (Get-PSDrive D).Free
$targets = @()
$targets += Join-Path $Workspace "gb2"                       # scratch worktree (drafts are published)
$targets += Join-Path $Workspace "goldbach-proofs\lean\.lake"
$targets += Join-Path $Workspace "goldbach-proofs\lean\.lake" # mathlib cache (re-fetchable)
foreach ($n in @("net_verify","net_verify2","net_verify3","net_verify_final","net_verify_v3","net_verify_v4",
                 "tree.json","tree_now.json","tree_main.json","tg_tree.json",
                 "gaps_head.json","gaps_cur.json","gaps_live.json","gaps_main.json",
                 "cat_now.json","catstatus.json","problems.json","main_goldbach","scan")) {
  $targets += Join-Path $Workspace (".tmp\" + $n)
}
$targets = $targets | Select-Object -Unique
$freed = 0
foreach ($t in $targets) {
  if (-not (Test-Path $t)) { continue }
  $isLeanCache = $t -like "*\lean\.lake"
  if ($isLeanCache -and -not $IncludeLeanCache) { Write-Host ("keep   {0} (use -IncludeLeanCache)" -f $t); continue }
  $s = SizeOf $t
  $i = Get-Item $t -Force
  if ($i.LinkType) { cmd /c rmdir "$t" | Out-Null } else { Remove-Item $t -Recurse -Force }
  $freed += $s
  Write-Host ("remove {0}  {1:N1} MB" -f $t, ($s / 1MB))
}
if ($IncludeClone) {
  $c = Join-Path $Workspace "goldbach-proofs"
  if (Test-Path $c) { $s = SizeOf $c; Remove-Item $c -Recurse -Force; $freed += $s; Write-Host ("remove {0}  {1:N1} MB" -f $c, ($s / 1MB)) }
}
$after = (Get-PSDrive D).Free
Write-Host ("freed {0:N1} MB; D: free {1:N1} GB" -f (($after - $before) / 1MB), ($after / 1GB))
