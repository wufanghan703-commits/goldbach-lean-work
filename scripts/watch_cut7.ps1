$ErrorActionPreference = 'Continue'
$repo = 'D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs'
$tmp  = 'D:\CR400BF-5033\工具\dsh-data\default-workspace\.tmp'
Set-Location $repo
$py = 'D:\CR400BF-5033\工具\dsh-data\.dsh\dsh-runtimes\dsh-primary-runtime\dependencies\python\python.exe'
$env:ELAN_HOME = 'D:\CR400BF-5033\goldbach-env\elan-home'
$env:GH_TOKEN = (Get-Content 'D:\CR400BF-5033\goldbach-env\gh_token.txt' -Raw).Trim()
$env:PATH = 'C:\Program Files\Git\cmd;C:\Users\CR400BF-5033\AppData\Local\Microsoft\WinGet\Packages\GitHub.cli_Microsoft.Winget.Source_8wekyb3d8bbwe\bin;' + $env:PATH
$log = Join-Path $tmp 'cutwatch3.log'
$openfile = Join-Path $tmp 'cut_open.json'
$cands = 'L-goldbach-dyadic-exception-little-o-sqrt L-goldbach-dyn-ultrashort-restricted-hit L-goldbach-linnik-five-unconditional L-goldbach-fixed-shift-sextic-goldbach L-goldbach-linnik-six-unconditional'
Add-Content $log ("watch7 start " + (Get-Date -Format s) + " pid=" + $PID)
for ($i = 1; $i -le 1440; $i++) {
  if (Test-Path (Join-Path $repo '.git\goldbach-lease.json')) {
    Add-Content $log ("{0} LEASE-WAIT" -f (Get-Date -Format s))
    Start-Sleep -Seconds 240
    continue
  }
  $res = & $py -X utf8 tools\goldbach.py claim --problem goldbach --kind cut --candidates $cands 2>&1 | Out-String
  $first = (($res -split "`n") | Where-Object { $_.Trim().Length -gt 0 } | Select-Object -First 1)
  Add-Content $log ("{0} try{1} :: {2}" -f (Get-Date -Format s), $i, $first.Trim())
  if ($res -match '"gap"\s*:' -or $res -match '"branch"\s*:') {
    Set-Content -Path $openfile -Value $res -Encoding utf8
    Add-Content $log ("OPEN " + (Get-Date -Format s) + " -> firing split")
    $fire = & $py -X utf8 (Join-Path $tmp 'fire_split.py') --repo $repo --apply 2>&1 | Out-String
    Add-Content $log ("FIRE-RESULT " + ($fire -replace "`r?`n", " | "))
    break
  }
  if ($res -match 'no_available_gap') {
    Set-Content -Path $openfile -Value ("NOAVAIL " + (Get-Date -Format s)) -Encoding utf8
    Add-Content $log ("NOAVAIL " + (Get-Date -Format s))
    break
  }
  Start-Sleep -Seconds 60
}
Add-Content $log ("watch7 end " + (Get-Date -Format s))