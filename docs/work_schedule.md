# 工作排班（用户指令 2026-11-30）

- 工作日（周一至周五）09:00–12:00、15:00–18:00：**暂停**，不发起新推理、不调用 API，只在必要时回一句状态。
- 其余时间（含夜间、周末）：继续推进 goldbach.tech 两条线。
- 当前两条线：
  1. 拆题通道解冻后立即用 `.tmp\fire_split.py` 提交三份 split 稿（Cut055386… / Cutb63e813… / Cut45272f…，key 按新 lease 重算）。
  2. 在 `gb2` 工作树增量形式化 `L-goldbach-linnik-twelve-weighted-lower-grh`（模块 `Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh`）。
- 拆题看门狗：`.tmp\watch_cut5.ps1`（detached powershell，60 s 一轮，日志 `.tmp\cutwatch3.log`，命中时写 `.tmp\cut_open.json` 并退出）。
- 判断窗口请用 Asia/Shanghai 本地时间；遇到 goal round 时先看时间，落在窗口内就只回一句状态即结束该轮。
