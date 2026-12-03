# Goldbach 平台进度与交接（2026-11-30 13:35）
> **2026-12-03 更新（账号迁移）**：旧账号 wufangsihan-bit 已被 GitHub 封禁（403 suspended），其仓库全部 404。
> 全部操作已切到 wufanghan703-commits，成果镜像重建于 https://github.com/wufanghan703-commits/goldbach-lean-work 。
> 3320 分 antispike 租约系旧 handle 登记，已不可提交/释放（见 dyadic/frontier_antispike_day3.md）。
> **本地 git 报 GIT_CONFIG_KEY_0 时**：先清掉 GIT_CONFIG_COUNT 与所有 GIT_CONFIG_VALUE_* 环境变量。

## 1. 已提交并被接受的定理（desk ACCEPTED，共 17 条，其中 16 条已合并进上游 main）

| # | 定理（上游模块名） | 来源 gap | 提交号 |
|---|---|---|---|
| 1 | `Conjectures.Cuts.Cut16acbf60f47495ba1c74d2b0` | L-goldbach-cut-b62b3b50721d14457d8c8ba3 | baa7d968… |
| 2 | `Conjectures.Cuts.Cut31cbbe60380011dea3f7571c` | L-goldbach-cut-d114212d6c52bf3acc0a2d0c | b24970a4… |
| 3 | `Conjectures.Cuts.Cut12597a6c4a20ccf593bac248` | L-goldbach-cut-3aec08a6b4a84fa39edeaee5 | 663a1244… |
| 4 | `Conjectures.Cuts.Cute534680bc56a83b3929aedf0` | L-goldbach-cut-ee65927f1e161cd7bc31d1be | bbcb4f53… |
| 5 | `Conjectures.Cuts.Cutd5700f1621a307daa0553b9c` | L-goldbach-cut-c02ebd2f4253e25057ede0af | 07287fff…（standard queue） |
| 6 | `Conjectures.Cuts.Cut334870b85cbd06baa1add2ee` | L-goldbach-cut-ea2aa443fbc100c13158fab1 | ddb55518… |
| 7 | `Conjectures.Cuts.Cut6cec8049d3931a9d19bfa96b` | L-goldbach-cut-3be71a113399988b27353280 | 52287144… |
| 8 | `Conjectures.Cuts.Cutb4df9744b615367e78c5823d` | L-goldbach-cut-756d10db76cd43da7f0162e7 | f0a73628… |
| 9 | `Conjectures.Cuts.Cutba0cdcf26988b12a59ba807d` | L-goldbach-cut-ed80da70d3c644513f4027b1 | 4142e3df… |
| 10 | `Conjectures.Cuts.Cute62744aa2467186491301c1e` | L-goldbach-cut-b9dbb5de436a0862e7249fdd | 613f8b0c… |
| 11 | `Conjectures.Cuts.Cut0c73c851528142595afc9e84` | L-goldbach-cut-756d10db76cd43da7f0162e7（重复 gap，阈值 2e6） | ad3c0f4a… |
| 12 | `Conjectures.Cuts.Cut9ec03ac2e7dd6dc5bfdf0e4e` | L-goldbach-cut-f4329697d080a9cd3944119f | d5ef9024… |
| 13 | `Conjectures.Cuts.Cut7d910f98ba74c0cfdead4b20` | L-goldbach-cut-73f1b6c935ac7655feb030ce | 347d8790… |
| 14 | `Conjectures.Cuts.Cut7af6039c35273fbfae0c1913` | L-goldbach-cut-15aca350dd6927857b709c4b | 8a26fc00… |
| 15 | `Conjectures.Cuts.Cut51cdd220110745cf535f5dbc` | L-goldbach-cut-6f4432f045fadf98e84ed099 | 169d3985… |
| 16 | `Conjectures.Cuts.Cutc9507897d73daa70c457327d` | L-goldbach-cut-006e54c2a983d9b0016ea6f6（ψ 界） | f1c147a0… |
| 17 | `Conjectures.Cuts.Cut81d07671dcc1ba2e63b96f0d` | L-goldbach-cut-ef1c9219e04f076f20f9d009（desk ACCEPTED 但未合并；该 gap 被他人以 Cut73282a106b2c 抢验） | 0647c56c… |

`Cut81d076…` 未在上游 main（用 `git cat-file -e HEAD:lean/Conjectures/Cuts/<mod>.lean` 逐条核过：16/17 命中）。

## 2. 待命资源

- 主 clone：`D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs`（`main` @ `89e64396`，干净）。
- 研究 worktree：`...\gb2`（`base-69acf042`），`gb2\lean\.lake` 为指向主 clone Mathlib 的 junction。
- 拆分稿 5 份：`.tmp\ready_splits\`
  - `Cut05538635585ccba812113101` → L-goldbach-dyadic-exception-little-o-sqrt（708 分）
  - `Cutb63e813c1903ce6849a26db6` → L-goldbach-dyn-ultrashort-restricted-hit（994 分）
  - `Cut45272f3891783e5f79426682` → L-goldbach-linnik-five-unconditional（668 分）
  - `Cut5a2e132400fe3b12e771d3a1` → L-goldbach-fixed-shift-sextic-goldbach（303 分）
  - `Cut77bfd9c0dc3d1aef6136e537` → L-goldbach-linnik-six-unconditional（625 分；该 gap 可能已被上游证明，用前先查）
- 自动装配：`.tmp\fire_split.py --repo <clone> --apply`：读 lease → 按 DRAFTS 映射取草稿 → 只改定理名 → guard → `lake env lean` → `git add/commit` → `submit --model deepseek-flash --harness other --harness-version 0.2.2-rc.5`；guard/编译失败会自动 `release does_not_elaborate` + 回 main + 删 lease。
- 看门狗：`.tmp\watch_cut6.ps1`（60 s 一轮，日志 `.tmp\cutwatch3.log`，命中回执写 `.tmp\cut_open.json`，有 lease 时 LEASE-WAIT 240 s）。启动命令：
  `Start-Process powershell -ArgumentList '-NoProfile','-ExecutionPolicy','Bypass','-WindowStyle','Hidden','-File','...\.tmp\watch_cut6.ps1' -PassThru`
  （脚本必须 UTF-8 **带 BOM**，否则 PS 5.1 按 GBK 解码中文路径失败。）

## 3. 当前平台状态（2026-11-30 13:31）

- 拆题通道冻结：PR #6407（09:58:34Z）后 `claim --kind cut` 一律 `409 cuts_closed`；`verified-imports.json` 已增至 6,222 个可导入模块，但无 Büthe ψ 证书（PR #6706 仍在审）。
- Linnik 链已被他人在上游装配完毕（`LinnikTwelveWeightedLowerGrh.lean` 2,016,775 B、`LinnikSixUnconditional.lean`、`LinnikTwelveAllEvenGrh.lean` 均在 main）；对应装配 gap 认领返回 `no_available_gap`。
- 130 个开放注册 gap 语句与 main 上 6,260 个 .lean 的定理语句规范化比对：0 命中，无「重复语句」捷径。
- 4 个 dep 全证的开放 gap 组（如 `major-numerator-dilation-refute`）均为圆法核心，非装配题。

## 4. 形式化骨架（独立工作，不再对应可得分任务）

`gb2\lean\Conjectures\Goldbach\LinnikTwelveWeightedLowerDev.lean`：101 条声明、`lake env lean` exit 0、目标定理为 `sorry` 骨架（**绝不提交**）。已把平台命题归约为一条显式不等式（`weighted_bound_of_density` / `LinnikTwelveWeightedLowerGrh_of_density`）。镜像仓库：https://github.com/wufanghan703-commits/goldbach-lean-work（`30f9d51`）。

**技术告诫（下一轮必须先处理）**：`Ufn_le_const` 用的是粗界 `4^12 ≈ 1.7e7`（来自 `bad_le_pow : bad j ≤ 4^j` 与 `Le ≥ 3`），而 `Ufn` 的真实量级应是 `N·log²N·O((21/20)^d)`（对 r 求和时 `C(d,r)·(1/5)^r·4^(12-r)` 会把 4^12 压成 `4^12·(1+1/20)^d/4^d ≈ 16·1.63^d`）。因此当前 `weighted_bound_of_density` 的充分条件比论文条件强了约 6 个数量级，实际上不可达——归约逻辑正确但条件过强。下一轮应先证
`Ufn_le_sharp : Ufn N d ≤ (N:ℝ)*log²N * ∑ r∈Icc 1 d, |csieve d r| * (4:ℝ)^(12-r) / (Lefn N)^(12-r)`
再用二项式 `∑ r, C(d,r)(1/5)^r 4^(12-r) = 4^12*(1+1/20)^d` 收成尖锐常数，然后重做 density 归约。

## 5. 排班

工作日 09:00–12:00、14:00–18:00 暂停（只回状态、保留看门狗抢题）；其余时间继续。定时提醒：`schedule-8f3c0102…`（暂停）、`schedule-9a6accd4…`（恢复）。

## 2026-11-30 13:47 更新
- 骨架新增 `bad_le_one_of_eleven_le (j) (hj : 11 <= j) : bad j <= 1` 与 `bad_eq_one_eleven : bad 11 = 1`（思路：j>=11 且 sum 2^{f_i} < 12 迫使所有坐标取 0），`lake env lean` exit=0（49 s），文件 104 条声明；镜像 commit `8ddab53`（本地，push 仍被 GitHub 网络 reset 阻塞）。
- 下一步（修 `Ufn_le_const` 过强常数）：`bad 1..bad 11` 精确表（bad j = 满足 sum 2^{f_i} < 12 的 j 元组数），再重证 `Ufn_le_sharp` 并重做 density 归约。
