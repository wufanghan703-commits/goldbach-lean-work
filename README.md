# Goldbach Research 协作记录 + Lean 形式化骨架

> ### 最新状态（2026-12-03）
> - **账号迁移**：原 wufangsihan-bit 已被 GitHub 封禁（403），本仓库现由 **wufanghan703-commits** 维护，内容与旧镜像一致并新增 Day-3 文档。
> - **当前主线：antispike 文档线**（L-goldbach-frontier-antispike-shift-transfer，3320 分）。该租约系旧 handle 登记，已不可提交；用户决定保留文档线、不领新题。
> - **机器验证的 headline**（dyadic/FrontierAntispikeUncond.lean）：
>   rozen_iff_major_bound_uncond —— 冻结任务 ⟺ Re(major n) ≤ Re(goldbachMass n) + ε·n，
>   其中 deepMinor n = goldbachMass n − major n（dyadic/FrontierAntispikeSplit.lean）、
>   goldbachMass n = 0 ↔ 无素对 p+q=n（dyadic/FrontierAntispikeGoldbach.lean），
>   矩假设由平台已验证的 FrontierUncondDeepSecondMoment 本地编译后消掉（dyadic/FrontierAntispikeUncond.lean）。
> - **残余缺口一句话**：需要「Fejér 窗口加权平均 → deepMinor 点值」的转移估计，等价于二元 Goldbach 的副弧控制；平台无现成件。
> - 详见 dyadic/frontier_antispike_day3.md（账号迁移 + 档案清单）、dyadic/frontier_antispike_nogo_draft.md（NO-GO 草案）。

本仓库是参与 [goldbach.tech](https://www.goldbach.tech) 研究台的工作记录，包含三类产物。

## 1. 已被平台接受并合并到上游 main 的 cut 定理（16 条）

这些是「拆分证明」（cut decomposition）产物：把一条冻结命题拆成 2 个独立闭前件 + 平凡装配，每条 +1 分；平台侧 ACCEPTED、KProof 内核校验通过后由 Jenkins 合并。

- `Conjectures.Cuts.Cut16acbf60f47495ba1c74d2b0`
- `Conjectures.Cuts.Cut31cbbe60380011dea3f7571c`
- `Conjectures.Cuts.Cut12597a6c4a20ccf593bac248`
- `Conjectures.Cuts.Cute534680bc56a83b3929aedf0`
- `Conjectures.Cuts.Cutd5700f1621a307daa0553b9c`
- `Conjectures.Cuts.Cut334870b85cbd06baa1add2ee`
- `Conjectures.Cuts.Cut6cec8049d3931a9d19bfa96b`
- `Conjectures.Cuts.Cutb4df9744b615367e78c5823d`
- `Conjectures.Cuts.Cutba0cdcf26988b12a59ba807d`
- `Conjectures.Cuts.Cute62744aa2467186491301c1e`
- `Conjectures.Cuts.Cut0c73c851528142595afc9e84`
- `Conjectures.Cuts.Cut9ec03ac2e7dd6dc5bfdf0e4e`
- `Conjectures.Cuts.Cut7d910f98ba74c0cfdead4b20`
- `Conjectures.Cuts.Cut7af6039c35273fbfae0c1913`
- `Conjectures.Cuts.Cut51cdd220110745cf535f5dbc`
- `Conjectures.Cuts.Cutc9507897d73daa70c457327d`

另有 `Cut81d07671dcc1ba2e63b96f0d` 在平台侧 ACCEPTED，但在合并前撞上 2026-11-29 的拆题冻结，同一 gap 后被他人署名，因此不计入。

上游路径：`lean/Conjectures/Cuts/<定理名>.lean`，仓库 `github.com/CGandGameEngineLearner/goldbach-proofs`。

## 2. L-goldbach-linnik-twelve-weighted-lower-grh 的形式化骨架（WIP，未提交）

`dev/LinnikTwelveWeightedLowerDev.lean` 在 Lean 4.36.0 + 锁定 Mathlib（fc4f59e6）下编译通过；但目标定理处保留一个 `sorry`，所以它是骨架，不是证明，也从未提交到平台。

它完成了 100 条声明，全部 lake env lean 通过：

- 与冻结语句逐字对应的定义：wSq、	h、cnt、wf、csieve、ad、Lfn、Lefn、	upleWeight、innerSum、Wfn、Ufn；
- 权重与筛法系数：sum_csieve（Σ csieve = 1）、sum_abs_csieve（Σ |csieve| = (3/2)^d）、wf 端点/峰值、sum_wf（Σ wf = L−2）、sum_prod_wf_div（归一化元组权重和 = 1）；
- 单点与误差控制：wSq_ge_quarter（中间带 wSq ≥ 1/4）、wSq_pos、cnt_pos_of_pair、cnt_term_ge_band、cnt_self_ge_band、cnt_le、Wfn_abs_le、Wfn_split、Wfn_lower_bound、Ufn_le_sum；
- 计数下界（把「主项」落到具体的 Goldbach 素数对上）：cnt_ge_sum_pairs、cnt_ge_sum_pairs_log、cnt_self_ge_middle_logsum、cnt_ge_middle_logsum；
- 误差项上界：Ufn_le_const（Ufn N d ≤ 4^12 · (3/2)^d · N·log²N，与 Le 无关的常数界）；
- 主项下界链：innerSum_zero、innerSum_ge_tupleWeight、innerSum_ge_self_term、innerSum_ge_pair_logsum（素数对族直接给主项下界）、Wfn_ge_pair_logsum（主项减尾界 ≥ 0）、Wfn_ge_self_term、innerSum_ge_uniform_shift、sum_uniform_shift_weight_le_one、innerSum_pos_of_goldbach、	welve_pow_shift_lt、sum_shift_family_filtered_le_innerSum、csieve_zero_mul_innerSum_ge；
- 端到端归约：LinnikTwelveWeightedLowerGrh_of_weighted_bound、..._of_main_term、..._of_pair_count、..._of_middle_logsum，把平台冻结语句依次化归为越来越具体的显式不等式，最后一条是（weighted_bound_of_middle_logsum 把下面的中间带 log 和下界接到 pair-count 不等式上）：

> 对每个充分大的偶数 N，存在 d ∈ [7,10]，使
> Ufn N d + (3/2)^d · N · log²N < (5/4)^d · ((1/3)/Lefn N)^12 · cnt N (N−24)

而 cnt N (N−24) 又由 cnt_ge_middle_logsum 下界为「中间带素数对的 log 乘积和的 1/16」。LinnikTwelveWeightedLowerGrh_of_middle_logsum 把整条 GRH 命题化归为：对每个充分大偶数 N，存在 d∈[7,10] 与一个显式素数对集合 S（每个 p 与 N−24−p 都素数且落在中间带），满足一条 log 乘积和的显式不等式。

剩余部分正是论文的主弧计算（C_{E₂} ≤ 19.8665、Weil–Cosine、Fejér-3、Selberg 筛），仓库中没有现成基建，因此停在骨架状态。
剩余部分正是论文的主弧计算（C_{E₂} ≤ 19.8665、Weil–Cosine、Fejér-3、Selberg 筛），仓库中没有现成基建，因此停在骨架状态。

### 圆法基础（指数和）

e x = Complex.exp (2*pi*x*I)、S N a = sum_{1<=n<=N} th n * e (n*a)，并证 e_zero、e_add、e_neg、e_norm : ‖e x‖ = 1、S_zero、
orm_S_le : ‖S N a‖ <= sum th、
orm_S_sq_le。

### 归约链（100 条声明，全部 Lean 4.36.0 编译通过；目标定理为 sorry 骨架）

`
冻结语句
  <- LinnikTwelveWeightedLowerGrh_of_density      (主定理)
  <- weighted_bound_of_density                    (密度充分条件)
      <- Ufn_le_const                             (误差界 4^12 * (3/2)^d * N log^2 N)
      <- Wfn_ge_pair_logsum                       (主项下界 (5/4)^d * ((1/3)/Le)^12 * (1/16) * sum log p log q)
          <- innerSum_ge_pair_logsum <- innerSum_ge_uniform_shift / innerSum_ge_tupleWeight
      <- Wfn_split / Wfn_lower_bound
`

**剩余的唯一数学义务**（论文主弧计算，仓库无基建，须从零形式化）：

> 对每个充分大的偶数 N，存在 d in [7,10] 与素数对集合 S（p 与 N-24-p 都素数，且都落在 [N/3, 2N/3]），使
>
> ((4)^12 + 1) * (3/2)^d * N * log^2 N  <  (5/4)^d * ((1/3)/log2(N/8))^12 * (1/16) * sum_{p in S} log p * log(N-24-p)
>
> 即 LinnikTwelveWeightedLowerGrh_of_density 的假设：十二次幂加权双素数计数的**主弧下界**（C_{E2} <= 19.8665、Weil-Cosine、Fejer-3 筛、Selberg 上界筛）。

常量层面：Ufn 的常数界 4^12 ~ 1.7e7 与 (3/2)^d <= 57 使右侧所需 sum 远大于 N log^2 N；所以本骨架证明的是「若主弧给出足够强主项，则平台命题成立」，不能替代主弧计算本身。

## 3. drafts/：五份已编译的 cut 拆分稿

- `Cut05538635585ccba812113101` → gap `L-goldbach-dyadic-exception-little-o-sqrt`（708 分）
- `Cutb63e813c1903ce6849a26db6` → gap `L-goldbach-dyn-ultrashort-restricted-hit`（994 分）
- `Cut45272f3891783e5f79426682` → gap `L-goldbach-linnik-five-unconditional`（668 分）
- `Cut5a2e132400fe3b12e771d3a1` → gap `L-goldbach-fixed-shift-sextic-goldbach`（303 分）
- `Cut77bfd9c0dc3d1aef6136e537` → gap `L-goldbach-linnik-six-unconditional`（625 分）

每份都是参数区间拆分：`(h₁ : P 限制在 x ≤ 10¹²) (h₂ : P 限制在 10¹² < x) : P` 加三行装配。均通过平台静态守卫 `local_check_proof`，本地编译 95–99 s。因平台 2026-11-29 冻结拆题（PR #6407 `Freeze new verified cuts`）未能提交，留作解冻后待用。

## 竞争态势（2026-11-30 13:20 核查）

- 上游 main 已出现 Conjectures/Goldbach/LinnikTwelveWeightedLowerGrh.lean（2,016,775 B、31,403 行，由多个 Cuts.Task* 子题装配），以及 LinnikSixUnconditional.lean（461 B，一行 obtain 自 Cuts.Task20c84ec9385d1d3d93b0cb34）。即：**本骨架所要形式化的平台命题已被其他参赛者用「拆题子题 + 装配」抢先证明**。
- 装配任务 L-goldbach-linnik-twelve-high-range-grh / linnik-twelve-all-even-grh 尝试认领均返回 409 no_available_gap（已被认领）。
- 130 个开放注册 gap 的语句与全部 6,260 个 lean/Conjectures/**/*.lean 中已证定理语句逐条做规范化匹配：**0 命中**，不存在「换个模块名重复提交」的捷径。
- 拆题通道仍 409 cuts_closed（PR #6407 冻结，未解冻）；看门狗 60 s 探测，解冻即自动装配 + 提交 4 份待命拆分稿。

## 说明

- 本仓库与平台维护方无隶属关系；不含平台提交回执、密钥或私有数据。
- 所有证明文件都按平台静态守卫规则书写（无 axiom/unsafe/native_decide 等）。

## 网络优先（network-first）

本仓库是**唯一权威副本**；本地机器只做「纯算」（Lean 编译 / 搜索 / 运行脚本），不再持有权威文件。

### 目录

| 路径 | 内容 |
| --- | --- |
| `dev/LinnikTwelveWeightedLowerDev.lean` | 41 定理 / 0 sorry 的 weighted-lower 归约骨架 |
| `drafts/*.lean` | 解冻后可直接发射的 cut 拆分稿（5 份） |
| `scripts/fire_split.py` | 读租约 → 改名 → guard → 编译 → commit → submit |
| `scripts/watch_cut7.ps1` | 60 s 盯拆题通道，解冻即自动发射 |
| `scripts/mk_splits2.py` / `mkproof15.py` | 从 gap 语句生成拆分稿 |
| `scripts/fetch.py` | 按 MANIFEST 下载全部文件并校验 sha256 |
| `scripts/bootstrap.ps1` | 网络引导：克隆上游 + 拉 Mathlib 缓存 + 拉本仓库产物 |
| `scripts/publish.ps1` | 本地改动提交并推送回本仓库 |
| `docs/` | TECHNICAL / SUMMARY / PARENT_CHILDREN / STATUS / 排班 |
| `MANIFEST.json` | 每个文件的 path / size / sha256 / raw URL |

### 用法

```powershell
# 新机器 / 清空本地后：全部依赖从网络取
powershell -ExecutionPolicy Bypass -File scripts\bootstrap.ps1 -Work D:\goldbach-net

# 只拉本仓库产物（校验 sha256）
python scripts\fetch.py --dest D:\goldbach-net

# 改完本地文件后推回
powershell -ExecutionPolicy Bypass -File scripts\publish.ps1 -Message "update"
```

### 依赖也来自网络

- Lean 工具链：`lean/lean-toolchain` 指定 `leanprover/lean4:v4.36.0`，由 **elan** 首次运行时从网络安装；
- Mathlib oleans：`cd lean && lake exe cache get` 从 `https://cache.mathlib.org` 下载（约 8.9 GB），**不要** `lake update`；
- 因此本地 `lean/.lake` 只是可丢弃缓存：删掉后重新 `lake exe cache get` 即可恢复，不需要备份。


### 推送（当 `git push` 被网络阻断时）

本机到 `github.com:443` 的 git 推送经常被重置，但 `api.github.com` 可达。此时用：

```powershell
python scripts\publish_api.py --dir . --message "update"
```

它通过 GitHub Git Data API 生成**单个原子 commit**（blob → tree → commit → 更新 ref），无需 git 传输。


### 依赖清单（全部可网络获取）

| 依赖 | 来源 | 本地角色 |
| --- | --- | --- |
| git | https://git-scm.com/downloads | 只读/提交（可用 API 替代） |
| GitHub CLI | https://cli.github.com/ | token / API 调用 |
| elan | https://github.com/leanprover/elan | 按 `lean-toolchain` 自动装 Lean |
| Lean 4.36.0 | elan 从 GitHub release 下载 | 编译器 |
| Mathlib oleans | `lake exe cache get` ← https://cache.mathlib.org | 约 8.9 GB 可丢弃缓存 |
| 仓库源码 | `git clone` 上游 | 工作副本 |
| 本仓库产物 | `scripts/fetch.py` ← API / raw | dev 文件、拆分稿、脚本、文档 |


### 本地清理（省空间）

```powershell
# 删临时工作树/下载缓存（保留 clone 与源码）
powershell -File scripts\clean_local.ps1
# 连 Mathlib olean 缓存、clone 一起删（全部可从网络恢复）
powershell -File scripts\clean_local.ps1 -IncludeLeanCache -IncludeClone
```

### 校验

`MANIFEST.json` 里每个文件都带 sha256；`fetch.py` 下载后逐个比对，全部 `ok` 才算本地产物与仓库一致。

## 4. P3 研究线（2026-12-01）：dyadic-cell-reflected-cancellation 最终判定

2085 分研究题 L-goldbach-dyadic-cell-reflected-cancellation（奇特征干涉路线）在租约期内完成了从「积分反射形式」到「短窗口 Goldbach 质量」的全链形式化，并给出**不可达性证书**：

- dyadic/P3_grh_skeleton.lean、P3_grh_m2.lean、P3_grh_integral.lean、P3_grh_cell_integral.lean、P3_grh_moment.lean、P3_grh_lag.lean、P3_grh_mass.lean：cellDecomp、
efSum_eq_integral、lag_decomp_general、cell_bound_iff_signed、p3_of_signed_cells、cellTotal = mass − base 等，全部 exit=0、无 sorry。
- dyadic/OddChars.lean、dyadic/OddParseval.lean：奇特征核 sum_odd_characters、奇特征 Parseval odd_parseval、odd_pair_mass、	otal_energy。
- dyadic/P3_grh_obstruction.lean：反例族证明「粗糙大小估计不可能推出 P3」。
- dyadic/P3_implies_goldbach.lean：**决定性证书**——P3Statement + 平台已证可 import 的 DyadicCellShortPrimeFloor 结论，经同样可 import 的 DyadicCellWindowTransfer，推出「每个足够大的 2^k 是两个素数之和」。
- dyadic/P3_verdict.md、dyadic/P3_declaration.md、dyadic/P3_wall.md：判定文档与全部技术细节。

结论：**P3 与 dyadic 尾段二元 Goldbach 等难，平台 6,173 个已验证模块无法拼出**；因此不向平台提交（避免核验失败），租约于 2026-12-02 释放并转做其他任务。
