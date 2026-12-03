# antispike shift-transfer — Day-2 dossier（NO-GO 草案）

任务：`L-goldbach-frontier-antispike-shift-transfer`（3320 分，`challenge_only`）
租约：持有中（`D:\CR400BF-5033\工具\dsh-data\default-workspace\goldbach-proofs\.git\goldbach-lease.json`），第 2/7 天
冻结命题（逐字）：`∀ e > 0, ∃ η > 0, ∃ N, ∀ n ≥ N, Even n → ∃ ω : ℕ → ℝ, (∀ m, 0 ≤ ω m) ∧ (Σ_{m∈Icc n 2n} (ω m)²)·n^{8/3+η} ≤ ((e/2)·n)² ∧ Σ_{m∈Icc n 2n} ω m·(deepCoeff n m).re − (e/2)·n ≤ (deepMinor n).re`

## 1. 已机器验证的归约（`exit=0`，0 sorry）

文件（本地 `.tmp\p3char\`，已发布到 `dyadic/`）：

| 文件 | 结论 | 编译 |
|---|---|---|
| `P3GrhAntispike.lean` | 定义 `w/E/S/Q/Q₁/H/wideArcs/deepMinor/deepCoeff`；`optimal_weight`、`exists_weights_of_moment`、`TransferInput`、`antispike_of_transfer`、`frozen_of_deepMinor_bound`、`deepMinor_bound_of_frozen_moment`、`antispike_equiv_of_moment` | 57–664 s |
| `P3GrhAntispikeMass.lean` | `∫₀¹ f n t = goldbachMass n`（`goldbachMass n = Σ_{p≤n} w p·w(n−p)`） | 78 s |
| `P3GrhAntispikeSplit.lean` | `measurableSet_wideArcs`；`deepMinor n = goldbachMass n − ∫_{wideArcs} f`；`deepMinor n = goldbachMass n − major n` | 61–129 s |
| `P3GrhAntispikeGoldbach.lean` | `goldbachMass n = 0 ↔ ∀ p q prime, p+q ≠ n`（质量就是 Goldbach 表示的加权计数） | 50–107 s |
| `P3GrhAntispikeUncond.lean` | `platform_moment`（把平台已验证的 `Conjectures.Goldbach.FrontierUncondDeepSecondMoment` 用 `simpa` 转写为我们的 `deepCoeff`）、**`frozen_iff_major_bound_uncond`**：无假设的 headline 等价 | 65 s |
| `P3GrhAntispikeMajor.lean` | `major` 定义；`deepMinor_ge_iff_major_le`；**`deepMinor_bound_iff_major_bound`**：整体等价；**`frozen_iff_major_bound`**：冻结任务 ⟺ `(major n).re ≤ (goldbachMass n).re + e·n` | 326 s |
| `P3GrhAntispikeTrivial.lean` | `mem_wideArcs_of_Icc`（`1 ≤ Q₁ n` 且 `2·H n ≥ n` ⇒ `[0,1]` 每点落在 `q=1, a=0/1` 的弧内）、`deepMinor_eq_zero_of_cover`（⇒ `deepMinor n = 0`）、`frozen_holds_of_cover`（⇒ 任务不等式在该区间平凡成立） | 125 s |

**数值边界**（Python，`H n = 256·⌊n^{1/3}⌋·(⌊log₂(n+2)⌋)²`，`H/n`）：2^24 2.241、2^25 1.535、2^26 1.047、2^27 0.711（仍 `2H>n`，覆盖）、2^28 0.482（首次失效）。即：**在 `n ≲ 2^27` 整条命题是空内容，全部难度只存在于 `n ≳ 2^28`。**

**Provenance**：冻结语句里的十个 `let` 与平台已验证模块 `Conjectures.Goldbach.FrontierDeepMangoldtSwap`（line 297）及 `Conjectures.Goldbach.FrontierUncondDeepSecondMoment`（line 3793）**逐字相同**（`w/E/S/Q/Q₁/H/wideArcs/deepCoeff`），因此以上恒等式可直接 `dsimp only` 迁移到平台定义。

## 2. 等价刻画

设 `E := Σ_{m∈Icc n 2n} (ω m)²`、矩界 `Σ_{m∈Icc n 2n} ‖deepCoeff n m‖² ≤ n^{8/3+η}`。由 Cauchy–Schwarz：

`|Σ ω_m·Re deepCoeff_m| ≤ √E·√(Σ‖deepCoeff_m‖²) ≤ (e n/2)`。

故任务中的不等式由 `−(e/2)n ≤ (deepMinor n).re` 推出（取 `ω ≡ 0` 得反向），已由 `antispike_equiv_of_moment` 形式化：

**任务 ⟺ `∀ e > 0, ∃ N, ∀ n ≥ N, Even n → (deepMinor n).re ≥ −e·n`。**

再由 §1 的拆分：

**⟺ `∀ e > 0, ∃ N, ∀ n ≥ N, Even n → ∫_{wideArcs n} f n ≤ (goldbachMass n).re + e·n`。**

即：**宽弧上的积分不能超过 Goldbach 质量超过 εn。** 数值上 `goldbachMass(n)/n ≈ P_N(n)/n`（k=14/16/18 实测 0.6765/0.6667/0.6482，`half/n=0.338`，即 ≈0.66n），故本任务要求主弧/宽弧的贡献 ≤ 0.66n + εn——比「宽弧有正贡献」更弱、但仍是二元 Goldbach 型的逐点估计。

## 3. 平台已有件与缺口

| 平台模块 | 内容 | 对任务的作用 |
|---|---|---|
| `FrontierUncondDeepSecondMoment`（175 KB，已证） | 无条件 `Σ_{m∈Icc n 2n} ‖deepCoeff n m‖² ≤ n^{8/3+η}` | 提供矩界，使 §2 的等价成立 |
| `FrontierDeepMangoldtSwap`（99 KB，已证） | `‖Jdeep n (ε n) − deepMinor n‖ ≤ εn` 等 | 允许把 `deepMinor` 换成显式 Mangoldt 和 |
| `AdaptiveMinorNegativeTail`（60 KB，已证） | 自适应弧宽 `r·Q/(q n)`、`r∈[1/2,2]` 下 `−(3/4)n ≤ T(n,r)` | 常数级结论且弧系不同，不能直接套用 |
| `ShiftFrozenEvenAverage` / `TruncatedFejerArcFloor` / `DeepEvenFejerLocalEnergy` | 窗口平均 = ∫f·Fejér；Fejér 弧下界；局部能量恒等式 | 提供恒等式，缺少「窗口 → 点值」的转移估计 |

缺口一句话：**需要控制宽弧之外（即主弧补集）的 `(Σ_{k≤n} w_k e(kt))²` 的实部积分，使其与质量的差不超过 εn；这等价于二元 Goldbach 的副弧估计本身。**

## 4. 结论与第 7 天动作

1. 该任务不是「可拆的小引理」，而是与二元 Goldbach 同一难度的前沿输入；平台 6173 个已验证模块中没有任何一个能推出 §2 的不等式（`cellcmp` 0 匹配、`reuse_scan` 0 命中）。
2. 已完成的全部工作（定义、权重层、等价刻画、质量恒等式、拆分、可测性、平凡区间）都是可复核的独立贡献，已逐日发布。
3. 第 7 天（2026-12-09）如仍无突破：发布本 dossier 的最终版（含全部定理清单与哈希），执行
   `python -X utf8 tools\goldbach.py release not_a_fit`，理由写 NO-GO（任务等价于二元 Goldbach 副弧估计，平台无可用件）。

## 5. 复现

```
lean 4.36.0 + Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842
LEAN_PATH = <clone>\lean\.lake\packages\{mathlib,aesop,batteries,importGraph,LeanSearchClient,plausible,proofwidgets,Qq}\.lake\build\lib\lean + .tmp\p3char
lean.exe -o out.olean P3GrhAntispike.lean   # 依次编译 Mass / Split / Goldbach / Trivial
```
