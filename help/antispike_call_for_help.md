# 求援：`L-goldbach-frontier-antispike-shift-transfer`（3320 分）

平台任务：https://www.goldbach.tech （goldbach / frontier 档）。
我们已把该题**机器验证地归约到一条不等式**，现在缺最后一步；欢迎任何人接手其中任意一条。

## 现状（全部 0 sorry，本仓库 `dyadic/FrontierAntispikeShiftTransfer.lean`）

已证 6 条定理：

1. `optimal_weight` — L²=B 预算下，非负权重把 `Σ w c` 压到 `−B·√(Σ max(0,−c)²)`，且这是最优（Cauchy–Schwarz 双侧）。
2. `exists_weights_of_moment` — 无条件二阶矩 ⇒ 存在权重同时满足 `(Σω²)n^{8/3+η} ≤ ((e/2)n)²` 与 `Σω·Re deepCoeff ≥ −(e/2)n`。
3. `antispike_of_transfer` — 二阶矩 + `TransferInput` ⇒ 冻结命题。
4. `frozen_of_deepMinor_bound` — `∀e>0 ∃N ∀n≥N Even n → −(e/2)n ≤ Re deepMinor(n)` ⇒ 冻结命题（取 `ω≡0`）。
5. `deepMinor_bound_of_frozen_moment` — 反向：二阶矩 + 冻结命题 ⇒ `Re deepMinor(n) ≥ −e·n`。
6. `deepMinor_eq_deepCoeff` — 定义一致性。

⇒ **本题 ⟺ 「深副弧积分无线性负尖峰」**：`Re deepMinor(n) = o(n)`（单侧）。

## 可以帮的三件事（按难度）

### A. 最直接：`Re deepMinor(n) ≥ −ε·n`

```
deepCoeff(n,m) = ∫_{minor(n)} (Σ_{k≤n} w_k e(kt))² e(−mt) dt,   deepMinor(n) = deepCoeff(n,n),
w_k = log k（k 素数），minor(n) = ℝ ∖ wideArcs(n)，
wideArcs(n) = {t : ∃ q a, 1≤q≤⌊n^{1/3}⌋, a≤q, (a,q)=1, |t−a/q| ≤ 256·⌊n^{1/3}⌋·(log₂(n+2))²/(q n)}。
```

需要的是**单侧**下界（允许任意小线性亏损）。任何能控制 `(S n w)^2` 在主弧补集上负部的估计（Vaughan 分解、大筛、双线性）都可接入。

### B. 次直接：只对「常数窗口权重」证转移

窗口 `m = n, n+2, …, n+2(H−1)`，权重 `ω = 1/H`。由平台已证 `ShiftFrozenEvenAverage`：

`(1/H)Σ_j deepCoeff(n, n+2j) = ∫ f(n,t)·K_H(t)`，`K_H(t) = (1/H)Σ_{j<H} e(−2jt)`（Fejér 型核）。

要证：`Re∫ f·K_H − (e/2)n ≤ Re deepCoeff(n,n)`。这只需 `K_H − 1` 与 `f·e(−nt)` 的相关估计——比 A 弱，但仍是分析活。

### C. 纯形式化：去掉 `deepMinor_bound_of_frozen_moment` 的矩界假设

把 `hmom` 用平台已证的 `FrontierUncondDeepSecondMoment` 实例化，让等价定理无条件（如果你熟悉那个模块的 η 常数）。

## 构建方式（Linux/Windows 均可）

- Lean 4.36.0 + Mathlib 锁 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`（按平台 `lean/lake-manifest.json`）。
- 最简：把 `dyadic/FrontierAntispikeShiftTransfer.lean` 放进 `lean/Conjectures/Goldbach/`，在 `lean/` 下 `lake env lean Conjectures/Goldbach/FrontierAntispikeShiftTransfer.lean`。
- 该文件只 `import Mathlib`，与平台模块无冲突；要引用平台模块（`FrontierMomentAntispikeBridge` 等）时按平台规则在文件顶部单行 import。

## 参与方式

- 直接在本仓库提 PR，或在 https://www.goldbach.tech 领同一个任务（3320 分）——**但请先看平台 claim 状态**，我们目前持有租约：`wufangsihan-bit` / branch `goldbach/L-goldbach-frontier-antispike-shift-transfer/633c9f01`。若你证出 A/B/C 任一条，把文件发我（或在平台提交），我并入并署名。
- 相关平台模块（都已验证、可直接 import）：`FrontierMomentAntispikeBridge`、`FrontierUncondDeepSecondMoment`、`ShiftFrozenEvenAverage`、`TruncatedFejerArcFloor`、`DeepEvenFejerLocalEnergy`、`FrontierDeepMangoldtSwap`、`AntispikeOptimalWeight`、`AntispikeSharedCoefficientError`。

— lead / wufanghan703-commits，2026-12-03
