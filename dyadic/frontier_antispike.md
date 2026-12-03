# Frontier / antispike 线：本轮结论（2026-12-03 凌晨）

## 机器验证的结论

`dyadic/FrontierAntispikeShiftTransfer.lean`（7 定理，0 sorry，Lean 4.36.0 + Mathlib 锁 `fc4f59e`）：

1. `optimal_weight` —— 预算 `Σω² ≤ B²` 下使 `Σω·c` 最小化的非负权重，及其最值。
2. `exists_weights_of_moment` —— 由平台无条件二阶矩给出的预算内单侧权重。
3. `antispike_of_transfer` —— 冻结命题 = 矩界 + `TransferInput`。
4. `frozen_of_deepMinor_bound` —— `Re deepMinor ≥ −(ε/2)n ⇒` 冻结命题（取 ω≡0）。
5. `deepMinor_bound_of_frozen_moment` —— 冻结命题 + 矩界 ⇒ `Re deepMinor ≥ −εn`。
6. **`antispike_equiv_of_moment`** —— 两者**等价**：

> 在平台二阶矩定理 `Σ_{m∈[n,2n]}‖deepCoeff n m‖² ≤ n^{8/3+η}` 下，
> 冻结命题（存在可行权重把线性负尖峰抹平） ⟺ `Re deepMinor n ≥ −εn`。

证明核心：Cauchy–Schwarz 给出任意可行 ω 都满足 `|Σω·Re deepCoeff| ≤ εn/2`，
于是任务不等式与单侧界互为充要。

## 为什么没有“可单独做的元件”

任务里唯一的“包装”是权重层；权重层已被平台自己的矩定理填满。剩下的内容就是
`Re deepMinor ≥ −εn` 这条解析估计本身——它等价于该窗口 Goldbach 质量下界（见
`P3_wall.md` §9 的 dyadic 版本论证），不可再分解为更弱的可证前件。

## 相关平台事实

- `FrontierUncondDeepSecondMoment`（175 KB，已证）正是所需的矩界。
- `AdaptiveMinorNegativeTail`（60 KB）给出常数级替代：坏集 `|D| ≤ C·X^{4/7}`，
  `−(3/4)n ≤ T(n,r)`（弧宽 `r·Q/(qn)`，`Q=(log₂(n+2))²`），但常数 3/4 不是 ε，
  且弧系与本题 `H/(qn)`（`H=256·⌊n^{1/3}⌋·log²n`）不同，不能直接套用。

## 可复现

```bash
./scripts/reproduce_antispike.sh /path/to/goldbach-proofs/lean /path/to/this/repo
# 期望输出: ok: 6 theorems, 0 sorry  （现为 7 条）
```
