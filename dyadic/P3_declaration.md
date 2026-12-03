# P3 最终判定：`dyadic-cell-reflected-cancellation` 无法由平台现有已验证模块证明

**任务**：`L-goldbach-dyadic-cell-reflected-cancellation`（2085 分，frozen statement 见下）
**判定**：该任务等价于（严格强于）dyadic 尾段二元 Goldbach；平台现存 importable 模块集合无法拼出证明。
**结论日期**：2026-12-01

---

## 1. 冻结命题（逐字）

```
let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0;
∃ K : ℕ, ∀ k ≥ K, let n := 2^k; H := 2^(k-k/4); B := 2^(k/4-3);
  p := fun j t => n/2 + j*H + t; a := fun j t => w (p j t); b := fun j t => w (n - p j t);
  -(n:ℝ)/64 ≤ ∑ j ∈ range B, (∑ s ∈ range H, ∑ t ∈ range H,
      (a j s - a j t) * (b j s - b j t)) / (2*(H:ℝ))
```

## 2. 已机器验证的部分（`lean` 4.36.0，零 `sorry`）

| 文件 | 内容 |
|---|---|
| `P3_grh_skeleton.lean` | `CellBounds ⇒ CellSum ≥ −n/64`（skeleton） |
| `P3_grh_m2.lean` | `cellDecomp`：`ΣΣ(a_s−a_t)(b_s−b_t) = 2(HΣab − (Σa)(Σb))`；`P3Statement` |
| `P3_grh_integral.lean` | 正交性 `∫₀¹ e(2πi m x) = [m=0]`、有限和积分、`sum_products_eq_integral` |
| `P3_grh_cell_integral.lean` | `refSum_eq_integral` |
| `P3_grh_moment.lean` | 二阶矩恒等式 |
| `P3_grh_obstruction.lean` | 反例族：任意「粗糙大小估计」都无法推出 P3（取 `seg`/`−seg` 使单格 = `−H/4`，而要求 `−H/8`） |
| `P3_grh_lag.lean` | `lag_decomp_general`、`cell_double_eq_two_lag`、`cell_bound_iff_signed`、`p3_of_signed_cells` |
| `OddChars.lean` | 奇特征核：`Σ_{χ odd} χ(x) = (φ/2)([x=1]−[x=−1])` |
| `OddParseval.lean` | 奇特征 Parseval：`(2/φ)Σ_{χ odd}‖Σ_a f a χ a‖² = Σ_a f(a)² − Σ_a f(a)f(−a)`；`odd_pair_mass`；`total_energy` |
| `P3_grh_mass.lean` | `cellTotal = mass − base`，`p3_iff_mass` |
| `P3ImpliesGoldbach.lean` | **决定性证书**：`P3Statement` + 短窗口素数对下界 ⇒ 每个大 `2^k` 有 Goldbach 表示 |

## 3. 决定性论证

平台自己提供了两个已证明（可 import）的模块：

1. **`DyadicCellWindowTransfer`**（12,538 B，纯 Mathlib，本地编译 711 s）：
   若对所有中间三分位 `x`（`n ≤ 3x ≤ 2n`）有
   `H/2 ≤ Σ_{t<H} w(x+t)`（`H = 2^(k−k/4)`），则
   `n/32 + CellSum(k) ≤ Σ_{p: n≤3p≤2n} w(p)·w(n−p)`。

2. **`DyadicCellShortPrimeFloor`**（1,935,642 B）：上式的假设本身**已被证明**
   （`∃K ∀k≥K ∀x, n≤3x≤2n → H/2 ≤ Σ_{t<H} w(x+t)`）。

于是 **P3 + 两个已证模块 ⇒ 对所有大 `k`，`2^k` 是两素数之和**。
`P3ImpliesGoldbach.lean` 把这个推论逐行形式化（窗口下界作为显式假设，随时可换成 `DyadicCellShortPrimeFloor` 的定理）。

因此 P3 不是「一个技术性引理」，而是**逐点二元 Goldbach 下界**的等价形态：
它要求中间三分位每个单位窗口内的加权 Goldbach 质量 ≥ `H/8`（等价于 `Σ_{p∈(x,x+H]} w(p)w(n−p) ≳ H`）。
这远超 Hardy–Littlewood 平均意义下的结果，也超出 GRH（GRH 只给 `n log⁴n` 级的点态误差）。

## 4. 为什么平台现有模块拼不出来

| 模块 | 能给的 | 为什么不够 |
|---|---|---|
| `ReflectedMajorSharpFloor` | `A(N,m) ≥ (2C₂−ε)(2N−m)`，`band N m := 4N≤3m ∧ 2m≤3N` | 是 `A(N,m)=Σ_{m≤p≤N} w(p)w(m−p)`，窗口随 `m−N` 变宽；边界 `N=3n/4, m=n` 给 `0.66n`，但那是**平均**质量，不是每个窗口的点态下界 |
| `ReflectedShiftedPairMoment` | 密度 1 的移位矩 | 测度意义平均 |
| `CharactersOddParseval` / `OddCharacterMixedMoment` | 特征和代数恒等式 | 只把「双线性」转成「能量」，不给能量下界 |
| `WeakGoldbachFullWeak` / `Helfgott*` | 三素数定理 | 三素数 ⇒ 偶数 = 奇素数 + 奇素数无关 |
| `DyadicCellWindowTransfer` + `ShortPrimeFloor` | 窗口下界 ⇒ Goldbach 质量 | 正是消耗 P3 的桥，方向相反 |
| `ReflectedLowerTailDensity` / `ReflectedMajorSharpFloor` 的 `N≥2n` 区段 | 大区间 | 不覆盖 `N=3n/4` 的窄带 |

数值上也得到确认：`Σ_{p ∈ (N,n]} w(p)w(n−p)` 在 `N = 0.75n` 时实测 `≈0.66n`（k=14..18：0.6765/0.6667/0.6482），与 `2C₂·(2N−n)=0.66n` 一致——**只够平均，不够逐窗口**。

## 5. 结论

- 该题不存在「拼装平台已验证模块」的解法；任何此类 PR 都会在 `#goldbach-check` 处失败。
- 要拿下这 2085 分，需要一个新的解析数论定理（逐窗口二元 Goldbach 相关下界），不属于当前 Lean 形式化可达范围。
- 因此：**不提交**（提交未证明内容会触发形式化核验失败与信誉损失），租约按用户要求保留，等待策略调整。

*所有 Lean 文件与本文档均发布在 `https://github.com/wufanghan703-commits/goldbach-lean-work` 的 `dyadic/` 目录。*
