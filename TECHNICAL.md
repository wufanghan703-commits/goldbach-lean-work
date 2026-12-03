# Linnik 十二次幂加权下界：归约骨架技术说明

本仓库是 **形式化骨架**（`dev/LinnikTwelveWeightedLowerDev.lean`），目标命题来自
goldbach.tech 的 `L-goldbach-linnik-twelve-weighted-lower-grh`：

> 在 Dirichlet GRH 下，对每个充分大的偶数 `N`，存在 `d ∈ [7,10]`，使十二次幂加权和 `W(N,d)` 严格大于显式上界 `U(N,d)`。

**重要声明**：骨架中目标定理本身仍是 `sorry` 占位，**从未提交到平台**；本仓库只包含
归约链的机器验证部分，不含主弧解析估计。

## 1. 定义（与平台冻结语句逐字对应）

| 名称 | 含义 |
| --- | --- |
| `wSq N n` | `sin²(πn/N)`，Selberg 权重 |
| `th n` | `if Nat.Prime n then log n else 0`（von Mangoldt 权重） |
| `cnt N M` | `Σ_{n ∈ [1,M)} th n · th(M−n) · wSq N n · wSq N (M−n)`，加权 Goldbach 计数 |
| `wf L m` | Selberg 筛的端点/中间权重（`1/3, 2/3, …, 1`） |
| `csieve d r` | `C(d,r)·(−1/5)^r / (4/5)^d` |
| `bad j` | `#{f : Fin j → Fin 4 | Σ 2^{f i} < 12}` |
| `Lfn N` | `Nat.log 2 (101*N/800)` |
| `Lefn N` | `(Lfn N − 2 : ℝ)` |
| `tupleWeight N j m` | `∏_{i<j} wf (Lfn N) (m i + 1) / Lefn N` |
| `innerSum N d r` | 对长度 `12−r` 的坐标元组加权求和 `cnt N (N − Σ 2^{m i+1})` |
| `Wfn N d` | `Σ_{r≤d} csieve d r · innerSum N d r` |
| `Ufn N d` | `Σ_{r∈[1,d]} |csieve d r| · bad(12−r) · N·log²N / Le^{12−r}` |

平台冻结语句是 `let …; U < W` 的 let 链；`theorem … _of_weighted_bound` 系列里用
`Iff.rfl` 证明了它与 `Ufn N d < Wfn N d` **定义上相等**。

## 2. 已机器验证的归约链（113 条声明，`lake env lean` 通过）

```
Wfn_split : Wfn N d = c_0·innerSum N d 0 + Σ_{r∈[1,d]} c_r·innerSum N d r
Wfn_lower_bound   : Ufn + err ≤ Wfn 的粗版（err = (3/2)^d N log²N）
Wfn_ge_pair_logsum: c_0·((1/3)/Le)^12·(1/16 Σ log p log(N−24−p)) − err ≤ Wfn
Ufn_le_const  : Ufn ≤ 4^12·(3/2)^d·N log²N
Ufn_le_sharp  : Ufn ≤ 4^9 ·(3/2)^d·N log²N        （bad 单点结构 + j≥10 时 bad j ≤ j+1）
Ufn_le_sharp2 : Ufn ≤ (4/Le)·(3/2)^d·N log²N       （每 cell 比值 ≤ 4/Le，d ≤ 11）
weighted_bound_of_density_sharp2 :
    (1 + 4/Le)(3/2)^d N log²N < c_0·((1/3)/Le)^12·(1/16 Σ log p log(N−24−p))
      ⇒ Ufn N d < Wfn N d
LinnikTwelveWeightedLowerGrh_of_density_sharp2 :
    对每个 N > (2^13−2)·2^61+4·10^18，Even N，存在 d ∈ [7,10] 与满足带条件的素数对集合 S
    使上述不等式成立 ⇒ 平台冻结语句
```

常数演进：`4^12 ≈ 1.7e7` → `4^9 ≈ 2.6e5` → `4/Le ≈ 0.07`（`Le ≥ 54`），
最终误差项 ≈ `4.1·N log²N`（d=10），与论文主弧常数 `C_{E₂} ≤ 19.8665` 同量级。

## 3. 唯一剩余的分析输入

`weighted_bound_of_density_sharp2` 的假设是初等可读的：

> 存在 `d ∈ [7,10]` 与素数对集合 `S`（每个 `p ∈ S` 满足 `N/3 ≤ p ≤ 2N/3`、
> `N/3 ≤ N−24−p ≤ 2N/3`，且 `p`、`N−24−p` 均为素数），使

```
(1 + 4/Lefn N) · (3/2)^d · N·(log N)^2
  <  (5/4)^d · ((1/3)/Lefn N)^12 · (1/16) · Σ_{p∈S} log p · log(N−24−p)
```

左边是坏集贡献加 `(3/2)^d N log²N` 的筛余项；右边是中间带 Goldbach 质量的筛权重。
这等价于论文里主弧积分的主项估计（Weil–Cosine 求和 + Selberg 上界筛 + Fejér-3 常数
`C_{E₂} ≤ 19.8665`），也是全仓库没有现成基建的部分。

## 4. 平台侧状态（2026-11-30）

- 拆题通道自 PR #6407（2026-11-29T09:58:34Z）起全局冻结，`claim --kind cut` 返回 `409 cuts_closed`。
- 本命题已被其他贡献者用「拆题子题 + 装配」抢先完成：
  `lean/Conjectures/Goldbach/LinnikTwelveWeightedLowerGrh.lean`（2.0 MB）已在 `main`。
- 因此本骨架的定位是**独立的可复用形式化**，不是平台提交物。

### 论文形主弧接口（新增）

```lean
def Pband (N d : ℕ) (S : Finset ℕ) : ℝ :=
  ((1/3:ℝ)/Lefn N)^12 * ((1/16:ℝ) * ∑ p ∈ S, log p * log (N-24-p))

theorem major_arc_suffices_seven (N) (hN) (S) (带条件) :
    (39733:ℝ)/2000 * (N * log²N) < csieve 7 0 * Pband N 7 S
      → Ufn N 7 < Wfn N 7
```

其中 `39733/2000 = 19.8665` 是论文主弧常数；对 `d = 7`，`(1 + 4/Le)(3/2)^7 ≤ 18.36 < 19.8665`，
故该接口与论文条件同形。

## 5. 机器验证证据（2026-11-30 19:40 +0800）

- `#print axioms`（完整 `lake env lean`，约 10 分钟）：
  - `Conjectures.Goldbach.LinnikTwelveWeightedDev.weighted_bound_of_density_sharp2` -> `[propext, Classical.choice, Quot.sound]`
  - `Conjectures.Goldbach.LinnikTwelveWeightedDev.major_arc_suffices_seven` -> `[propext, Classical.choice, Quot.sound]`
  - `Conjectures.Goldbach.LinnikTwelveWeightedLowerGrh_of_major_arc_seven` -> `[propext, Classical.choice, Quot.sound]`
- 文件统计：99,957 字节 / 1,838 行 / 37 个 `theorem` / **0 个 `sorry`** / **0 个 `axiom` 声明**。
- 平台冻结语句只作为 `LinnikTwelveWeightedLowerGrh_of_*` 归约定理的结论出现（早期 `sorry` 占位声明在 d=7 闭合接口完成后已删除）。
- 即：本仓库交付的是一条无 sorry 的条件归约——显式主弧不等式（论文常数 39733/2000 = 19.8665）⇒ 平台冻结的 Twelve-Weighted-Lower-GRH 语句，除标准三条公理外无额外假设。


## 6. innerSum 版主弧接口（弱化到与论文同量级）

`LinnikTwelveWeightedLowerGrh_of_inner_sum_seven` 的唯一分析输入是

`∀ N > (2^13-2)*2^61+4*10^18, Even N → (1 + 4/Lefn N) * (3/2)^7 * (N log^2 N) < csieve 7 0 * innerSum N 7 0`

即 `d = 7` 时圆法主弧项压过 `19.8665·N log^2 N` 的误差预算（`(1+4/Lefn N)(3/2)^7 ≤ 18.351… < 19.8665`）。
与 `_of_major_arc_seven` 相比，这里不再乘单点元组权重 `((1/3)/Lefn N)^12`（约 10^-27），因此条件不是人为不可达的；
`_of_major_arc_seven` 与 `Pband` 版本仍保留，作为「更保守但更弱」的充分条件。

### 6.1 两条接口互通（一致性）

`inner_sum_of_major_arc` 证明：论文形假设（`19.8665·Nlog²N < csieve 7 0 · Pband N 7 S`）
蕴含弱化接口的假设（`(1 + 4/Le)(3/2)^7·Nlog²N < csieve 7 0 · innerSum N 7 0`），
因为 `Pband ≤ innerSum`（`innerSum_ge_pair_logsum`）且 `(1 + 4/Le)(3/2)^7 ≤ 2349/128 < 39733/2000`
（`coef_le_paper`）。因此两条归约定理给出同一个平台命题，只是假设强弱不同。
