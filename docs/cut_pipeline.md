# 拆题发射流水线（解冻即用）

工具在仓库 `cut/` 目录：`cutfire2.py`（生成/编译/计划）、`make_manifest.py`（清单）、
`plan.json`、`manifest.json`、以及 10 个**已本地编译通过**的 split 文件 `Cut<hex>.lean`。

## 现状（2026-12-03）

- 平台 cut 通道仍冻结：所有 cut gap `takes_cuts=false, cut_reason=cuts_closed`；
  PR #6796（`GOLDBACH_CUTS_ALLOWLIST`）仍 OPEN，即便合并也只放行白名单任务。
- 非 cut 可领任务全部是研究级开放题（最小 202–308 分档也是红队/解析题）。
- 本目录的 10 份 split **已全部在 Lean 4.36.0 + 锁定 Mathlib 下编译 exit=0**，解冻后可立即发射。

## 已验证清单（10/10 编译通过）

| 分数 | gap | 形状 |
| --- | --- | --- |
| 2218 | `L-goldbach-cut-23f45784cd5bd1d5849dceef` | T1 |
| 2046 | `L-goldbach-cut-e007d175d2842517a3de43ca` | T1 |
| 2029 | `L-goldbach-cut-630f3d7105fcc77342e32b40` | T1 |
| 1935 | `L-goldbach-cut-78c0ede1f98bdb9e3b392606` | T2 |
| 1920 | `L-goldbach-cut-a6166c186675a36596379a79` | T1 |
| 1906 | `L-goldbach-cut-38b794215f0a23525ceabcc8` | T1 |
| 1905 | `L-goldbach-cut-7c5686ed315ecc9eea9db24c` | T1 |
| — | `L-goldbach-cut-0ff9cb93cd6b93dc7d28fd5c` | T1 |
| — | `L-goldbach-cut-5ce05f31975318305a6ac258` | T1 |
| — | `L-goldbach-cut-da2e53820ebfaafc742ebdcf` | T1 |

（「—」表示该题在最近一次 plan 扫描中已不在候选列表，但文件仍保留备用。）

## 流水线命令

```
py cut/cutfire2.py --plan 300 --top 15        # 扫描并写 plan.json
py cut/cutfire2.py --check <gap>              # 空真检测 + 形状判定
py cut/cutfire2.py --gen <gap>                # 生成 split 到 .tmp/cutfiles2/
py cut/cutfire2.py --compile <file>           # 本地 Mathlib 编译验证
py cut/cutfire2.py --fire <gap>               # 打印发射计划（claim→写→编译→submit）
py cut/make_manifest.py                       # 汇总 manifest.json
```

解冻后的发射顺序：`claim` → 把 `Cut<hex>.lean` 拷到 `lean/Conjectures/Cuts/` → 本地编译 →
`python tools/goldbach.py submit`（保密直传，不推公开分支、不开 PR）。

## 形状与拆分

- **T1**：`∃ (xK : ℕ), ∀ (xM : ℕ), xK ≤ xM → <rest>`
- **T2**：`∀ (x1 : τ) ... , <hyps> → ∃ (xK : ℕ), ∀ (xM : ℕ), xK ≤ xM → <rest>`

拆分（纯字符串插入，前缀原样保留）：

- `child1`：在 `xK ≤ xM → ` 后插入 `xM ≤ CUT → `
- `child2`：去掉外层 `∃ xK`，写成 `∀ (xM : ℕ), CUT ≤ xM → <rest>`（T2 保留 `∀` 前缀）
- 装配：`witness = max K₁ CUT`，`le_total xM CUT` 两支，`CUT = 1000000`

其他形状（`have` 前缀链、多重 `∃`、`∀ x ≥ a` 语法糖、`∃` 嵌在定义内部）判 `unsupported`，不猜。

## 空真检测

1. 变量下界 ≥ 上界（区间为空）；
2. child2 的 `CUT ≤ xM` 与 rest 中 `xM ≤ c`（c < CUT）冲突（子命题空真）；
3. 命中即跳过，避免提交「前提不可满足」的空真命题（平台 issue #7254 / #7275）。
