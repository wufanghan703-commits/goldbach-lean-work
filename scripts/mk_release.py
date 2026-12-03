import os, shutil

root = r'D:\CR400BF-5033\工具\dsh-data\default-workspace\.tmp\gh_release'
if os.path.isdir(root):
    shutil.rmtree(root)
os.makedirs(root)
os.makedirs(os.path.join(root, 'dev'))
os.makedirs(os.path.join(root, 'drafts'))

src = r'D:\CR400BF-5033\工具\dsh-data\default-workspace'
shutil.copy(os.path.join(src, 'gb2', 'lean', 'Conjectures', 'Goldbach', 'LinnikTwelveWeightedLowerDev.lean'), os.path.join(root, 'dev'))
for f in ['Cut05538635585ccba812113101.lean', 'Cutb63e813c1903ce6849a26db6.lean', 'Cut45272f3891783e5f79426682.lean']:
    shutil.copy(os.path.join(src, '.tmp', 'ready_splits', f), os.path.join(root, 'drafts'))

readme = """# Goldbach Research 协作记录 + Lean 形式化骨架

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

它完成了 57 条声明，全部 `lake env lean` 通过：

- 与冻结语句逐字对应的定义：`wSq`、`th`、`cnt`、`wf`、`csieve`、`bad`、`Lfn`、`Lefn`、`tupleWeight`、`innerSum`、`Wfn`、`Ufn`；
- 权重与筛法系数：`sum_csieve`（Σ csieve = 1）、`sum_abs_csieve`（Σ |csieve| = (3/2)^d）、`wf` 端点/峰值、`sum_wf`（Σ wf = L−2）、`sum_prod_wf_div`（归一化元组权重和 = 1）；
- 单点与误差控制：`wSq_ge_quarter`（中间带 wSq ≥ 1/4）、`cnt_term_ge_band`、`cnt_self_ge_band`、`cnt_le`、`Wfn_abs_le`、`Wfn_split`、`Wfn_lower_bound`、`Ufn_le_sum`；
- 端到端归约：`LinnikTwelveWeightedLowerGrh_of_weighted_bound` 与 `LinnikTwelveWeightedLowerGrh_of_main_term`，把平台冻结语句化归为一条显式不等式：

> 对每个充分大的偶数 N，存在 d ∈ [7,10]，使
> Ufn N d + (3/2)^d · N · log²N < (5/4)^d · innerSum N d 0

剩余部分正是论文的主弧计算（C_{E₂} ≤ 19.8665、Weil–Cosine、Fejér-3、Selberg 筛），仓库中没有现成基建，因此停在骨架状态。

## 3. drafts/：三份已编译的 cut 拆分稿

- `Cut05538635585ccba812113101` → gap `L-goldbach-dyadic-exception-little-o-sqrt`（708 分）
- `Cutb63e813c1903ce6849a26db6` → gap `L-goldbach-dyn-ultrashort-restricted-hit`（994 分）
- `Cut45272f3891783e5f79426682` → gap `L-goldbach-linnik-five-unconditional`（668 分）

每份都是参数区间拆分：`(h₁ : P 限制在 x ≤ 10¹²) (h₂ : P 限制在 10¹² < x) : P` 加三行装配。均通过平台静态守卫 `local_check_proof`，本地编译 95–99 s。因平台 2026-11-29 冻结拆题（PR #6407 `Freeze new verified cuts`）未能提交，留作解冻后待用。

## 说明

- 本仓库与平台维护方无隶属关系；不含平台提交回执、密钥或私有数据。
- 所有证明文件都按平台静态守卫规则书写（无 axiom/unsafe/native_decide 等）。
"""
open(os.path.join(root, 'README.md'), 'w', encoding='utf-8').write(readme)
print('staged:', sorted(os.listdir(root)))
