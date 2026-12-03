# antispike 文档线 — Day 3（2026-12-03）状态与账号迁移

## 1. 账号迁移（本次最重要的操作变更）

- 原 GitHub 账号 `wufangsihan-bit` 已被 GitHub **封禁**：`gh auth status` 返回
  `HTTP 403: Sorry. Your account was suspended`，其名下仓库（含我们此前的 `goldbach-lean-work` 镜像）全部 404。
- 全部 GitHub 操作已切换到 `wufanghan703-commits`（`gh auth switch --hostname github.com --user wufanghan703-commits`）。
- 成果镜像已重建为 **https://github.com/wufanghan703-commits/goldbach-lean-work**（public，61 文件，commit `31304566`），
  内容与本地 `.tmp\gh_release` 一致：P3 档案、antispike Day-1/Day-2 全部 Lean 文件、NO-GO 草案、`dyadic/frontier_antispike_*.md`。
- 本地 git 曾报 `missing config key GIT_CONFIG_KEY_0`：是 Codex 应用注入的 `GIT_CONFIG_COUNT/VALUE_n` 环境变量残留（无对应 KEY）。
  修法：执行任何 git 前先 `Remove-Item env:GIT_CONFIG_COUNT` 与所有 `GIT_CONFIG_VALUE_*`。

## 2. 平台租约的真实状态

- 3320 分任务 `L-goldbach-frontier-antispike-shift-transfer` 的 claim 是以 `wufangsihan-bit` 身份登记的；
  `tools/goldbach.py` 的 handle 来自 `gh api user --jq .login`，现在解析为 `wufanghan703-commits`。
- 因此**该租约已不可提交、也不可正常释放**（身份不匹配，且旧账号被封）。本地 `.git\goldbach-lease.json` 仍存在，仅作为历史记录。
- 用户决定（2026-12-03 12:20）：**保留 antispike 文档线、暂不领新题**。因此不再 claim 任何任务，工作转为把 antispike 档案做扎实。

## 3. antispike 档案当前形态（全部机器验证，0 sorry）

| 文件（发布副本在 `dyadic/`） | 结论 |
|---|---|
| `P3GrhAntispike.lean` | 定义 + 权重层 + `antispike_of_transfer`、`deepMinor_bound_of_frozen_moment`、`antispike_equiv_of_moment` |
| `P3GrhAntispikeMass.lean` | `∫₀¹ f n = goldbachMass n` |
| `P3GrhAntispikeSplit.lean` | `wideArcs` 可测；`deepMinor n = goldbachMass n − major n` |
| `P3GrhAntispikeGoldbach.lean` | `goldbachMass n = 0 ↔ 无素对 p+q=n` |
| `P3GrhAntispikeMajor.lean` | `deepMinor_ge_iff_major_le`、`frozen_iff_major_bound` |
| `P3GrhAntispikeUncond.lean` | `platform_moment`（本地编译平台定理）+ **`frozen_iff_major_bound_uncond`** |
| `P3GrhAntispikeTrivial.lean` | `2H≥n ⇒ deepMinor≡0`（覆盖到 2^27，2^28 失效） |

headline：**冻结任务 ⟺ `Re(major n) ≤ Re(goldbachMass n) + εn`**，即「宽弧贡献不超过 Goldbach 质量」——二元 Goldbach 的核心估计。

## 4. 平台态势（2026-12-03 12:00）

- `available ≈ 1290`；头题 `L-goldbach-farey-buchstab-reflected-limit`（2288 分，brief 自述「逐偶数相关性未知」）；
- cut 通道仍 `cuts_closed`（PR #6796 OPEN，仅 allowlist 放行）；
- 夜间他人持续交存量 cut claim。

## 5. 复现

```
LEAN_PATH = <clone>\lean\.lake\packages\{mathlib,aesop,batteries,importGraph,LeanSearchClient,plausible,proofwidgets,Qq}\.lake\build\lib\lean + .tmp\p3char
lean.exe -o out.olean P3GrhAntispike.lean
# 依次：Mass → Split → Goldbach → Major → Uncond（需先编译 PLatMoment.lean = 平台 FrontierUncondDeepSecondMoment）→ Trivial
```
