# 已被切过的开放父题（cut parents）

这 12 条开放 gap 在 main 上已有 cut 文件（条件分解），但前提（子题）未证。

| gap | 分值 | cut 文件 | 前提名（数量） |
|---|---|---|---|
| `L-goldbach-frontier-sqrt-modulus-arc-band` | None | `Cut20dd3f5dd921159ae64f7d6e.lean` | err, floor |
| `L-goldbach-binary-shift-dyadic-band-mass` | None | `Cut3f0882e9514d7e5fcbce092b.lean` | h₁, h₂ |
| `L-goldbach-finite-minor-fixed-105-dstar` | None | `Cut48fe893000f6d2ac2b3e9302.lean` | hMain, hError |
| `L-goldbach-wide-remainder-inner-floor` | None | `Cut621e5b408f5678928c2a135f.lean` | h₁, h₂ |
| `L-goldbach-mertens-tail-js32` | None | `Cut6572343416ef8333dfbf78a2.lean` | hSieve, hFinite, hTable, hTail |
| `L-goldbach-wide-signed-unconditional` | None | `Cut801ad2cd67870022983ddf06.lean` | h₁, h₂, h₃ |
| `L-goldbach-central-rough-chen-mass` | None | `Cut8cb2df995391747f8b9ae16b.lean` | atThree, awayThree |
| `L-goldbach-exception-four-sevenths-unconditional` | None | `Cut90177f1f8f2af69673ae6bfc.lean` | h₁, h₂ |
| `L-goldbach-wide-remainder-outer-floor` | None | `Cut96f438f0ffa4719bbd89cebf.lean` | h₁, h₂ |
| `L-goldbach-packet-resonant-prime-energy` | None | `Cutb7513b053b07d96ce60a0015.lean` | h₁, h₂ |
| `L-goldbach-packet-long-wheel-excess` | None | `Cutd87fec639de627e0ae1e9361.lean` | h₁, h₂ |
| `L-goldbach-farey-first-hit-late` | None | `Taskb3d1bc1b78ae4a9632051af5.lean` | hu, hm, hpe, hd |

## 用法

1. 平台拆题解冻后，或某条子题被证并合并进 main 后，用 `claim --problem goldbach --kind prove --candidates <gap>` 领取父题；
2. 若子题已证，父题可用一行 `exact Cut<key> <子题证明₁> <子题证明₂> …` 装配（cut 文件就是装配器）；
3. 注意：平台可能在子题全部通过时自动装配（`Assembly<planhash>`），抢装配要快。

最近更新：2026-11-30 第 54 轮。实现细节见 SUMMARY.md。


## 第 55 轮核查：前提全部未证（机器结论）

从这 10 个 cut 文件里用括号配对解析出 **50 条前提类型**，再去 main 全部 6,273 个 Lean 文件里找
`:<前提类型> :=` 形式的已证定理（先除注释、再去空白做规范化比对）：

- **50 条前提，0 条已在 main 上被证明。** 所以「子题已证、只差组装」的父题在当前 main 上不存在，
  抢装配这条路暂时无利可图。
- 50 条里有 4 条本身是注册 gap：
  - `L-goldbach-wide-signed-unconditional` 的 `h₁/h₂/h₃` = `L-goldbach-frontier-skirt-polylog-moduli`、
    `wide-remainder-inner-floor`、`wide-remainder-outer-floor`（全部开放）；
  - `L-goldbach-mertens-tail-js32` 的前提与自身语句的 `let M0 :=` 前缀相同（自称匹配，实为同一题的截断）。
  其余 46 条前提没有出现在任务池里，无法单独领取。

结论：这 10 个父题、以及由它们串起来的 Linnik/宽剩余链，都必须先证出前提本身；
在当前冻结 + 研究级任务的局面下，没有可自动化的得分入口。
