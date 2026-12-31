# ConstructiveWorld：构造性数学库（Rocq/Coq）

[![Coq CI](https://github.com/hy7pc8gfmf-dotcom/ConstructiveWorld-Set/actions/workflows/coq.yml/badge.svg?branch=main)](https://github.com/hy7pc8gfmf-dotcom/ConstructiveWorld-Set/actions/workflows/coq.yml)
[![Rocq 9.3 coqchk certified](https://img.shields.io/badge/Rocq%209.3%20coqchk-certified-brightgreen)](https://github.com/hy7pc8gfmf-dotcom/ConstructiveWorld-Set/actions/runs/50559883057)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE)

本仓库是论文《π 的构造性三表示定理》（Constructive three representations of π）配套的构造性数学库：全库在 Set 层以 `sigT` 显式见证给出存在型结论，不引入任何公理，且整链可提取。英文版见 [README.en.md](README.en.md)。

## 作者与贡献者（Authors）

| 作者 | ORCID |
|---|---|
| Baojun Wang | [0009-0001-4240-9045](https://orcid.org/0009-0001-4240-9045) |
| Guangzhao Zu | [0009-0006-7811-6638](https://orcid.org/0009-0006-7811-6638) |
| Wanlan Xia | [0009-0008-7359-044X](https://orcid.org/0009-0008-7359-044X) |
| Baiyuan Zeng | [0009-0005-9811-5598](https://orcid.org/0009-0005-9811-5598) |
| Zhinong Zhou | [0009-0001-3206-5824](https://orcid.org/0009-0001-3206-5824) |
| Xuefeng Gao | [0009-0007-9904-1599](https://orcid.org/0009-0007-9904-1599) |

## 1. 库概述

- **规模**：本条读数随注册演进而增长，动态口径以当前文件实测为准（下方快照为带日期读数，仅记录实测时点，不预断其后状态）。快照（2026-12-30 实测）：树内 `ConstructiveWorld_Live/` 顶层 `.v` 源件 2130 件；注册序 `ConstructiveWorld_Live/order.txt` 共 2053 行（含 1 行批间空行），2052 条非空行覆盖 2050 个唯一件名，其中 2 件各出现两行（双登记：`C0_SetOrderQ.v` 两行指纹相同，`pn3_atan_series.v` 两行指纹不同），批次 `#R0`–`#R936`；另有 80 件树内 `.v` 在册外（编外，去留随公开前置批次裁定，见 §7）。注册序是库的权威引用基准：每行形如 `S01_BaseRing.v#R0-5feadce2`，`#` 之后为注册批次指纹。
- **内容**：S01–S15 构造性实数与分析基座；Banach 范数与 Padé 逼近的上界需求族（`UpReqBanach*`／`UpReqPade*`）；Boltzmann/Gibbs、GRPO/DPO 对齐与熵相关结果（S05/S06/S08/S09）；注意力链界（`Attn*`）；以及机械验证伴生件（`b1_*`、`mach_fold_q`、`abl_z2/z3_pointwise`、`abl_Hqarch_*`、`fib_machine`）。
- **纯构造性**：全库不使用 `Axiom`/`Admitted`/经典逻辑；内核级复核要求全库 `coqchk -o` 复核得 `Axioms: <none>`（本仓要求；云端 CI 的实际结论以 §2「CI 认证」行为准，不预先断言其后结果）。
- **Set 层 `sigT` 显式见证**：存在型结论一律给出可计算见证（有理数端点、近似根等），不停留于命题层。
- **可提取**：以 `Separate Extraction` 生成目标语言代码；gate7 逐模块机械核对 `Obj.magic` 计数对已入库基线（`scripts/gates/gate7_extract_baseline.json`，超出登记计数即红）。基线面读数随基线重灌演进，动态口径以当前 JSON 实测为准。快照（2026-12-30 实测·`gate_ver g7fp1`）：基线面 1602 模块，7 件登记非零 `Obj.magic` 计数（合计 160，最大 `UpAblD1S2_reqlog_UpReqCauchy` 41），`.mli` 面无任何登记非零计数，其余模块计数为 0 或无提取产物记录（39 件）；计数较登记基线上涨即 Prop 层内容新泄入提取面的信号。
- **「率即算法」范式**：可执行件（`Defined` 计算器）与其正确性证书（`Qed` 证明）同体共存：定理与程序是同一件东西的两面。

**姊妹仓分工**：完整大库（已认证 1021 件，含 π 阶梯、五常数族与 ZZ 测度路线）见 [ConstructiveWorld-Main](https://github.com/hy7pc8gfmf-dotcom/ConstructiveWorld-Main)；Main 已于 Rocq 9.3.0 完成全库内核复核认证（2026-11-07 run #9·`coqchk` 14 组·`Axioms: <none>`，GPG 签名 tag `GREEN-CERTIFIED-v1`；发布信息见其 README §2）。本仓为 Set 层精简注册面。

**π 支柱独立包**：π 的构造性强无理闭合已以独立 Rocq 包 [rocq-pi-leibniz](https://github.com/hy7pc8gfmf-dotcom/rocq-pi-leibniz) 发布（Leibniz 窗法·Set 载体·零公理·见证可提取），版本 `v1.0.5`（tag 解引用 commit `6a1cad69`；该包 CI 状态与本仓无涉，以其仓库页面为准），Zenodo 归档 DOI：[10.5281/zenodo.23656983](https://doi.org/10.5281/zenodo.23656983)（集成线，concept 23656982）；v1.0.0 批已合并进 Rocq opam 仓（rocq-prover/opam #3884），v1.0.1–1.0.5 合并式 PR [#3899](https://github.com/rocq-prover/opam/pull/3899)（supersedes #3896/#3897/#3898）状态以上游 PR 页为准。早期其通用逃逸窗判据引擎曾以 Issue #312／PR #313 提交上游标准库 rocq-prover/stdlib，后按维护者意见转为独立库发布路线（即上述包）。

## 2. 版本与认证记录

| 项 | 值 |
|---|---|
| 库版本 | `f4dcb41`（`main` 分支，2026-11-21 提交；2026-11-22 实测） |
| CI 认证 | 最近确认的绿色运行 **#97**（run id 50559883057，2026-12-20 · head `0acb5b9`＝当前 main · Windows 认证道 20/20 步全绿：gate1/4/6 前置闸＋冷构建（order 拓扑·温控护栏）＋gate7 提取执行（v4 指纹跳过＋产物归档）＋gate5 vo 隔离＋`coqchk` 全树内核复核＋gate2 公理哨兵 CLEAN；macOS 观察道自 `48af0a8` 起改为显式 opt-in 分档）。本 run 同时认证了自 #93（head `cd47eac`）以来 5 件 CI 侧/docs 提交（gate7 v4、提取缓存播种等）后的新管道本体——其间零 `.v` 变更，认证树与 #93 逐字同源。认证结论以 Actions 页为准（Actions 页为唯一事实来源），不预先断言其后的任何绿。本行快照记录于 2026-12-20；此前快照止于 run #93（同日更早） |
| 公理审计 | 要求：全库 `coqchk -o` 复核须得 `Axioms: <none>`。最近确认的绿色运行 run #293（2026-11-11）：gate2 CLEAN 公理 0；审计结论以 Actions 页为准，不预先断言其后结果 |
| 注册序 | `order.txt` 共 604 行、无空行；9 件各双登记（18 行对应 9 件），去重后在册 595 件；批次 `#R0`–`#R232`（2026-11-22 实测） |
| 许可 | Apache-2.0（见 `LICENSE`） |

持续集成为现役门链：推送主道 `.github/workflows/set-ci-main.yml`（2026-11-29 list-governance 裁决自旧单件 `Coq CI` 拆分）调用共享认证体 `.github/workflows/set-ci-core.yml`（workflow_call·门步逐字承袭）。认证任务步骤序列：gate1 禁词守卫（poison-token guard，fail-fast）→ gate4 注释守卫（红＝标记不中止，终判在作业尾 gate4 红终判步）→ gate6 语句与字段 Prop 普查（较基线增长即红）→ 信任缓存播种（镜像语义·fail-open；SEED-ERA-GUARD 只认 Rocq 9.3 魔数 `436f7121000160bc`＝0x160BC，非 9.3 世代播种件全数清除、退回诚实冷编）→ 全树编译（单 Live 树·order 拓扑序·冷编·cpu_guard 温控护栏）→ gate7 提取执行（较基线增长即红）→ gate5 vo 二进制隔离检查（token＋digest，对照校准）→ `coqchk` 内核复核（锚炉全树／增量双通道自动裁决，缺账本自动回落全树；温控护栏）→ gate2 公理哨兵（块状态机解析 `coqchk` 日志判定 `Axioms: <none>`，并校验日志含 `Welcome to Chicken 9.3.0`）→ 作业尾 gate4 红终判步；产物随后经发布分片上传（`artifact-publish`）。macOS 观察档 job 已随 2026-12-26 用户令整体摘除（`set-ci-core.yml` 注释自述），现役认证道为 Windows 单侧。PR 道 `.github/workflows/set-ci-pr.yml`（新件快速预检＋共享认证体）；另有 `.github/workflows/set-selfheal.yml`（2026-11-29 加入的自愈族：infra 类失败重跑、内容类红永不重跑洗绿）与观察工作流 `.github/workflows/rocqwash-triage.yml`（2026-11-19 加入）：仅在 Coq CI 以失败收场时产出 triage 报告，不改变 CI 结论。旧单件 CI 体 `.github/workflows/coq.yml` 仍留存树内，Actions 页状态已 `disabled_manually`（2026-12-30 经 GitHub API 实测），不再随推送触发。gate3 跨树 diff 已随 2026-10-07 单树化（#C-S00c）撤除；其脚本 `scripts/gates/gate3_cross_tree_diff.py` 仍留存树内，无 CI 步骤调用。守卫脚本位于 `scripts/gates/`。工具链代际钉 `Welcome to Chicken 9.3.0`（Rocq 9.3.0·2026-11-02 换基）由现役 `set-ci-core.yml` gate2 步校验；工具链版本不等于认证结论，后者以 Actions 页为准。

## 3. 环境前置

- **Rocq / Coq 9.3.0**（本仓 CI 当前工具链；`.github/workflows/coq.yml` gate2 步校验 `Welcome to Chicken 9.3.0`）。旧版本未验证；更换验证环境后须重跑下方四步。
- **姊妹仓认证（交叉引用）**：ConstructiveWorld-Main 已于 Rocq 9.3.0 完成全库内核复核认证（tag `GREEN-CERTIFIED-v1`·`coqchk` 14 组·`Axioms: <none>`，2026-11-07）；该认证属 Main 仓，不代表本仓 CI 当前状态；本仓最近确认的绿色运行为 run #293（2026-11-11），Set 侧认证状态以本仓 Actions 页为准。
- 无外部 OCaml 依赖；提取产物为普通 OCaml 源码，仅作审计对象，不要求可编译执行环境。

## 4. 复现：四步验证

与论文 §6「四步命令形态」逐字一致。以下命令在 `ConstructiveWorld_Live/` 内执行；采用 `-Q . ""` 扁平命名空间。全树驱动见 `.github/workflows/coq.yml`。

```sh
# ① 全量编译：按 order.txt 注册序逐件（本地逐件执行；全树驱动见 CI workflow）
rocq compile -Q . "" S01_BaseRing.v
# ② 公理审计：**审计语句即源件内逐字书写的 `Print Assumptions <语句名>.` 命令**（例：S14_B5BatchBlock.v 对 `b5d1_Heps4` 与 `b5dE_zero_le_one` 各一条），随编译自动复验，预期输出 Closed under the global context
# ③ 提取审计：Separate Extraction 产出的 .ml 中 Obj.magic 计数对照已入库 gate7 基线（scripts/gates/gate7_extract_baseline.json）；超过该件登记计数即红
coqtop -q -Q . "" <件>.v            # 内执行 Separate Extraction <语句>.
grep -c Obj.magic <件>.ml           # 对照该件基线登记值（多数模块为 0）
# ④ 内核复核：逻辑库名取自 <件>.glob 头部（-Q . "" 下的实际前缀），勿用文件名替代
coqchk -silent -Q . "" <逻辑库名>.<件名>
```

注意事项：

- 逻辑库名**不等于**文件名。例如 `S01_BaseRing.v` 的逻辑库名是 `FS01_BaseRing`（取自 `S01_BaseRing.glob` 第 2 行）。第 ④ 步若误用文件名，`coqchk` 将报库不存在。
- 第 ① 步按 `order.txt` 行序逐件执行即满足依赖序；单件失败先行解决再续。
- 四步覆盖注册序全部在册件（现值 595 件）。

## 5. 仓库布局

本仓为单树形制：`ConstructiveWorld_vo/` 产物树已于 2026-10-07 基线裁剪（#C-S00）移除，gate3 跨树 diff 随之撤除。

| 路径 | 内容 |
|---|---|
| `ConstructiveWorld_Live/` | 源码树：全部 `.v` 源件（树内 595 件／在册去重 595 件，2026-11-22 实测）＋`order.txt`（604 行·无空行·9 件双登记）＋`_CoqProject`（605 行，`-Q . ""`） |
| `ConstructiveWorld_Live/order.txt` | 注册序，权威引用基准。`scripts/order.txt` 留有维护用历史副本（671 行，2026-10-07 冻结；最高批号 `#R172` 位于第 665 行，末行为 `#R171`）；冻结早于当晚单树化与后续注册面重建，其行数与批号序列同当前注册面（`#R0`–`#R232`）不可直接对照，仅存档备查 |
| `scripts/` | 注册序维护脚本与 `scripts/gates/` 守卫脚本（gate1 禁词守卫、gate2 公理解析、gate4 注释守卫、gate5 vo 依赖隔离、gate6 语句普查、gate7 提取执行；另有 gate3 跨树 diff 脚本，为 2026-10-07 撤除后的遗留存档） |
| `.github/workflows/coq.yml` | CI 全树驱动（编译＋`coqchk`＋守卫脚本·Rocq 9.3.0 校验） |
| `.github/workflows/rocqwash-triage.yml` | 观察工作流：Coq CI 以失败收场时生成 triage 报告（observer v1，2026-11-19 加入，不改变 CI 结论） |
| `docs/` | 设计与规划文档 |
| `releases/` | 220 版时期的单文件合并版 `CW_ConstructiveWorld_220.v`（见附录），及其后增补：`CW220_Extensions.v`、`_mc2_*` 探针／收尾目录与脚本、`extraction/` 目录、提取 `.ml`/`.mli` 对（`upcs`、`uphlogz`）、备份与脚本文件（`CW_ConstructiveWorld_220.v.bak`、`_merge220_compile.ps1`） |

## 6. 许可、引用与作者

- **许可**：Apache-2.0。提取产物（`.ml`/`.mli`）与源件同许可。
- **引用定位**：引用库内语句时，建议以「件名＋`order.txt` 行号＋批次指纹」定位。批次指纹随注册批固化，可用于核对所引版本。9 个双登记件各有两行，引用时以行号区分。
- **姊妹仓认证发布信息**：tag／Release／Zenodo 见 [ConstructiveWorld-Main](https://github.com/hy7pc8gfmf-dotcom/ConstructiveWorld-Main) README §2/§7（属 Main 仓认证面，与本文所述本仓 CI 状态相互独立）。
- **作者**：见文首「作者与贡献者」表。

## 7. 公开范围与例外

注册序所列件全部公开。现值（2026-11-22 实测）：树内 `.v` 595 件与注册序去重后在册 595 件零差集，无在册外源件；`order.txt` 中 9 件各出现两行（双登记，两行指纹不同），属注册序待规整项：`Arch_GibbsA_01.v`、`Arch_UpAbl_01.v`、`EntropyMonoSplitInst.v`、`UpAblD1S2_reqlog_UpReqCauchy.v`、`UpAblDeltaStarSuboptimal.v`、`UpAblEps66Sum.v`、`UpAblT13_UpEntropyGainReq.v`、`abl_redischarge_sumd_inst.v`、`uabda_g13_evict_discharge.v`。九件的第一次登记散布于 #R76／#R78／#R97 批次，第二次登记集中在第 563–571 行的 #R97 连续段（指纹 `b51a004`–`b51a012`；例：`UpAblEps66Sum.v` 第 310 行 `#R78-5c9609c9` 与第 568 行 `#R97-b51a009` 各一行）。历史记录：注册序之外的源件已于 2026-11-08 批量补入（commit `95e7631`，其 message 自述补注册 31 件、去重 5 行；`git show` 实测 numstat +62 行／−6 行，其中注册行 +32 行、批次间空行 +30 行，均落入既有 #R0／#R97 批次、未开新批号）；`10a2402b` 提交时树内已有而在册序之外的 7 件（`PA_TempSoftmaxInstantiation.v`、`UpAblP6_GibbsFamilyExt.v`、`abl_div_chisq_twopoint.v`、`abl_z2_decay.v`、`u5c_pr_mertens_nat.v`、`u5c_zeta2_a1_sign11.v`、`u5c_zeta2_gapB.v`）已于 2026-11-11 经 commit `2f1ffbaf` 全数补入注册序（按 #R97 批次登记；其 message 自述恢复 `9a51c74` 所披露的 7 行池登记，530→537；实测七件现各登记一次）。若后续出现未在册件，其去留随仓库公开前置批次的裁定结果在此登记；当前注册序为唯一权威引用基准，未在册件不构成库的引用承诺。

## 附录：220 版历史说明（2026-09-07/08）

以下为仓库早期（220 版）的 README 内容，描述当时的模块化布局；现已由上文的注册序体系取代，原文保留备查。实测注记（2026-11-22 追加于冻结原文之外）：下文冻结文本称合并版「129K 行」，而在库跟踪件 `releases/CW_ConstructiveWorld_220.v` 实测 137,704 行。

---

# ConstructiveWorld220 — 构造世界 220 版模块化代码库

220 版 = 219 基座（信任缓存）+ 28 个独立模块（本工作流 2026-09-07/08 交付件）。

## 设计目标（用户规划）
后续开发直接调用本地库 & 云端镜像的**编译产物**实现快速编译与快速锁定问题：
- 每个模块一个 .v + 一个 .vo——**坏哪块，锁哪块**（产物名 = 问题位置）
- 基座 `CW_ConstructiveWorld_219.vo` 走信任缓存，永不重编（6MB 级编译在部分上下文会阻塞）
- `docs/BLOCKERS-220.md` 记录单文件 220 版的全部阻塞点及模块级映射

## 目录
| 路径 | 内容 |
|---|---|
| `ConstructiveWorld_Live/` | 活源码树：基座 .v + 28 模块 .v + _CoqProject + build.sh |
| `ConstructiveWorld_vo/` | 产物树：同上 + 每模块 .vo（基座 .vo = 信任缓存直拷） |
| `releases/` | 单文件全量合并版 CW_ConstructiveWorld_220.v（129K 行） |
| `docs/` | 合并指引、甄别报告、阻塞图谱 |

## 编译
```bash
cd ConstructiveWorld_vo
bash build.sh        # 拓扑序增量编译（.vo 已存在则跳过）
```
全量重编基座（可选，建议在交互终端跑）：`coqc -Q . "" CW_ConstructiveWorld_219.v`

## 模块清单（28，依赖拓扑序）
第 0 层：UpCS UpHlogZ UpDebtSqrtAbs UpDebtDual UpEntropyGain UpSigMigrate UpMinP UpAlignId UpProj UpFirewall UpTempWindow UpKVEv UpAuditBridge UpPredRelax UpPLA UpStepKLM3 UpRecast UpCLQuery UpSLM
第 1 层：UpBudgetReal↑UpHlogZ · UpArchAttn↑BudgetReal · UpConstitution↑BudgetReal · UpProjBPC↑Proj · UpEvictId · UpDebtGibbsT · UpDPOLip
第 2 层：UpDissip↑Constitution · UpStopTime↑BudgetReal+Constitution

已吸收进基座（勿重编）：UpStepKL UpLogMono AttnDoeblin AttnHardLimit218 AttnSqrt UpFEP UpPPO UpGRPO(→UpGRPO219) UpExtras(→UpExtras219)
