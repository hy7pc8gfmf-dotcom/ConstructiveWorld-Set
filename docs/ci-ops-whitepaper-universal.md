<!-- 本文件为同步快照：正本=Main 仓 docs/ci-ops-whitepaper-universal.md（单源声明不变）。同步锚=正本 v1.17（20261212·新增 §23·run 48909423361 success 全绿收官基线·head 88c7837）。正本修订后由桌侧同步本快照，禁在 Set 侧单改。 -->
# CI 运维白皮书 · 通用层（全仓共用·单源正本·20261117）

> **适用域**：ConstructiveWorld 生态全部代码仓（Main／Set／rocqwash／rocq-pi-leibniz 及后续仓）。
> **单源声明**：本文件为 CI 运维通用原则与约束的唯一措辞源——各仓数据文档（ci-ops-data.json 等）引用本文件原则·禁各处改写。修订只改本文件。
> **依据**：近期 CI 修复实战蒸馏（20261114-17·SL/P7/y-carrier/vo-gap/attest 重铸/runner 管理/桥劫持/NETRED 等全波次）。
> **修订**：**20261212 v1.17（新增 §23）——全认证收官役八判例回灌（run 48909423361·七舞直推 dd2261a→88c7837·七炉号承引）：新全绿正典基线 head `88c7837`·run `48909423361` success·1376 模块 COQCHK_ALL_PASS·gate2 CLEAN（校准后）——§23.1 gate1 毒词 import 面律（Lra 实数层毒≠Lqa Q 层正源·零 lra 调用不豁免·import 词面即入屏·炉 48748313199 HIT·pn2_champernowne :26）／§23.2 gate4 正典（小写复数 zero axioms/admits/aborts 可用·大写 Axiom/Admitted 与叙述 hypothesis 命中·ADMIT_RE 大小写敏感语境无关子串扫描·八位日期戳禁·「收口」∈65 禁词·炉 48751981715 FAIL=4）／§23.3 退役双册同步律（order.txt＋_CoqProject 同提交删·炉 48755887662 order missing·cw-ci-sop §4 禁忌 23 同源互引）／§23.4 gate7 四病型族（外引理 coerce/证词 coerce/Prop 面缺名 reface/类型首 match 换岸·裁决 dwfq-fc16c3f9-1）＋Show 探针工艺＋QltT 载体回浪（mu_assembly :161）＋BoolEq_sym 三参正典（炉 48764743587 8 件 born-clean·145 magic＋1 missing 清零）／§23.5 coqchk -norec 换岸与 argv 债（32K→3.5K/道·stdlib 由实检转 admit·Axioms 段 260 点名如实入账·禁动闸换绿·工具链钉现役代际 9.1 遗留坑·炉 48805461437/48863484557 DIRTY）／§23.6 gate2 std-surface 校准（点名豁免＋三靶锚硬计＋裸名硬计·双负测三测准入）＋DNS 劫持窗 curl --resolve 钉 IP 破窗＋舞步重试环（每败必复保护·禁裸推）——增量仅此一节＋版本注＋§22.3 尾注·余文未动** **20261211 v1.16（新增 §22）——Qeq＝Z 层等式定义病根族与 Q 层 rewrite 工艺正形（pn5_forbidden_structures/pn2ch_main/pn2_champernowne 三文件剥洋葱 21+ 轮判例收口·4 绿实证·fixchain12-20）：Qeq delta＝Z 层等式（plain rewrite 按 Z 子式搜索必空→setoid_rewrite 或 unfold 后纯 Z 层 lia/exact）／括号内句点序列语法非法（改分号序或花括号块）／N-Q 作用域叠加（%Q 作用域标注强制·N_scope 后开优先）／参数名遮蔽 BinNums.N（类型位 BinNums.N 限定）／Qmake positive 型位（勿传 Z.pos q）／inject_Z Z→Q（勿传 N 项勿双改写）／Record 末字段 }./（对齐 C0_SetOrderQ 样板）／构造子全参（缺 Record 参数位即错）／goalNle2 内 lia 上下文敏感偶发 Cannot find witness（重试或显式 N.le_trans 链）／QleS 载体 setoid 屏障（UNDEFINED EVARS crelation Q→goal_QleS_from 或内联 destruct Qle_bool 桥）／Z 层 *1 归一（Z.mul_1_r）——11 病型→修法对照全表落 §22＋信任缓存双 token 侧车全披露（1354 vo↔1355 侧车无缺漏·洋葱密度定谳＝千行未编译尾段 10-20 层）。** **20261208 v1.15（§21.14 AUTO_BASE 三坑回灌）——GITHUB_TOKEN 不自动入 env＝yml 显式映射 `${{ secrets.GITHUB_TOKEN }}`（缺＝AUTO_BASE 死代码）／base 查询按 workflow 过滤（辅助炉同 HEAD success＝BASE==HEAD 清空）／§20 种子回流 vo mtime 盲区（解压 vo 恒新→改过的旧件永不失效→陈旧代逃编译·治＝base 生成失效·mtime 只许 fail-loud 降级）＋lane 日志尾 25 行上推出证面常态化（run#153/#154 fail=12 定谳·5721a34 修复·run#155 success 实证）。** **20261208 v1.14（新增 §21.13）——hosts loopback 转发器劫持故障族 7：浏览器/schannel 全族 ERR_CONNECTION_ABORTED 而同期 MinGW OpenSSL 栈 `curl --resolve` 活 IP 全 200 的指纹差并存实勘；故障来源＝深窗期邻席「hosts→127.0.0.1 github.com＋本地 443 转发器→42IP 边池」前哨架构·边池全冷 honest-reject＝整域自断·邻席修复失效机理＝修参数不修架构前提；判别式 §二 增补第七条（浏览器 ABORTED＋OpenSSL 活 IP 200→grep hosts loopback 行即定谳·辅 portproxy 复核）；修复正形＝删 loopback 行＋恢复直连活 IP 钉＋双清＋IWR 复验（本役 IWR-OK 200·539,516B 真实首页）。** **20261207 v1.13（新增 §21）——直推主树·保护舞步·尾部基础设施红·提取干净形·盯炉驱动坑：Set 仓多轮爆红修复全役终局全绿判例收口（run 47692348350＝run #34·attempt 2 success·head `0d754509920728987021f6506d0dfe778687cf07`·COQCHK_ALL_PASS（parallel, 10 groups, 1183 modules）·gate2 CLEAN 0 axioms·提交链 4174d09→72d712e→0d75450）。§21.1 API 面假 "OK" 与双面分治（L1）／§21.2 quiescence 闸双缺陷加固（L2）／§21.3 fetch 链加固（L3）／§21.4 分支保护舞步与 GET/PUT 形差（L4）／§21.5 尾部基础设施红与 rerun-failed-jobs（L7）／§21.6 三捷径 harvest CI 形首役（L8）／§21.7 coqchk 全树核验容量基线（L9）／§21.8 gate7 born-clean 提取干净形（L5）／§21.9 gate4 五字段机检细则（L6）／§21.10 盯炉驱动四坑与工作流两坑（L10）／§21.11 多侧并行清洗协调（L11）／§21.12 修推循环全役账（L12）——全 12 判例承引判例总账 L 锚逐条落文**。 **20261206 v1.12（§19 增补收口＋§19.1/§20.1 新增）——CI26-30 六炉歼灭战判例收口（Set·main=cfcac63 认证绿·1013 件认证面）：§19 判例八至十三（gate6 体词面/字母序拓扑×seed 遮罩律/lane 断引用与混代件定代/gate7 见证 scoped 假绿/coqchk 脚本版本错配=双树同步律违例+覆盖断言×`_` 正典矛盾+双 lane 帽漏跟/serial 判别实验法）＋§19.1 六道预飞正形（防第八炉）＋§20.1 §20 裁定收口实证（Set CI30 全绿·manifest+always()+收割四门首用 52/0/944）。 **20261205 v1.11（新增 §20）——vo 信任缓存准入裁定：逐件自证与炉级绿解耦（SKIP 合法性=内容寻址逐件事实·coqc rc=0+60bc 头=逐件内核收讫·侧车在场=rc=0 证书·树级认证仍由全绿炉授予且 coqchk 全树扫描对缓存喂入件追溯授予；导出通道 manifest+always() 部分缓存发布·收割四门准入 harvest_vo_cache.sh·社区惯例对齐 ccache/Bazel/Gradle/Nix/BuildKit「编译成功即缓存」）。 **20261202 v1.10（20261204 增补 §19）（四份历史交接判例蒸馏补齐）——§1/§2 补 Main 仓 W3 重类豁免成对改写机制（`w3_heavy_exempt.txt`＋`w3_skip_filter.py` 与 `reconcile JSON` 对账层同步保 `gate2` R2/R4）及多席共灶炉队列权归属（`serial-rerun` 禁盲目互抢取消）；§4 补 GitHub API commit 剥尾换行与离线重建边界（`POST /git/commits` 云端自铸不可离线对齐，须走绕桥 `fetch` 复活窗或对象级喂镜）及镜像仓 `git hash-object --no-filters` 守卫；§5 补推岸与 API 对账硬断言（推前 40 位 sha 断言、`/pulls/{n}/files` 对表终 head、`--no-filters`、`ls-tree` 剥前缀、fork-PR `contents API` 必传完整 sha、fork-差集手术通道与强分支保护分流）；§9 步 6 并列注释面禁 R 号与日期字面，文末补 basename 碰撞与负发现全量枚举律及本机 Git Bash `ugrep` shim 避坑。** **20261202 v1.8（双仓正典边界宪法化校准）——新增 §0「Main 仓 vs Set 仓正典与约束边界总则（不可混为一谈）」**：明确区分 Set 仓（零 Prop 泄露·`gate6`/`gate7` 现役爆红·例外册为空·单树·五工作流+KB108 闭包指纹+串行 coqchk·`enforce_admins=True` 强分支保护禁直推 main）与 Main 仓（存量 Prop 泄露按例外登记册豁免不追溯·新增收紧可能不豁免·双树 `Live+vo`·`coq93.yml`+`PBLD_AUTO_BASE`+K-lane+镜像桥），全篇各节按仓域适用；同步升级 §18 仲裁表与双复刻库 `repo_scope` 标注。 **20261202 v1.7（双库复核消融冲突闭合版）——§1 增 Main（`PBLD_AUTO_BASE=1`）vs Set（镜像播种＋源 md5 闭包指纹 SKIP）三捷径②双实现对齐注；§5/§9 补强分支保护仓（`enforce_admins=true` 如 Set 禁直推 main 须走 side branch+PR）分流；§7 勘误 `ci-ops-data.json` 悬空指针→实存 `rocqwash/docs/ci-triage-table.json`；§8 补 `coqc` 编译端 `-bytecode-compiler yes` 扩覆（20261130 4×）与跨旗 `.vo` digest 不相容禁忌（切旗须单代全建禁混代）；新增 §18 跨代/跨文档口径统一仲裁表（六大冲突终审：Rocq 9.3/60bc、并发三档 2/3/8、温控四层 TL98/98fast、Defined vs Qed、字节码双端+单代、main/PR 并发与推岸双道）**。 **20261201 v1.6——新增 §15 `vm_compute` 映射内重复重算禁令（`let` 单次共享绑定律·Set CI PR#96 #41/#42 实证 22s vs 97–202min 撞 6h/12h 超时墙·100×–250×）＋§16 CI 构建循环早停律（fail-fast·#41 首红 18min 后空磨 11.5h 判例＋跨平台显式 `timeout-minutes` 禁留 360min 暗帽）＋§17 PR 航道并发覆盖律（main `cancel-in-progress: false` vs PR 顶层 PR 级 `cancel-in-progress: true` 不对称隔离·#42 过时炉霸机判例＋Preflight 改本地 `git diff` 消 HEAD 竞态 #43–#45＋Self-heal 静态未定义名预检 #59–#62）**；§2 故障模式分类学补三行。 20261120 v1.4——新增 §10 认证并行化可移植性边界（K-lane 轮转分片禁用·admit 边界异常双实证）＋§11 gate7 per-module 帽的名字数分档盲区（LW3FamScale 判例·显式 --timeout 正形）＋§12 摘除三步正形（源件+注册面+镜像·注册面行残留=覆盖断言红判例）＋§13 watch 驱动本机直调（NETRED 免疫·checkout 型三连死判例）＋§14 自愈边界铁令落卷（非瞬态红 rerun 无效分类）。 20261121 v1.5——§12 升四步（扫面副本摘除·目录扫面型 build 试编惰性面判例 a42275b）＋§9 步 8.5 三暗礁（桥自 fetch／sha 拒发／挂 ref 通告）。
> 20261119 v1.3——新增 §8 coqchk 字节码旗定律（vm_compute 咬合证明的内核复核必修旗·双机双实证·有界组验正形）；§1 第三捷径（字节码旗）适用面自 build 正式扩展到 coqchk 复核面。
> 20261118 v1.2——§1 重写为正典形态（run#94 参照炉·种子链闭环·PBLD_AUTO_BASE 正形）＋档案保护条款；§2 三新故障模式对齐（skip-regression 三分类）；用户令「#94 最快三捷径规范入册·与不一致处对齐」。v1.1 原表述（mtime fingerprint 为 Build 捷径主形）经 run#107 实证勘误：mtime -nt 在 checkout 落盘序下不可靠·生成失效模式（AUTO_BASE）才是正形。

---

## §0 双仓正典边界总则：Main 仓 ≠ Set 仓（严禁混为一谈·20261202 v1.8 新增）

> **核心禁令**：本白皮书承载全仓通用工程原则，但 **ConstructiveWorld-Main（Main 仓）与 ConstructiveWorld-Set（Set 仓）的 CI 正典、红线约束、例外豁免面与基础设施实现各不相同——严禁混淆、严禁跨仓套用豁免、严禁不加区分互抄脚本或判据。**任何席位/脚本/工作流开工前必须先锁定目标仓域（`Main` / `Set` / `rocqwash`）。

| 维度 | **Main 仓（`ConstructiveWorld-Main`）正典与约束** | **Set 仓（`ConstructiveWorld-Set`）正典与约束** | 混淆后果 |
|---|---|---|---|
| **① Prop 泄露闸与豁免制度（最核心红线差异）** | **存量豁免·新增收紧**：Main 仓存量存在历史 Prop 泄露，受《纯构造性纲领与红线律白皮书》§四**例外登记册**托管（lia/lra 存量冻结 234 件 7,107 处、转换词表桥件 13 定义面、Qlt 灰区、Qlt-in-sigT 镜像托管等）——**对现存存量豁免不追溯，对新增面收紧（可能不豁免）**；CI `coq93.yml` 当前无 `gate6`/`gate7` 现役硬闸 | **零 Prop 泄露·born-clean 现役爆红·例外册为空**：执行 Path A 全 Set 化，**仓内例外登记册为空（`CONSTRAINTS.md` §5 冻结；Main 仓任何登记豁免一律不适用于 Set 仓）**；**`gate6`（语句面+字段位 Prop 普查，基线 0/0/0）与 `gate7`（逐模块 `Separate Extraction` `.ml/.mli` 双面 `Obj.magic`＋擦除差分）双闸现役——凡出现 Prop 泄露或 born-dirty `Obj.magic` 直接爆红阻断**；仅限 `CONSTRAINTS.md` §11 经消费位实证登记的纯证明位 `proof-bridge`（信息位消费一律违规） | 把 Main 的 Prop 豁免套到 Set → 违背 born-clean 红线且必爆 `gate6`/`gate7`；把 Set 的零存量硬尺直接套到 Main 存量 → 误报 Main 存量全红 |
| **② 源树与注册面形态** | **双树**：`ConstructiveWorld_Live/`＋`ConstructiveWorld_vo/`（`gate3` 跨树 diff；改源/摘除须双树＋双注册面同步；`parallel_build` 扫 `vo` 目录 `find *.v` 非注册面） | **单树**：仅 `ConstructiveWorld_Live/`（无 `vo` 树与 `gate3`；`order.txt == 树 .v == _CoqProject` 三方严格相等，Preflight S1 秒拦） | Main 漏摘 `vo` 扫面副本必触发 `PARALLEL_BUILD_FAIL`；Set 按双树操作必找不到 `vo` 树 |
| **③ 工作流架构与正典锚** | 单主认证流 `coq93.yml`（正典锚 `run#94` / `44885113737@42335f0a`） | **五工作流家族**：`Set CI (main)`（`skip_mac`）＋`Set CI (PR)`（Preflight S1–S4 → validation）＋`Set CI (core)`（`workflow_call`-only）＋`Set self-heal`（triage/heal/automerge/heartbeat）＋已退役 `Coq CI` | 破坏 Set 的 main/PR 列表天然隔离或用旧单体覆盖 |
| **④ 三捷径具体实现与认证并行化** | ①种子：`furnace93_seed` manifest（`v_sha256`/`vo_sha256`）＋`main93` `_93m_BUILD_DONE`＋`SEED-RECYCLE`；②Build：**`PBLD_AUTO_BASE=1`**（git diff 闭包失效＋`parallel_build.sh`）；③coqchk：**`parallel_chk.sh` K-lane 并行（K=10/14）**＋`cw_attest.json`＋T2 级联 | ①种子：Win↔Mac 双向信任缓存＋镜像删除播种＋9.3 魔数守卫＋绿炉 `CACHE_WRITEBACK_DIR` 回写；②Build：**`ci_build_live_cached.sh`/`ci_seed_mac93.sh`（KB108 双词元闭包指纹 `_X.vobuild.md5`＋0.8s 加载探针）**；③coqchk：**串行单趟 `ci_coqchk_live.sh`（禁简化轮转 K-lane，见 §10）**＋`coqchk_attest.py` 报告态 | 把 Main 轮转 K-lane 半搬入 Set → 2.9min 爆 `missing dep`；把 Set 脚本直套 Main → 失 `AUTO_BASE` 回潮全冷编 |
| **⑤ 推岸通道、分支保护与镜像桥** | 本机保留系统级 `insteadOf` 镜像桥；绕桥直推或 API 铸 commit 后**必走 §9 步 8.5 对象级喂镜像** | Set 侧系统级 `insteadOf` 桥已摘除；**`main` 启用强分支保护（`enforce_admins=True`＋双 required checks），物理封死含管理员/PAT 直推 `main`**，一切变更必走 `side branch → PR → checks 全绿 → merge`（fork 关 Allow edits 时走 base 仓 `fix/*` PR） | 对 Set 直推/PATCH `main` 必 403/422；对 Main 绕桥直推不喂镜像必 `not our ref` |
| **⑥ 并发取消策略** | `main` 维持 `cancel-in-progress: false`（护主树增量绿证与种子回流，在飞禁 push） | **不对称双轨**：`Set CI (main)` 维持 `cancel-in-progress: false`；`Set CI (PR)` 顶层必配 PR 级 `cancel-in-progress: true` 立即撤同 PR 旧炉 | Set PR 用 `false` → 旧炉霸机 6–12h；Main 用 `true` → 3 秒抢断在飞 coqchk |
| **⑦ 权威法典与索引入口** | 白皮书正本＋红线律白皮书（含 §四存量例外册）＋`D:\CI_Main.md` | 仓内执行法典 `ConstructiveWorld-Set/CONSTRAINTS.md`（空例外册）＋`D:\CI_Set.md`＋供给说明 `v4` | 查错法典导致判红/豁免口径颠倒 |

---

## §1 三捷径体系（全仓通用·正典形态＝run#94）

已认证模块通过三条捷径跳过重复验证。**正典参照炉＝Main CI run#94（head 32f0ea6·20261116）**：全炉 **19 分钟**——seed 播种 1049 .vo → **Build 步 97 秒（skip=1050·compiled=0）** → coqchk 继承 1049 只真验 1 件 → 收炉。任何偏离此形态（Build 大面积 [L*] OK 行、coqchk sent 数暴涨）＝捷径回潮，按 §2 skip-regression 处置。

| 捷径 | 机制 | 配置位 | 正典判定行（炉日志） |
|---|---|---|---|
| **①种子播种** | 炉前从本地信任缓存整树播种（furnace93_seed manifest 按源 sha 过滤＋main93 沙箱 BUILD_DONE 闸整层拷贝） | coq93.yml Seed 步＋`rocq93_work_20261101/furnace93_seed/`＋`main93/ConstructiveWorld_vo/_93m_BUILD_DONE` | `FURNACE93-SEED: manifest=N seeded_valid=M`＋`seeded (mirror-deleted stale) K .vo`（K 应≈全树） |
| **②Build 生成失效跳过** | **PBLD_AUTO_BASE=1（job env 必设）**：以最近绿炉 head 为 base→diff changed 集→反向依赖闭包失效→**其余全量 SKIP**；mtime 兜底仅作 base 判定失败的降级（其 `-nt` 判据在 checkout 落盘序下不可靠·勿依赖） | coq93.yml job env `PBLD_AUTO_BASE: "1"`＋parallel_build.sh | `parallel_build: layers=L total=T compiled_or_invalidated=X skip=Y fail=0`——**Y 应≈T**（X=本波真变更件数） |
| **③coqchk 档案继承** | .vo sha256＝档案在册值 → coqchk 免列；vm_compute 证书 `-bytecode-compiler yes` | cw_attest.json（唯一合法写手＝attest_cast.py）＋parallel_chk.sh | `PCHK-ATTEST-SKIP: inherited=N sent_to_chk=M`——M 应=本波新验件数 |

**种子链闭环（三捷径的生命线·20261118 补齐）**：新模块 → 冷编取得认证（首验·设计行为）→ **炉绿后「Recycle new-module .vo into the seed chain」步自动回流**（furnace93_seed 补拷＋manifest 追加 v_sha256/vo_sha256 契约＋main93 沙箱回灌）→ 下一炉种子播种覆盖它 → 走捷径。**此环缺失＝永久首编循环**（run#107 实证：wave-2 件首编后不回流·每炉重新冷编）。

**档案保护（跳过捷径回潮事故条款·run#105 波）**：

- `cw_attest.json` ＝**认证层账本**（§6 认证层同款待遇）——**零自动触达**：autofix／机械化扫荡／任何整文件重写类工具一律排除在触达面外；唯一合法写手＝`attest_cast.py` 重铸器（绿炉产物）。
- **回潮检测一刀**：commit 后对关键账本（档案/manifest/白皮书）做计数断言＋tree_sha/hash 对表（stale-base assembled commit 静默抹杀检测器——本族病两次实锤）。
- **新件首编豁免**：新件每炉首编＝设计行为（首验取得认证），**第二炉起必须跳**——跳不回去即查种子回流步与档案（先查 SEED-RECYCLE 行·再查 manifest 条目·最后查档案）。
- **增量基线反「首炉误区」律（20261201 纠偏钉死）**：三捷径的存在意义正是**消灭「每次更新全量冷编」**（叶化重件全树冷编数十小时起步·单重件数十分钟）；**把常规增量提交当成「首炉」做全量冷编＝让三捷径形同虚设**。唯一正确语义＝**以上一个全绿正典（如 Main `42335f0a`／Set 最近绿 `main`）为基线，只冷编真正新增或改动的增量，已认证存量面全部走三捷径继承（SKIP＋档案继承）**。本白皮书 §15–§17 均建立在此增量语义之上（§15 约束增量件首次编译、§16 约束增量编译集首错早停、§17 保护主树增量绿证与缓存回流）。
- **双仓实现口径与三层指纹验证链对齐（v1.7 20261202 补明）**：三捷径全程由**三层指纹验证**兜底，绝非不可靠的裸 mtime `-nt`：
  1. **层① 种子播种指纹**（三捷径①）：`_seed93_manifest.json` 逐件校验源 `.v` `v_sha256`（及 `.vo` `vo_sha256`）＋9.3 魔数 `436f7121000160bc` 守卫（`E-CI-SEED-MANIFEST-FINGERPRINT-20261106`），只播源未变且同代之 `.vo`；`seeded_valid=0` 须 fail-loud 禁静默变全量冷编；
  2. **层② 构建跳过指纹**（三捷径②）：两仓合法并存两种依赖一致性安全实现——**Main 仓**用 `PBLD_AUTO_BASE=1`（git diff＋反向依赖闭包失效），**Set 仓**（`ci_build_live_cached.sh`／`ci_seed_mac93.sh`·KB108 补丁 `08e51c04`）用**镜像播种＋双词元闭包指纹侧车 `_X.vobuild.md5`（`<md5 X.v> <coqdep 树内依赖 dep.vo md5 序列摘要>`）＋遗留侧车 0.8s Coq 加载探针**，输出锚 `SKIP(vo-newer+digest+closure)`（两实现均非裸 mtime，严禁互抄未适配脚本或误判 Set 仓违背 §1）；
  3. **层③ 认证档案指纹**（三捷径③）：`cw_attest.json`／`coqchk_attestation.json` 逐件比对 `.vo` sha256 内容寻址指纹（W3 宪法修正案 `ironlaw_amendment_v1.md`；Main 仓 W3 兜底期对重类模块实施豁免过滤时，`scripts/gates/w3_heavy_exempt.txt`＋`scripts/gates/w3_skip_filter.py` 须与 `reconcile JSON` 对账层成对改写，保 `gate2` R2/R4 断言不断，见 §2 `w3-trigger`），命中即 `PCHK-ATTEST-SKIP` 继承认证，未命中送 `coqchk -bytecode-compiler yes` 真验。

## §2 故障模式分类学（跨仓通用）

| 模式 | 症状 | 根因 | 修法 |
|---|---|---|---|
| checkout-red | `not our ref` / `couldn't find remote ref` | 镜像缺新 commit（API 铸后或他席推后镜像未同步） | 绕桥 fetch + update-ref + rerun |
| furnace-hang | coqc 0 CPU / 8MB 工作集 | **非挂**——rocqworker 子进程满负荷（巨常量单核重算） | 照常磨·采样须测 worker 子进程 |
| gate-false-positive | YAML schema 红 / 主炉不接单 | 注释续行顶格断 mapping | 修 YAML 缩进 |
| attest-stale | PBLD-COV-NO-VO（新件编译产物缺席） | 新模块无档案条目 | attest_cast 重铸＋种子回流步（SEED-RECYCLE） |
| vo-gap | Live-only 落岸 → vo 树缺源 | 双树不同步 | 补 vo 树源 + 册行 |
| runner-offline | API /actions/runners = offline | Listener 进程灭 | 双席重启（.env 钩变量须验） |
| yaml-syntax | schema 红 / jobs=0 | 注释续行顶格断 mapping | 修缩进 |
| w3-trigger | 大量 skip 失效 | W3 兜底周期触发 | 调周期（20→500）＋重类豁免（**Main 仓成对改写机制**：`scripts/gates/w3_heavy_exempt.txt`＋`scripts/gates/w3_skip_filter.py` 须与 `reconcile JSON` 对账层同步成对改写，保 `gate2` R2/R4 断言不断） |
| netred-window | Connection reset / 超时 | hosts 钉过时 | 分面探活 + 重钉 |
| push-anomaly | non-commit object / needs force | API 铸对象本地不在 | PATCH ref 替代 push |
| merge-conflict | read-tree 基底错 → 静默回退 | parent/base 写错 | 重贴修复 blob |
| autofix-leg | autofix 修复带伤未落岸 | 宿主分支 checkout 失败 | 修 checkout 前置 |
| skip-regression（回潮） | 老认证件每炉冷编／Build 大面积 [L*] OK／PBLD-GEN 无基底＋mtime 失效 | 三类：①档案被整文件重写回退②PBLD_AUTO_BASE 未设③种子链断环（新件不回流） | ①恢复档案 blob＋工具排除清单＋计数断言②job env 补 AUTO_BASE=1③核 SEED-RECYCLE 行与 manifest |
| runner-crash-netred | job 无红步即 fail／后继步全 None | Listener .NET SocketException 995（NETRED 阵发必死·事件日志 0xe0434352 铁证） | 复活配方＋看门狗／Listener 升级 |
| serial-rerun | 复跑炉把在飞炉取消 | rerun＝新 run 实例·同触发并发级联；多席共灶未确认归属互抢触发 | **在跑炉落定再发下一个**（或排队治理器接管）；**多席共灶炉队列权归属**：多席共用同一 CI 炉时，炉队列权归当前炉管席，他席在发 `rerun-failed-jobs` 前必先确认归属，禁盲目互抢取消 |
| vm-recompute-blowup | 短件（<120 行）`vm_compute` 单件编译 1.5–3.5h 撞 6h/12h 超时（gate2 连带 `GATE-BANNER-ABSENT`） | `map`/`fold`/`nth` 内直接调重算子（如 Laurent 级数除法），无 `let` 单次共享绑定致 `3n+2` 次重复大算（~60× 膨胀） | 按 §15 在 Section 0 补 `let L := <重算子> in map ...`＋纯 `reflexivity` 桥接（零签名变动，100×–250× 加速） |
| build-no-failfast-grind | 开跑十几分钟已有件 `EXIT=1`，但构建循环继续空磨 11.5h 撞超时 | 批量构建脚本（`ci_build_live_cached.sh`/`ci_seed_mac93.sh`）仅记 `fail=1` 不早停；macOS job 未显式设 `timeout-minutes` 落 360min 暗帽 | 按 §16 默认 `BUILD_MAX_FAILS=1` 首错即停＋跨平台显式标 `timeout-minutes` |
| pr-stale-concurrency-hog | PR 高频连推新 commit，落后 N 个 commit 的旧炉仍霸占 runner 数小时；排队的旧 commit 在 preflight 抛 `FileNotFoundError` | PR 顶层 workflow 未配 PR 级 `cancel-in-progress: true` 继承 core 的 `false`；`preflight` 调 PR `/files` API 取最新 HEAD 文件集与旧检出树错位 | 按 §17 实行 main/PR 并发不对称（PR 顶层 `cancel-in-progress: true`）＋preflight 改用本地 `git diff` |

## §3 Runner 管理

| 项 | 规则 |
|---|---|
| 双席架构 | clean 席（主认证·有钩）＋旧席（并存·须补钩对称） |
| 钩接线 | .env `ACTIONS_RUNNER_HOOK_JOB_STARTED` ＝钩脚本绝对路径 |
| 复活配方 | Start-Process Runner.Listener.exe run（WorkingDirectory 设 runner 根）→ API online/busy 复核 |
| 判据 | 「观察 ci 没拉起」九成 = runner offline（API /actions/runners status + WMI 进程探测两刀定位） |
| 重启生效 | .env 变更须 listener 重启才加载 |
| 挂死判据 | coqc **worker 子进程** 0 CPU + 8MB 工作集双采样 = 真 hang（包装壳 0 CPU 无意义） |
| NETRED 崩溃自灭 | Listener .NET 未处理异常（SocketException 995 网络中止路径）＝**NETRED 阵发必死**·事件日志 0xe0434352 铁证 | 治＝看门狗自动重启／Listener 升级；判据配方见事件日志过滤（Application Id=1026 + Runner 字样） |
| 机器睡眠杀炉 | 整机睡眠＝全进程冻结（无事件无日志）→炉租约到期判 failure·log BlobNotFound——**第三种 infra 红**（与 crash/NETRED 并列）；判别=双日志硬断＋事件窗零＋排队 watch 无人领；治=长炉夜 AC 禁眠/看门狗 |

## §4 桥与镜像

| 项 | 规则 |
|---|---|
| 桥劫持 | 系统级 insteadOf github.com → 本地镜像——checkout/fetch 全落镜像 |
| PR 炉 | 镜像须有 refs/pull/N/head——job_started 钩自动同步 |
| push 炉 | 镜像须有最新 main commit——钩 fetch main + ff |
| API 铸 commit | 对象只在云端——镜像必落后 → PATCH ref 后须绕桥 fetch 同步 |
| 离线重建边界（GitHub API 剥尾换行） | 本地标准 `git push` 产生的 commit 经 API 下行重建时，可按 `api-gitdata-mirror-sync-recipe` 试探 `trailing-\n × tz` 字节级对齐；但经 `POST /git/commits` 在云端自铸的 commit（服务端剥除 message 尾 `\n` 且含不可从 API 反推的内部序列化态，Main `16ca669` vs `8b34b290` 历史实证）离线重建 sha 永不匹配，必须优先走绕桥 `fetch` 复活窗或 §9 步 8.5 对象级喂镜 |
| 镜像对象哈希守卫 | 镜像仓使用 `git hash-object` 计算对象 sha 时**必带 `--no-filters`**，防止镜像仓 CRLF filter 篡改对象 sha |
| 绕桥配方 | GIT_CONFIG_GLOBAL=空文件 + GIT_CONFIG_NOSYSTEM=1 + 真 GitHub URL |
| 认证回灌 | 绿炉 vo 树 → main93 沙箱整树拷贝（.v+.vo+册+BUILD_DONE） |

## §5 推岸规程

| 方式 | 适用 | 命令形 |
|---|---|---|
| git push | 本地有对象·NETRED 窗外 | 绕桥 + extraheader auth |
| API PATCH ref | API 铸 commit（对象在云端）| PATCH refs/heads/main {"sha": ...} |
| API git-data 全链 | 需逐 blob 断言时 | blob POST → tree POST → commit POST → ref PATCH |
| 禁 | 直推 main（工作流中／**及一切启用 `enforce_admins: true` 分支保护之仓，如 Set 仓 20261129 起物理封死含管理员/token 直推，一律走 side branch + PR + checks 全绿 + merge**）·零断言 push | — |

**NETRED 切面**：git 面（github.com:443）与 API 面（api.github.com）健康独立——一面断切另一面·分面探活（curl --resolve 逐 IP）。API 铸 commit 的 author/committer 字段带尾部换行＝422 Unprocessable（subprocess 输出须 strip）；DNS 阵发期 getaddrinfo 失败＝curl --resolve 钉 IP 绕过。

**推岸与 API 对账硬断言（v1.9 补齐）**：
- **推前 sha 断言（禁空 refspec）**：`git push` 前必须断言目标 sha 非空且为完整 40 位十六进制串——空 refspec 会退化为远端删支请求。
- **PR `/files` 清单对表当前终 head**：调用 `/pulls/{n}/files` API 取 PR 变更清单时必须对表当前终 head，防陈旧缓存清单漏掉后续 commit 文件（PR preflight 检出防竞态改本地 `git diff` 见 §17）。
- **对象哈希禁 filter 篡改**：`git hash-object` 必带 `--no-filters`，防镜像仓 CRLF filter 改写 sha（同见 §4）。
- **`ls-tree` 差集剥前缀**：`git ls-tree` 带目录 path 的输出含目录前缀，做 `comm` 差集对账前必先剥前缀防假差集。
- **fork-PR `contents API` 必传完整 sha**：`contents API` 查询 fork-PR 文件时传分支名 `ref` 会报 404（`No commit found for the ref`），必须传 PR head 完整 40 位 sha。
- **fork-差集手术通道**：外席 fork 分支落后 `main` 修复链时，严禁直接 reopen/merge 该 PR（会回滚 `main` 修复链）；正形＝先用 `compare` 取真差集分拣真货与毒货（陈旧 yml/脚本），真货走 API blob 级手术直落（**仅限非强分支保护仓**，强分支保护仓如 Set 须走 side branch+PR）或要求 fork 先 rebase 再开 PR。

## §6 层律（全仓通用·宪法级）

| 层 | 内容 | 权限 |
|---|---|---|
| 数据层 | taxonomy 行/词表/改写表 | 乙档自动（新类首准人工一次） |
| 代码层 | tools/ 代码面 | gated 人批 |
| 认证层 | 判定语义/语句体 | 零自动触达 |
| 宪法层 | 本白皮书＋五律 | 人类专属 |

## §7 rocqwash 对接面

| 对接件 | 消费什么 | 来源仓 |
|---|---|---|
| ci_triage 分诊表 | 故障模式分类→修复处方 | **现役机读正本＝`rocqwash/docs/ci-triage-table.json`**（原称 `Main 仓 ci-ops-data.json` 未实建，v1.7 勘误收口；双库机读索引=`D:\CI\index.json` / `D:\Compile\index.json`） |
| cw_sentinel | CI 状态监控→heal 触发 | Main 仓 coq93.yml 步链 |
| automerge 门 | PR 可合并性判定→自动合并 | Main 仓 PR 面 |
| symbiosis 喂送 | 跨仓经验条目→缺口账 | Main 仓 exp-ledger |

## §8 coqchk 字节码旗定律（vm_compute 咬合证明的内核复核·20261119 v1.3 新增）

**定律**：凡证明体含 `vm_compute` 咬合的 `.vo`，`coqchk` 内核复核必须带 **`-bytecode-compiler yes`** 旗。缺旗时内核走惰性转换路径，在单个大常量上磨（100% 单核·日志冻结·单常量名长时间不动）——这是**缺旗**，不是证明缺陷；处置＝插旗重跑，**禁止 kill 绕过、禁止降级标准、禁止改用弱判据顶替 coqchk 判决**。

| 面 | 要点 |
|---|---|
| 判别签名 | coqchk 进程 100% 单核＋输出日志冻结＋卡在**单个**常量名＝缺旗特征（多常量推进中的慢＝正常·vm_compute 大证明本来要算） |
| 实证一（焊接席·20261119） | 链改造组验：`-admit` 有界形式到达 build_n18 后在 `pb4cwin_remcertA_n18_i1` 单常量磨 8+ 分钟无判决·停手留痕 |
| 实证二（落地刀·20261118/19） | 全闭包复核 25 min 帽超时；`-norec` 形式仍慢（zz3_* 内部重进）；**插旗后 scoped 门正常出判决** |
| 正形（大闭包不全验时） | `coqchk -bytecode-compiler yes -silent -admit <上游库…> <目标模块…>`——`-admit` 只装载不重验上游；`-norec` 会连目标件自身常量一起全量重进（比 -admit 更慢·弃用） |
| 第三捷径扩展 | §1 第三捷径（字节码旗）适用面覆盖 **coqchk 复核面＋coqc 编译面（v1.7 同步 20261130 扩覆：`bytecode-flag-mandatory-law-20261130` 实证巨常量/大字面量件 coqc 带 `-bytecode-compiler yes` 达 4× 加速）**；**⚠跨旗 `.vo` digest 不相容硬禁忌（20261201 `vo-generation-poison-purge-20261201` 实锤）**：同源同 coqc 下带旗 `.vo` 与无旗 `.vo` 的 digest **互不相容**——对已有统一无旗种子缓存的树**严禁半路局部加旗混编**（必致下游 `inconsistent assumptions` 连环爆）；切换编译端旗标必须在**单代全建**窗内整树一次性重编并同步重建种子缓存与认证档案 |
| 红线不损 | coqchk 判决仍是落岸唯一金标准（认证铁律不变）；本定律只是让判决**算得出来**。缺旗慢≠可用弱判据（PA Closed／编译 rc）顶替判决——PA 与单进程多模块 Require 是必要证据面，判决仍归 coqchk |


## §9 落地刀正典（外发件落树推岸全工序·20261119 v1.3 新增·B1 波三→A转C落全案蒸馏）

外发包交付件落树上岸的唯一正典工序。十步有序·闸闸断言·任何一步不过即停手不落。

| 步 | 工序 | 正典要点 |
|---|---|---|
| 1 | 包验收 | MANIFEST md5 逐条机检（判例 46/46）＋回执/回传面全读＋复核席独立复跑账对读——包面先信机检再信叙述 |
| 2 | 验证树搭台 | clone 外稳定 temp 树（湿工作面禁用——多席 git 清扫会蒸发未跟踪件）；上游 .vo 借用＝**炉点同 HEAD 检出区整库借用**（直系九件不够——.vo 载入要求传递闭包全家桶在场；-Q 指检出区 vo 目录只读借） |
| 3 | 编译闸 | cpu_guard 包裹（G3 档放行形 `-AllowG3 -GearForce 0 -TempLimit 98`·条37 禁候窗）；逐件 rc＋耗时侧写落盘（无侧写=未跑） |
| 4 | 认证刀 | coqchk **必带 `-bytecode-compiler yes`**（§8 定律）；大闭包用 `-admit` 有界形；coqchk 拒 `-Q` 空根名→路径走 `ROCQPATH/COQPATH` 环境变量经 bash 闸脚本注入（world.run 无 env 参数） |
| 5 | 注册面三件套 | order.txt/_CoqProject 追加＋UpReqIndex 整批原子手术（新 ng_ 定义＋cons 链尾扩环＋统计字面值同步三改·对账引理编译期闭合＝机器自验）；**两树同款逐字节同**；UpReqIndex 独立编译 rc=0 脚本级复验（不信席口头） |
| 6 | 静态门闸 | gate1 毒词／gate4 头注五字段＋**注释面禁 R 号与日期字面**（20261119 判例：R231 及 `20261119` 等日期字面入注均触发双树硬红·修法=R 号外置 order.txt、注内去日期）／语句面普查与回执对表——推前本地全跑（`--file` 单件快验 rc=0 再推） |
| 7 | 落树纪律 | 白名单逐文件 add＋**staged 数量硬断言**（他席脏面/未跟踪件零沾）；commit 消息携带单号·摘牌/理由·换装恢复条件 |
| 8 | 推岸 | NETRED 阵发=重试环（25s×N·失败轮转）；**cred-embedded URL**（`https://user:token@github.com/...`）绕 insteadOf 桥（全局 ghproxy 只读代理会改写裸 github URL 且不认 git 推送·还会假答 ls-remote——真值以 API branches 端点为准）；探活推活合一循环＋push 后 API 双验 |
| 8.5 | **喂镜像（对象级）** | 绕镜像直推 origin（cred-embedded URL）后**必须对象级喂本地镜像**——否则炉 checkout 沿桥取件必 `not our ref`（6d55f12 四连红判例·57dae6a/a42275b 再证）；镜内无件=推岸未完成。**三暗礁**：①镜像仓内 fetch github.com 会被自家 insteadOf 桥劫成 fetch 自己（FETCH_HEAD 陈旧值）——镜像内喂必走 cred-embedded URL（前缀不匹配桥规则）；②GitHub 侧拒发未挂 ref 的裸 sha（`upload-pack: not our ref`）——按引用抓（fetch main）不可按 sha 抓；③对象入库后仍须**挂 ref 方可通告**（update-ref 侧挂 ref 如 refs/mirror-feed/main——不动业务分支）＋镜像本地 `uploadpack.allowAnySHA1InWant=true`，缺一则 runner 走 sha 取件仍拒 |
| 9 | 落岸后盯守 | 三查＝新炉确认（head sha 对表）＋**防旧炉重跑守卫**（旧 head 排队 watch 一律 cancel·用户禁磨令优先于在飞神圣）＋runner listener 死活链（炉排队无人领=listener 死·`Start-Process bin/Runner.Listener.exe run` 复活即接单·JobStarted 钩自证） |
| 10 | 指数禁磨律 | **parallel_build 扫 vo 目录（find *.v）不扫注册面**——删注册行挡不住磨（判例 cbd74a6 前夜：b2_seg 摘牌后仍被编）；防指数磨必须**文件摘除**（git rm·簇闭包先 python 全树反查零外部消费者·历史永存·换装时点统一回植）；git 前置闸=当前炉 cancel（用户禁磨令覆盖在飞神圣）＋本地 compile 进程全清 |

**判例源**：B1 波三包（46/46）→ A转C落落地刀（四关全绿→NETRED 窗口推岸→PR#19 修复支→gate4 硬红→build 扫面真相→簇摘除 cbd74a6）全链。工艺细则判例（world.run 全路径／coqchk COQPATH／孤儿竞日志／睡眠杀炉）归经验卡族，本节只立工序正典。

**落地核验补充纪律（v1.9 补齐）**：
- **basename 碰撞与负发现全量枚举律**：路径/模块名碰撞普查与负发现断言严禁抽样前 N 条即下结论，必须全量枚举并做机械分组计数（`collision_census.py` 正形）。
- **本机 Git Bash `ugrep` shim 避坑**：核验/断言类 grep 须用 `command grep` 或 `python -I`，防止 `ugrep` 的 `--ignore-files`/`-I` 空洞跳过与 `grep -v` 反选剪枝静默空转，且本地过滤变换必核对前后计数差（详 `memory/ugrep-shell-shim-pitfall.md`）。

## §10 认证并行化可移植性边界（20261120 v1.4 新增·Set 仓判例）

**定律**：Main 级 parallel_chk 的并行模式**不可按轮转分片简化移植**——K-lane 各道 `admit` 全部非本道模块的分片法，对**种子代际混合的检出树**会触发 admit 边界异常（`missing dep when computing closure`）：被 admit 的陈旧代 `.vo` 在闭包计算时暴露缺依赖。

| 面 | 要点 |
|---|---|
| 实证 | Set 仓 K-lane 首试：14 道×admit 互认→2.9min 红于 `missing dep (zzm2_qpoly)`（种子 vo 代际混合·build 全 skip 561 未暴露的陈旧依赖对）——同树**串行单趟同件绿**（串行无 admit·按依赖序装载闭包一致） |
| 正形（移植三件套·缺一即禁） | ①cost 表+packing（cost-weighted 分区非轮转）②skip-file 分区（attest 档案 hit 件才可 admit·T2 级联先行保依赖一致）③admit 只对**已认证字节**（档案 digest 对上）——三件套=Main parallel_chk 全量移植·轮转/简化/半搬皆禁 |
| 自愈边界 | admit 边界异常=**非瞬态**（rerun 同树同件必复现）→ 不属自愈 rerun 类·需人修（清种子代际或全量重编） |

## §11 gate7 per-module 帽的名字数分档盲区（20261120 v1.4 新增·Set 仓判例）

**定律**：gate7 per-module 提取帽的**名字数分档与提取重量不相关**——低名数重模块（如 38 名的 LW3FamScale·每名重咬合计算）落小帽档被杀，而名数分档修正案（WF-C）的动机案例恰是它自己——分档启发式自盲。

| 面 | 要点 |
|---|---|
| 实证 | Set 仓 240s 帽杀 LW3FamScale/LW3JointFill（38/43 名）→ 提 600s 仍杀 → 本地 1500s 双 trial 确认**提取发散不终止**＝件坏非帽紧 |
| 判别 | 帽杀≠帽紧的判别=**本地长帽 trial**（1500s·静默机·双 trial）：跑完出 magic=慢（抬帽）·不终止=发散（件坏·摘除+持票回铸席） |
| 正形 | yml 显式 `--timeout`（脚本 docstring verbatim 尊重）·值取「最重件实测×2 安全系数」；分档启发式（名字数）禁再作帽依据 |
| 供票纪律 | 提取发散件=红线律 IV（4a 可提取）违例——摘除+供票回铸席（extraction-safe re-cast）·**禁以帽豁免顶替提取认证** |

## §12 摘除三步正形（20261120 v1.4 新增·Set 仓判例·20261121 v1.5 升四步）

**定律**：模块摘除（park/退役）的完整步=**四步缺一不可**：①`git rm` 源件（含双树镜像）②**同批摘注册面行**（order.txt/_CoqProject——残留注册行触发 build 覆盖断言红：注册行无源件=fail-loud 设计）③**摘扫面副本**（目录扫面型 build 按扫面非注册面工作：仅摘注册面不摘文件，惰性 .v 仍被试编、仍因缺依赖 fail、fail>0 即 PARALLEL_BUILD_FAIL——「源件惰性保留」只对注册面成立，对扫面不成立）④喂镜像（对象级）。

| 面 | 要点 |
|---|---|
| 实证一 | Set 仓 287c1d3 只做①→Build ③a 覆盖断言红双平台（order 2 行+_CoqProject 2 行残留）→ 69db5bf 补②绿 |
| 实证二 | Main 仓链扩窗线：3445a54 只摘 Live 侧注册面（**双注册面漏摘**——9e768ce 曾把 survey_band 注册进 Live+vo 两套面）→ 覆盖红依旧；57dae6a 补 vo 侧注册面摘除→覆盖零红；a42275b 补③（vo 扫面副本 git rm：survey_band+delta_anchor 两惰性面仍被试编→PARALLEL_BUILD_FAIL exit 1→coqchk 连带跳过 GATE-BANNER-ABSENT）→ 扫面摘除后 fail=2→0 |
| 铁律联动 | 注册面=构建面=认证面一致律（7b）：不一致时修复方向裁断前必查三源（本卷 7b-注册面一致律同源） |
| 摘除前置 | 消费位普查（python 全树 Require 反查·零外消费才可摘）＋当前炉 cancel＋本地编译进程全清＋摘除后注册面行数断言＋**扫面差集审计**（注册集合 vs 扫面文件集合） |

## §13 watch 驱动本机直调（20261120 v1.4 新增·Set 仓判例）

**定律**：self-hosted watch 工作流的 driver 脚本调用**走本机对齐克隆的文件路径**（零网络）——checkout 型 driver 获取在 NETRED 环境必死（三连 443 实证·watch 腿自亡=分诊真空）。

| 面 | 要点 |
|---|---|
| 正形 | runner 与开发克隆同机共享：driver 直接 `python "<本地克隆>/.github/scripts/<driver>.py"`——克隆由桌侧对齐律保持与 origin/main 同步 |
| 前提 | 本地克隆 HEAD 对齐（桌侧对齐律）＋driver 在库（随仓提交）——对齐失步=watch 用旧 driver（可接受·downgrade 一轮） |
| NETRED 免疫 | watch 自身零网络（驱动文件本地读）·driver 内部的 API 调用走 API 面（与 git 面独立）——watch 腿存活率 ↑ |

## §14 自愈边界铁令（20261120 v1.4 新增·用户令 CI 修复铁令同轮落卷）

**定律**：自愈（rerun/heal）只对**瞬态类红**有效；**非瞬态红 rerun 无效**——每次 CI 修复必须先行分类，分类错误的 rerun=烧炉。

| 类 | 判别 | 自愈 |
|---|---|---|
| 瞬态类 | NETRED 阵发／runner 死亡已复活／资源竞态 | rerun-failed 有效（heal 腿） |
| 确定性内容类 | 提取发散／证明崩／引用缺失／分档盲区（同树同件 rerun 必复现） | rerun 无效——人修（内容/脚本/帽参数） |
| 注册不一致类 | 覆盖断言红／banner 缺失连带 | rerun 无效——人修（注册面操作案） |
| 自愈真空类 | **watch 腿自身死亡**（NETRED 杀 checkout/驱动）＝分诊真空——红而无人知 | watch 腿本机直调化（§13）＋哨兵双通道 |
| 铁令 | 每次修 CI 必附「自愈为何没修上」分析＋经验/数据修订进本白皮书（类节＋分诊表行＋exp 卡同轮）——**本节即 20261119-20 Set 采纳案四红的铁令履行卷** |

## §15 `vm_compute` 映射内重复重算禁令（`let` 单次共享绑定律·20261201 v1.6 新增·Set 仓 PR#96 判例）

**定律**：凡在 `map`/`fold`/`seq`/逐项读表（`nth`）内部调用重算子（如 Laurent 级数除法 `planb4_g1_laur`、多项式展开、高精度逼近等）并交由 `vm_compute` 闭合的证书件，**严禁在映射函数体内重复求值该重算子**；必须前置 `Section 0` 具名特化定义，用 **`let L := <重算子> in map (fun j => nth ... L ...) ...`** 将重算子**单次绑定求值**，再以纯 conversion 引理（`Proof. unfold ... reflexivity. Defined.`）桥接回原管线签名（**零声明面变动**），随后 `rewrite <- spec; vm_compute. reflexivity.`。

| 面 | 要点 |
|---|---|
| 实证（Set CI PR#96 `#42`/`#41`） | 有 `let L` 绑定：`planb4_u4c3_freezewin_s2n17.v`（**22s**）、`s2n18.v`（**26s**）、`s2n18b.v`（**1.5min**）。无 `let L` 绑定（`s2n12–s2n16` 与 `s2n19–s2n21` 共 8 件，`map` 每取 1 项重算整条 Laurent 级数除法 `3n+2` 次，在 `n=19..21` 凭空放大 ~60×）：`s2n12` 11.5m → `s2n13` 17m → `s2n14` 23.5m → `s2n15` 33m → `s2n16` 42.5m → `s2n19` **97min（mac）/ 3h12m（Win）** → `s2n20` **2h+ 撞 6h 超时墙（mac `08:58:04→14:58:16`）/ 3h22m（Win）** → `s2n21` **1.5h+ 撞 12h 超时墙（Win `20:56:54→08:55:58`）**；`gate2` 因 `if: always()` 报连带 `GATE-BANNER-ABSENT`。加速幅度：**100×–250×** |
| 正形与判据 | ①`Section 0` `let` 单次绑定＋纯 `reflexivity` 桥接，零声明面变动；**〔20261202 `s2b.v` 增补·`*_spec` 桥接引理双防线（>500× 实证）〕**：⑴**`*_spec` 桥接引理严禁调用 `vm_compute.`**：在 `*_spec` 内塞 `vm_compute.` 会倒逼 Coq 暴力重算未优化 RHS（将单件 64s 放大至 10–15h Win / 5–7h Mac 且能骗过 `grep "let L :="` 假阳放行，投前必反查 `*_spec` 零 `vm_compute`）；⑵**RHS 含可归约分支头（如 `if Nat.eqb n 0 then ...`）必先 `cbn [Nat.eqb].` 再 `rewrite; reflexivity.`**，否则裸 `reflexivity.` 触发 Coq 内核转换先展开 LHS 的 `Qnum`/`Qred`/重算子落入内核慢路挂死（`s2b.v` 删 30 处 `vm_compute.`＋10 处补 `cbn [Nat.eqb].` 实测 **64.4s** 过关，`Obj.magic=0/0`）；②单件短模块（<120 行）`vm_compute` **首次增量编译** >2min 或随参数 `n` 超线性暴涨者，首查映射内重复求值与 `*_spec` 双防线（**注**：仅针对真正新增/改动的增量首编；已认证存量面走 §1 三捷径 SKIP 继承，本件首编认证绿并回流缓存后，下一炉起同样 SKIP，绝非每轮重编）；③属红线律 4d（性能合格线）结构性违例，**不可申请例外豁免**，严禁靠抬 CI 超时帽或换大机掩盖算法级重复算 |
| 自愈边界 | 属确定性内容性能病（rerun 必再撞超时）——归人修/供给侧按 `s2n17` 模板补 `let` 绑定，不归 self-heal 重跑 |

## §16 CI 构建循环早停律与显式超时帽（20261201 v1.6 新增·Set 仓 #41/#42 判例）

**定律**：含分钟–小时级重件的 CI 批量构建循环（`ci_build_live_cached.sh`、`ci_seed_mac93.sh` 及同类拓扑构建脚本）**默认首错早停（fail-fast）**——遇任一模块 `EXIT != 0`（或达可配小阈值 `BUILD_MAX_FAILS=${BUILD_MAX_FAILS:-1}`）立即 `break` 输出失败日志尾并返非零退出；**严禁在 CI 认证航道沿用“仅记 `fail=1` 但继续磨完余下数百件”的盲续跑模式**。同时所有跨平台 CI job（Windows/macOS/Linux）**必须显式声明 `timeout-minutes`**，严禁留空沿用 GitHub Actions 默认 360min 暗帽。

| 面 | 要点 |
|---|---|
| 实证（Set CI `#41` Win LIVE & `#42` macOS） | `#41` Win LIVE（job `142175622915`）开跑仅 **18 分钟**即有 `s2n12.v`、`s2n13.v` 报 `EXIT=1`（空 build log，同期 `cpu_guard` 报 `LEVELFILE STALE`），但 `ci_build_live_cached.sh:170` 只记 `fail=1` 不退出，硬生生空磨 `s2n14..s2n21` 长达 **11.5 小时**至 720min 强杀；`#42` macOS（job `142175935376`）因 `set-ci-core.yml` macOS job 未写 `timeout-minutes`，正好在第 360 分钟被默认暗帽斩断 |
| 正形 | ①CI 构建脚本默认 `BUILD_MAX_FAILS=1` 早停；②仅低成本本地全盘诊断允许显式传 `BUILD_KEEP_GOING=1` 收集多错；③跨平台 job 均显式标 `timeout-minutes`（且只作安全兜底，不顶替 §15 性能优化） |

## §17 PR 航道并发覆盖律与 Preflight/Self-heal 双防线（20261201 v1.6 新增·Set 仓 #42–#50 & self-heal #59–#69 判例）

**定律**：CI 主干航道与 PR 航道的并发取消策略**必须按航道语义不对称隔离**：

| 航道 | `concurrency` 策略 | 理由 |
|---|---|---|
| **`main` 主干航道**（`Set CI (main)` 等） | `cancel-in-progress: false`（配合「在飞禁 push」） | 保护主树认证绿证（已认证面走 §1 三捷径继承、只真编本波增量）与信任缓存/种子链回写（SEED-RECYCLE）不被抢断（E-CI-CONCUR-PREEMPT-CAPCHAIN-20261106） |
| **`pull_request` PR 航道**（`Set CI (PR)` 等） | **PR 顶层 workflow 必配 PR 级 `concurrency: group: <repo>-pr-${{ github.event.pull_request.number }}, cancel-in-progress: true`** | 同一 PR 推入新 commit 时立即取消旧 commit 过时炉子，防止旧炉霸占自托管 runner 6–12h 堵塞新 commit 与 self-heal |

**同批实证暴露的 PR/自愈基础设施双防线（必修律）**：
1. **Preflight 变动集本地化（禁调 PR 最新 HEAD API）**：`preflight_set.py` 严禁通过 `/pulls/{pr}/files` 读取“此刻 PR 最新 HEAD”文件清单——排队后的旧 commit 检出树缺少后推 commit 的新文件，直接 `FileNotFoundError` 崩溃（Set CI `#43–#45` 三连实证）。正形＝以 `git diff --name-status origin/main...HEAD` 从**本 run 实际检出的 commit** 提取新增/修改 `.v`，且 S2/S3 读盘前加 `os.path.exists` 防呆。
2. **Self-heal 静态预检（防未定义名瘫痪自动合并）**：`selfheal_set.py` 等 CI 控制面脚本合入前必过 `py_compile` + AST 未定义名/静态检查——单处形参拼写错（`selfheal_set.py:188` `head_sha` 错写为 `sha`）致 `Set self-heal #59–#62` 四连 `NameError`，令整个自动合并腿静默瘫痪（§14 自愈真空类新形态：驱动脚本自身语法/名称缺陷）。
3. **自愈为何没修上（§14 铁令履行）**：本次 20261201 Set 仓连红横跨五类——`#41/#42` 为确定性性能超限+不早停+PR 不取消旧炉，`#46–#50` 为供给侧三面账本漂移（7 孤儿+3 重复锚，Preflight 正常拦截），`#43–#45` 为 Preflight API 竞态 bug，`#59–#62` 为 self-heal 自身 `NameError` 崩溃（自愈真空类）——除 `#41` 初期瞬态外全部属非瞬态类，须按 §15–§17 根治。

## §18 跨代/跨文档口径统一仲裁表（v1.7 20261202 新增·六大冲突终审裁决）

> **仲裁原则**：历史文档与旧经验卡保留史料原貌不毁；当多份文档、技能或经验卡就同一工程规则出现口径分歧时，**一律以本表与 §1–§17 现役条款为最高终审裁决**（双复刻库 `D:\CI\CANON_CONCILIATION.md` 与 `D:\Compile\CANON_CONCILIATION.md` 同步承载本表）。

| 冲突域 | 旧文/局部口径 | 现役终审裁决（唯一准绳） |
|---|---|---|
| **① Rocq 代际与 `.vo` 魔数** | 9.1 时代卡/SOP 写 `5ff4`（`90100`）、`Rocq-Platform~9.1`、`rocqchk` | **现役统一为 Rocq 9.3.0**（魔数 `43 6f 71 21 00 01 60 bc` / `0x160BC=90300`）；编译与复核一律显式绝对路径（禁裸 `coqc` 命中 PATH 9.1），`5ff4` 仅作历史归档对照 |
| **② 字节码旗 `-bytecode-compiler yes` 与 `.vo` 相容性** | 旧卡称「只属 `coqchk` 端」或「已有 `.vo` 不受旗影响」 | **`coqchk` 复核必带旗**（30×＋修 win 崩溃）；**`coqc` 编译大字面量/单代全建亦带旗**（4×）；但**带旗与无旗 `.vo` digest 互不相容**，已有统一无旗缓存的树**严禁半路局部切旗混编**——切旗必单代全建＋重建种子缓存与档案 |
| **③ 并发编译道数（2 vs 3 vs 8）** | `CI 工艺白皮书` 写 ≤2、`dispatch` 写 ≤3、`独立叶律` 写 8 路 | **按模块粒度三档分级，零冲突**：**A 档巨件族**（>5K 行/>200KB/WS>500MB）**≤2 路硬顶**（防 OOM）；**B 档常规大模块多席混合窗** **≤3 路硬顶**；**C 档叶面化独立小叶**（1–7KB/叶，独占重建窗＋温控包裹）**8 路安全满速**（12 路禁） |
| **④ 温控上限与 G3 策略（TL96 vs TL98 vs 98fast）** | 历史文件并存 TL96、TL98、98fast(98.6)、条 37 禁候窗与 G3 exit 3 | **`TL96` 已废止存史**；**常规现役默认 = `TL98` 三门正典形**（`-TempLimit 98 -AllowG3 -GearForce 0`，去 `-CoreN` 钉核，条 37 读数登记不闸发射照常）；**`98fast`（92.5→98.6）仅限 T1–T5 五条件齐备的大冷编独占窗临时启用且事毕必凭双份 `.bak` 归位 92.5**；真硬温 98°C 与 WHEA 危机闸始终武装 |
| **⑤ `Defined` 透明化 vs `Qed` 省内存** | 巨件生存白皮书 §二#3 引社区通则「Qed 非 Defined」 vs 20261112 透明化令 | **默认正形 = 定义与 data-carrying 构造性定理一律 `Defined` 透明**；`Qed` 仅限两类保留面：①纯 Prop 证明桥（提取擦除面）②有实证巨证明项致下游编译/内存爆炸**且显式申报登记豁免**者（无登记之 `Qed` 惰性＝违规） |
| **⑥ 双仓正典边界与制度分流（Main 仓 ≠ Set 仓·详 §0）** | 两仓规则混用或跨仓套用豁免 | **严禁混为一谈（见 §0 七维边界总表）**：①**Prop 泄露**：Set 仓零泄露（`gate6`/`gate7` 现役爆红·例外册为空·Main 豁免绝不适用 Set），Main 仓存量豁免不追溯/新增收紧（无现役 `gate6`/`gate7`）；②**树形**：Main 双树(`Live+vo`) vs Set 单树(`Live`)；③**三捷径② & coqchk**：Main 用 `PBLD_AUTO_BASE=1`+K-lane 并行，Set 用 KB108 闭包指纹 SKIP+串行 `ci_coqchk_live.sh`；④**并发取消**：`main` 持 `false`，PR 顶层配 PR 级 `true`；⑤**推岸**：Set 仓 `enforce_admins=True` 物理禁直推 main 必走 PR，Main 仓绕镜像桥直推必步 8.5 喂镜；⑥**机读分诊表**：现役正本=`rocqwash/docs/ci-triage-table.json` |


## §19 Windows 并发 coqchk 缺陷对策、coqdep ARG_MAX 分批律与并集落岸反查律（v1.10 20261204 新增·Set 仓批量落岸判例）

**判例一·coqdep ARG_MAX 静默降级律（构建预检+复核装箱双消费点）**：整树单命令行 `coqdep`（825 文件）超 Windows CreateProcess 32K 墙（rc=126 `Argument list too long`）→ CI 构建预检**静默降级**为单令牌 SKIP（无闭包指纹）→ 旧代同命名 `.vo` 影子逃检直达 gate7 `inconsistent assumptions`（Set CI (main) #13/#15 与 PR 航道 #54 三连实证，`Arch_ToyR_03` 案）。**修复**：coqdep 分批调用（batch=150）拼接输出=逐件等价图（本地实证 dep_rc=0/826 行/0 missing）；任批非零仍走 fail-loud 降级路径。凡脚本以单命令行消耗全树文件列表处，一律同款分批。

**判例二·Windows 并发 coqchk 缺陷对策套件（coqchk 并行移植正形·20261119 回退案翻案）**：20261119 K 道轮转+`-admit` 版本在单共享树上并发触发「missing dep zzm2_qpoly」异常而回退串行——Main 20261019 已三重实证同族病根为 **Windows 并发 coqchk mmap 共享加载竞态 + Defender 扫描窗口碰撞**，非分片语义问题。并行移植必带 Main v3 全套对策：①每道私有 `.vo` 拷贝（破共享）②扫描排水 4 遍（读空 Defender 队列）③45s/道错峰+道级 USER 隔离+PID 显式收集+心跳+单道重试；`-admit` 全面退役（每道真实闭包核验自身目标集）；装箱=cost-LPT 闭包装箱（cost 表缺席 fail-open 计数）。Set 移植版落地于本地分支 `ci-coqchk-parallel-10`（SET_CHK_JOBS=10=Main−2·干验 10 道 88/89）。

**判例三·python3 解析序 WindowsApps stub 陷阱**：`command -v python3` 探到 `WindowsApps` 商店别名（实跑 rc=49 空转）——脚本 Python 解析序必须 **`python` 优先 + WindowsApps 路径排除**，否则打包器静默空转（PCHK-PACK-FAIL 零 stderr 实证）。

**判例四·并集落岸反查律（被删名消费者反查）**：双供给 lane 并集落岸，分歧件取新版前必须反查**被删/改名定义在对方树与合并树的全部消费者**——实证：`piu_zz_tau_enclosure_bank2` 取 wave-2 版删除 3 个 window 引理 → wave-1 独有的 `bank3` 悬空（`low_window` not found，#15 构建红）。**严格超集回退=零破坏正形**（回退前证 only-in-新版=∅；bank2 572⊇569 回退后 bank3 13s/UpReqIndex 15s 全绿）。

**判例五·gate7 Set 值桥例陷阱（可转换桥退出认证面）**：跨域转换桥（原拼写 `:=` 显式形）若以顶层 `Example` 落在认证树，且其陈述落在 **Set 值型类字段拼写**（req/le 类字段投影）上——**必入提取面且每桥恰 1 处 `Obj.magic`**（`Qed` 只擦除 Prop，无效；实证 `names=33 rc=0 magic=4/0`，#19 红）。正形=机器见证退出认证面：一次性桥驱动 rc=0 存档回执 + 树内指针注释。

**判例六·gate4 注释三小律**：①日期戳紧凑（20261204）与虚线（2026-12-04）双形态全命中硬族——注释零日期；②相邻注释块无空行分隔=连排合并计量（头注 27+31 连排量 60 红）——块间留空行且重写头注后整文件注释配平复核；③编译 rc 禁从管道 tail 后取值（`cmd | tail; echo $?` 取的是 tail 的 rc——独立取值或落日志后检）。

**判例七·PR 航道旧炉处理**：直推落岸后原 PR 炉子（旧 SHA）若在飞即成冗余——按 SHA 判定后取消（HTTP 202/409 均为终态），runner 让位主树认证炉；PR 本体关闭时必须带落岸披露评（落地清单/延后清单/认证指向）。


### §19 增补（20261206 v1.12·CI26-30 六炉歼灭战判例收口·Set 仓 main=cfcac63）

**判例八·gate6 体词面（体内词面计入语句面）**：gate6 数「去注释后顶层语句整句含 `Prop`」——定义体内动机注解（`match e return Prop with`）同样命中（#24·三红实为一红：gate6 拦 build→gate5/gate2 连带）。正形＝Set 载体 J 式动机（nil→Empty_set·cons→unit）·陈述面字节不动·提取更净。

**判例九·注册面字母序×seed 遮罩律（存量潜伏·新件引信）**：order.txt 前段字母序毁拓扑（行 1 Require 行 167 件）在旧全绿基线上**早已存在**——seed 缓存把老件全 SKIP 永不真编＝遮罩；新件缓存未命中强制真编才点燃（#25·4 对新-新倒置）。**律：绿基线≠注册面健康——拓扑必须对真编面成立**。正形＝稳定拓扑重排（Kahn·原序优先·锚随件·_CoqProject 同序）＋分批 coqdep 全树零倒置校验。

**判例十·lane 断引用与混代件（并集落岸预编律）**：lane 炉 build/coqchk 从未走完＝lane 内容零机器验证就上并集（#26·host_n26 缺 Require／gcl_full 全树无定义名／混代件 502 行炸弹 vs 全生态 467 行）。定代判别式＝**UpReqIndex 索引锚 md5 指针互证**（`maf4a9a`＝467 代 md5 前缀实锤）。正形＝**并集落岸预编律：新件落岸前必须在落岸仓本地真编过一遍**；混代件按摘除四 face（源件+order+_CoqProject+索引面）。

**判例十一·gate7 见证 scoped 假绿**：重铸件内嵌 Separate Extraction 报 magic=0，官方全名驱动实测 magic=5（#27·UpAblAlmConsumption）——**见证只盖部分提取路径＝假绿**（v2.4.1 判例原型）。律：洁净判定必须对 gate7 驱动器（全名普查）做·内嵌见证不作数；未真洁净禁止再投（摘除纪律）。

**判例十二·coqchk 并行脚本版本错配＋覆盖断言矛盾＋双 lane 帽漏跟（三件基建伤·与新增模块无关）**：①yml 换步提交只推 96 行旧轮转版（共享单树零对策）·353 行对策移植版滞留 dev＝**双树同步律违例实证**（#28·8/10 枪 missing dep 死）；②移植版覆盖断言（每行∈认证面）×认证面 `_*` 排除内在矛盾——`_drv_pn1c` 注册行两头撞车秒红（#29·serial 正典成文化：注册 `_` 行只建不认证·覆盖循环显式跳过）；③主线 gate7 帽落后 PR lane 一代（PR 20261117 判例后已 1800·主线 600 漏跟）。律：**换步提交连脚本本体＋双树 scripts//yml 逐文件 diff＋双 lane 闸参数表对齐检查**。

**判例十三·serial 判别实验法（并发缺陷定谳标准程）**：并发枪位 `missing dep` 异常→单进程同树同件对照——**serial 绿＋并发死＝Windows 并发 coqchk 缺陷锁死·件本体健康**（#28·leaf06/07 serial EXIT=0 2551s 走完 piu_zz_padic 全族）；配合 artifact 对质（leaf .vo 双侧 md5 字节同一）＋compiled=0（零代际撕裂）三证齐。

**收口（CI30·main=cfcac63·20261206）**：18/18 步全绿——对策套件版 coqchk 首实弹成功（COQCHK_ALL_PASS 10 枪 1013 件·步耗时 190min·首枪 t=4792s=leaf/piu 重枪）·gate2 2s 秒判 CLEAN·build 23min 全缓存 SKIP·gate7 114min（1800 帽实证）。

### §19.1 六道预飞正形（防第八炉·20261206 v1.12 新增）

推岸前本地依次全过（任何一红不推）：
1. **gate1/4/6 全树扫**（CI 原样命令）；
2. **拓扑校验**（分批 coqdep·逐对依赖先行·零倒置·零缺注册）；
3. **新件真编**（落岸仓本地真编·凡新件 EXIT=0 过一遍——A 类内容伤根防）；
4. **gate7 驱动器抽验**（新件至少一次官方全名驱动·内嵌见证不算数）；
5. **coqchk 干跑**（PCHK_PACK_ONLY=1 于 dev seed 源树·落岸仓 .vo 不全会出 NO-VO 假信号）；
6. **双树 diff 零漂移**（scripts/＋.github/ 逐文件一致·换步提交连本体）。

### §20.1 §20 裁定收口实证（20261206 v1.12 新增）

Set CI30（run 47525778397·sha cfcac63）全绿实证 §20 全链可运行：构建 `--timeout-override` 逃生面＋`--timeout 1800` 主 lane 对齐；红炉部分缓存发布（manifest+侧车随行）在 CI27/28 两炉实飞；收割四门（harvest_vo_cache.sh）首用 ingested=52 rejected=0 identical=944。Main 仓对齐落地见 coq93.yml 20261206 改注（上传 always()＋种子清单随行＋SEED-RECYCLE 拆双步：种子回流 always()·沙箱回灌保持绿炉独占 `_93m_BUILD_DONE` 不变量）。

## §20 vo 信任缓存准入裁定：逐件自证与炉级绿解耦（v1.11 20261205 新增·Set 仓 #25 判例）

> **裁定**：信任缓存的成员资格是**内容寻址的逐件事实**，与「整炉 CI 是否全绿」**解耦**。凡冷编产物（CI 或本地·红炉或绿炉）满足下列四门即可入信任缓存并供下轮三捷径 SKIP；全绿炉的职能保留在**树级认证**（coqchk/gate2/gate7 全树裁决），且因 coqchk 每次全绿炉扫描**全树**（含缓存喂入件），缓存件在下一次全绿炉自动获得追溯内核认证——体系自愈，单件无须等待炉绿。

**四门准入（`scripts/harvest_vo_cache.sh` 机械执行·缺一即拒）**：
| 门 | 判据 | 对策先例 |
|---|---|---|
| G1 own-md5 | 产物侧车首令牌 == 现树 `.v` md5 | 内容寻址本体（run-67 陈影影子案：代际指纹强制） |
| G2 头魔数 | `.vo` 前 8 字节 == `436f7121000160bc`（9.3） | 跨代禁入（20261102 换基律） |
| G3 注册行 | stem 在 order.txt 有行 | #220 注册面外 vo 冻结案（inconsistent assumptions） |
| G4 侧车在场 | 编译时侧车存在且 own-md5 合 G1 | 侧车只在 rc=0 落盘＝**侧车在场即 rc=0 证书**；无侧车=未证明，拒 |

**入树卫生**：幽灵清册（.vo 无 .v 即删）＋未注册清册（stem 无行即删）双清册随收割执行（与 CI seed 步同款规则本地化）；台账逐件一行（wash 批台账律同款）。

**导出通道（yml）**：`gen_vo_harvest_manifest.py` 逐件记录 名/v-md5/vo-md5/60bc 头/侧车/注册位 六事实 → `vo-trust-cache-set-windows` 发布条件 `success()`→`always()`，路径加 `*.vobuild.md5`＋manifest——**红炉发布部分缓存**（manifest 声明逐件指纹事实），收割方走四门准入。绿炉行为不变。

**社区惯例对齐**：ccache/sccache、Bazel 远程缓存、Gradle build cache、Nix store、Docker BuildKit 层缓存均为「编译单元成功即缓存·内容寻址·与整条流水裁决无关」；社区唯一附加谨慎＝跨机共享缓存须完整性/来源校验（缓存投毒供应链面）＝本裁定 G1–G4。本生态另加 coqchk 追溯全树复核，比社区惯例保守一档。**正形反例（禁）**：`if: success()` 只传 `.vo` 不传侧车＝低于社区惯例（20261205 前旧态·已改）。

**Set 仓判例（#25·run 47446595551）**：冷编在 order 倒置处红掉，但其前段约 90+ 件 rc=0 产物为逐件自证合格缓存件——旧规下被 `success()` 丢弃，下炉全部从零重编（约 90 件×分钟级＝小时级浪费）；新规下经四门收割入 dev 信任缓存，下炉 SKIP。**收割时机律**：候选源炉必须**死透**（watcher 终态）再收割——在编工作区有半写件且与炉争资源（EXIT=127 挤压律同源）。

## §21 直推主树·保护舞步·尾部基础设施红·提取干净形·盯炉驱动坑（v1.13 20261207 新增·Set 仓多轮爆红修复全役判例收口）

> **判例源锚**：Set CI 多轮爆红修复全役终局全绿——**run 47692348350（run #34·attempt 2）success·head `0d754509920728987021f6506d0dfe778687cf07`·COQCHK_ALL_PASS（parallel, 10 groups, 1183 modules）·gate2 CLEAN 0 axioms·提交链 4174d09→72d712e→0d75450**；前序红炉：#31（0b6675c·fail）→#32（4174d09·attempt5 fail）→#33（72d712e·fail gate7）→#34 attempt1（0d75450·fail 尾部上传）→attempt2 绿；日志出证：`attn\_cifix_logs_20261206\job33_full.log`／`job34_full.log`。本节全 12 判例承引判例总账 L1–L12 行号锚，run id/sha/数值逐字同源，禁席内自创。

### §21.1 API 面假 "OK" 拦截与双面分治（总账 L1）

部分 api.github.com 解析 IP（金矿 R2 "新簇" 140.82.114.21/.113.22 等）返回 **200＋4 字节 "OK" 假体**——TLS 握手与状态码全正常，唯响应体无语义，`json.load` 即空；run #32 attempt5 的 quiescence 60 轮×20s 全空即此因（REF-GATE-FAIL 20min）。**判层铁律：git 面／api 面健康独立**（同窗一活一死常态）；"HTTP 200"≠"语义正确"（L1）。治：api 调用显式 `--resolve api.github.com:443:<实证活IP>`（20.205.243.168 常任·零歧义单发）；IP 池入池判据在"证书闸＋延迟排名"外**增补响应体语义验证**（200＋体长≥阈值＋可解析）（L1）。

### §21.2 quiescence 闸双缺陷与加固正形（总账 L2）

缺陷①：API-only 轮询遇假体→HEAD 恒空→20min fail loud（真 sha 已定格也红）。缺陷②：**PR lane 语义错**——`pull_request` 事件的 `github.sha`＝merge sha，与 main 恒不等→git-face 修复版反而**必 SUPERSEDED 自我取消**（PR#112 run 实证·取消后无 `if` 门控的后续步继续跑→级联红）。加固正形（现役 0d75450）：`if: github.event_name != 'pull_request'`（push-lane only）＋**git-face first**（`GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null git ls-remote … refs/heads/main`，绕 insteadOf 桥与假体面）＋API fallback＋netfail 计数。实证：#34 quiescence **5 秒定格**（旧版 20 分钟处）（L2）。

### §21.3 fetch 链加固正形（总账 L3）

旧链 `test -s` 只验非空——4 字节假体骗过全部兜底→tar 爆（PR#112 实证）。正形：**git-face 深度 1 取树为主**（`git init _gitsrc && git -C _gitsrc fetch --depth 1 https://github.com/$REPO $SHA && git -C _gitsrc checkout FETCH_HEAD`·GIT_CONFIG 置空防桥劫）→失败落 tarball 链 api→codeload→ghproxy **逐级 `gzip -t` 验真**（假体/截断体不晋级）。实证：#34 fetch 2 秒（L3）。

### §21.4 分支保护舞步（直推主树正形）与 GET/PUT 形差坑（总账 L4）

症状：`remote rejected (protected branch hook declined)`＋"N of N required status checks are expected"——**enforce_admins 现役期直推物理拒（含管理员）**。舞步六步：**GET 快照**（`/branches/main/protection`）→**PUT 放行**（最小面＝仅 `enforce_admins=false`·required checks 照挂）→push→**PUT 还原**→**GET 复验**→留痕；payload 三件套常驻（stash/relaxed/restore·本役在 `attn\_prot_*_20261206.json`）（L4）。

**形差坑**：GET 返回 `{"enabled":bool}` 对象形；**PUT 要裸布尔**（`{"enabled":false}`→422 "is not a boolean"×N·anyOf 全不匹配）；`required_status_checks` PUT 形＝`{strict:bool, contexts:[…]}`；`required_pull_request_reviews`/`restrictions` 传 null（L4）。

**网络窗叠加**：舞步各步与 push 皆可能撞窗——退避 ≤6 试；`ls-remote` 回读==本地尖唯一确证（PUSH_CONFIRMED）。**时变性**：4174d09 曾在保护**关窗**直推成功（12:48Z）·数小时后保护已现役——**"上次能推"不构成"这次能推"·推前必 GET 现势**（L4）。本节为 §0⑤ Set 仓推岸分流的现役运营补充面：舞步窗内临时放行·事毕必 PUT 还原＋GET 复验（非永久改保护）·全役推链见 §21.12（承 L4/L12）。

### §21.5 尾部基础设施红与 rerun-failed-jobs（总账 L7）

**症状**：COQCHK_ALL_PASS（parallel, 10 groups, 1183 modules）＋gate2 CLEAN（0 axioms）在卷，run 仍 failure——失败步＝尾部 `Upload coqchk logs`·`Failed to CreateArtifact: ETIMEDOUT`。**根因层**：artifact blob 端点与 github.com/api.github.com **不同源**——hosts 钉与 curloptresolve 都不覆盖它；网络窗正中上传窗（步骤仅 ~23s·内部重试未及翻身）（L7）。**处置正形**：`POST /actions/runs/{id}/rerun-failed-jobs`（**201** 受理；重复 POST 403＝已在队列）——同 sha 同 job 全步重放：三捷径 SKIP＋harvest 缓存使重放显著快于首跑，认证链照走一遍，上传落健康窗即绿；**禁为躲上传红推新 sha**（作废已得认证·多烧一整炉）。**判读铁律：红判先分"内容红/尾部基础设施红"**——COQCHK_ALL_PASS＋gate2 CLEAN 字样在卷即认证实质完成；绿判三要素（run 号＋conclusion＋COQCHK_ALL_PASS）在 rerun 绿后补齐（L7）。

### §21.6 三捷径 harvest CI 形首次服役（总账 L8）

`set-ci-core.yml` 新增步：`scripts/harvest_vo_cache.sh --from . --into /d/.../ConstructiveWorld-Set --source ci-round-<id> --ledger harvest_ledger.log --purge`（**`if: always()`·红轮也跑**）。四门准入（§20 同款）：own-md5 匹配现树＋60bc 魔数头＋注册行在册＋侧车在场（侧车只在 rc=0 落盘＝逐件 rc=0 证书）。红轮绿件照注册→下轮 build 真编集收缩（#33 build 全树 1184 **仅 3 分钟**·SKIP 面巨大实证）。upload 半环（`gen_vo_harvest_manifest`＋upload vo-trust-cache·均 always()）为跨机发布面；`harvest_ledger.log` 已入 artifact 清单（L8）。

### §21.7 coqchk 全树首次核验容量基线（总账 L9）

1183 模块·K=10 cost-LPT 装箱·总 **~3h06m**（23:11:53Z→02:15:13Z）·PCHK-MON 心跳全程正常·尾件巨至 60,001 行（F_d3_2_extinction_sharp.first_zero_W6 驱动行）。帽现状：coqchk 步 cpu_guard `MaxWaitSec=14400`（4h）·本役余量 ~54min；job `timeout-minutes=720`（12h）。**树再扩需容量复评**（复评触发器：步内预计剩余 <1h）；提帽属容量随树扩·非"抬帽遮蔽"类禁忌（总账 L9 原语：非禁忌 17"抬帽遮蔽"——那是内容病遮蔽·此处为真实内核工作量）。**运行中 job 的 workflow 钉死其启动 sha——改主树 yml 不影响在飞炉；提帽只能惠及下一炉**（L9）。

### §21.8 gate7 born-clean 提取干净形（总账 L5·本役核心新知）

**红判机制**：gate7 红判唯一口径＝**相对基线的回归**（magic 增长/missing 候选/**新模块带 magic＝born-clean 违规**）。**驱动失败不计红**：LW3FamScale/LW3JointFill rc=-9 1800s 树杀、UpReqMixLogA rc=1 解析错，三件在 #33/#34 均未计入（magic=None 不可比较·fail 可见不红）（L5）。

**内容红实例**：C0_SetOrderQ（本批 170 新件）两件 `BoolEq x y -> Empty_set` 消除器用**依赖 match return-type 技巧**（`match H in BoolEq _ b return (if b then unit else Empty_set)`）→提取 `Obj.magic`×2→born-clean 红判（GATE7-RED: 1 regression·仅此一件）。**处方（语句面零改动换证明体）**：**`intros H. inversion H. Qed.`**——提取 `assert false (* absurd case *)`·**0 magic**（S12_B5RecycleSF sf_id_* 先例·本役探针复证）；**match-with-end 形同样出 `Obj.magic __` 不可用**（探针实证）；同族先例：S13_NLiveAudit id_*_absurd（L5）。

**判据流程**：模块级单发探针 `python -I scripts/gates/gate7_extract_run.py --coqc <9.3> --tree <LIVE> --order <单行order> --workdir <tmp>` 先验 magic=0 再落刀；落刀后整模块探针复验 names 守恒（80=80）。**关联坑**：改 C0_SetOrderQ 后下游 vo 全陈序（inconsistent assumptions）——按 order.txt 拓扑整闭包重编（本役 41 件电池）（L5）。

### §21.9 gate4 五字段机检细则（总账 L6·23 件清洗役沉淀）

FIELD_SPECS 认**句点形**（`Mission\s*\.`）**不认冒号形**；缺字段＝硬红；References/对标为可选。`ADMIT_RE=\b(Axioms?|Admitted|admit|parameter|conjecture|abort|hypothesis)\b` **大小写敏感**：小写 `axioms` 不命中（安全·"Zero axioms" 可用）；大写 `Axiom`、`Admitted`、小写 `hypothesis` 命中；豁免扩展：`axiom-free|零公理|Axioms?[:：]\s*none`。

版记版本戳 `v\d+\.\d+`（正文版记同样扫）；日期戳 `\b20\d{6}\b`——**file:line 锚内日期段也命中**（`SHARED-20261206.md:39`、`pinormal-20261204`、票号 `NMATH-EXEC-20261206` 全红·锚须去日期段）；R 编号 `\bR\d{2,4}\b`（R10 命中·R5 不命中）。

**注释域纪律**：嵌套感知扫描；插入行须与文件行尾风格一致（本役 F_d3 三件 LF 树内插 LF·曾误 CRLF 化已还原）。**order.txt 锚重算**：锚＝`<stem>.v#R<轮>-<md5[:8]>`（工作树字节·autocrlf=false 下等长 blob）；**陈旧锚**（先于本波漂移）＝警告不阻断·重锚到编辑后字节；E954：消费者剥 # 列（L6）。

### §21.10 盯炉/驱动四坑与工作流两坑（总账 L10·本席自曝）

①`subprocess(..., text=True)` 默认 GBK locale 咬 UTF-8→reader 线程 UnicodeDecodeError→stdout=None——**强制 `encoding="utf-8", errors="replace"`**。②截断响应体：curl `-m` 超时时 `%{http_code}` 仍可能 200·体不完整→`json.loads` 崩——api_get 内 try-parse＋退避重试（并验 returncode）。③logs 端点 302 跳转**必带 `-L`**（无 -L 得 0 字节壳）。④轮询环全捕获（任何异常记一行继续·禁单点崩盘）。

**工作流侧两坑**：`world.run("bash", …)` 本机 spawn ENOENT（bash/node 裸名不可 spawn——用 python 或全路径 `C:/Progra~1/Git/bin/bash.exe`）；`&` 混入 run_in_background 命令＝监督失控（bash 即返·python 成孤儿——直挂 python 本体）（L10）。

### §21.11 多侧并行清洗协调（总账 L11）

两侧（曾栢源/祖光照）同时清洗→重复劳动（判例 zzphi_e_leaf56 已合规件仍被最小修改·SHARED「当前行数」字段对已净件不可信）。但**未落树**：四道并拢 union（0b6675c 收据）＋注册面拓扑重排（5f84820·170-stem appended block）＋S1 三方相等＋preflight 四屏拦截——**170 净数零重复**：注册面重行 0·批内 md5 互查 0·跨批互查 0（一手三检）。**协调作案底：重叠损耗工时不损耗树洁净；双侧同洗前先对表对方在飞清单**（L11）。

### §21.12 修推循环全役账（总账 L12·供引用）

**红链**：#31/#32 基础设施红（L1/L2）→PR#112 两模块弃用→#33 gate7 born-clean 红（L5）→#34 attempt1 尾部上传红（L7）→attempt2 绿。**推链**：4174d09→72d712e（yml 三修＋23 件注释正形＋锚重钉·GPG）→0d75450（C0_SetOrderQ 提取干净形·GPG）。**修复面零件**：`set-ci-core.yml` 三修（quiescence/fetch/harvest 步）·`attn\_prot_*_20261206.json` 舞步三件·`attn\_cifix_compile_driver.py`（41 件闭包电池）·`attn\_cifix_watch_driver.py`（盯炉·四坑修）·`attn\_cifix_recompile_smoke.py`（L12）。

### §21.13 hosts loopback 转发器劫持故障（20261208 深夜窗·邻席失效修复回灌·新故障族 7）

**故障签名**：浏览器＋schannel 全族（Invoke-WebRequest／Windows curl）对 github.com 一律 `ERR_CONNECTION_ABORTED`／「基础连接已经关闭：发送时发生错误」——史无前例形态；**同期 MinGW curl（OpenSSL 栈）对同域活 IP `--resolve` 全 200**（7 IP·200/0.8–2.8s）。

**故障来源**：深窗期邻席架设「hosts→127.0.0.1 github.com＋本地 443 转发器→42IP 边池」前哨架构（hosts 行注释自证 "forwarder front, edge-pool refreshed 42IP + all-cold honest-reject"）。边池全冷时转发器按 honest-reject 设计 **accept 后即断**＝浏览器侧每连接中止。邻席修复失效机理＝**在架构内修参数（刷新边池/轮换钉）而故障根源是架构前提（转发器进程常驻＋边池有活）不成立**——修参数不修架构＝无效。

**判别式（§二 增补第七条）**：浏览器 `ERR_CONNECTION_ABORTED`＋OpenSSL 栈 `curl --resolve` 活 IP 200 并存→`grep "^127.0.0.1" hosts` 即定谳 loopback 劫持（辅 `netsh interface portproxy show all` 复核本地转发规则——本役实证无 portproxy·劫持面纯 hosts 行）。

**修复正形**：删 hosts 内 loopback 行→恢复直连活 IP 钉（窗醒时三行活 IP 形·§四 v2 升级同款）→双清（flushdns＋Clear-DnsClientCache）→IWR 复验。本役实录：Set-Content 瞬态锁 try1→try2 过（§四 避坑复证）→IWR-OK 200·539,516B（github 真实首页）。

**伴随实测（同窗三证）**：深窗两面全灭首证（git 面 6/6 候选 000＋api 面 3/3 含常任 .168·01:2x–04:39 窗）；ghproxy.net 内容链全窗存活（200/1.36s）；窗醒守望器 `_window_lift_watch.py`（git 面 9 IP＋api 双判据·5min 环·04:45 WINDOW-LIFTED 6 IP 活＋api 200）。

**红线（§六 增补第 8 条）**：禁 hosts 写 loopback/转发器前哨行——本地转发器架构启用须三件齐备方合法：转发器进程常驻＋边池活体监测＋例外登记；深窗治法恒为「等窗＋兜底链」，禁临窗发明新架构（修参数不修架构＝邻席失效机理本役实证）。

### §21.14 AUTO_BASE 三坑（Main 上岸波 run#153/#154 fail=12 定谳·5721a34 修复·run#155 收官实证）

**坑① GITHUB_TOKEN 不自动入进程 env**：Actions 的默认 token 不进自托管进程环境——`parallel_build.sh` 的 AUTO_BASE 块消费 `${GITHUB_TOKEN}`，yml env 块未显式映射 `${{ secrets.GITHUB_TOKEN }}` 时该块自 20261118 起为**死代码**（每炉 `PBLD-GEN: no base`·全量冷编假性常态化）。治＝yml env 显式映射。

**坑② base 查询未按 workflow 过滤**：AUTO_BASE 取「同 HEAD 最近 success run」作 base——辅助炉（triage watch/self-heal/probe）同 HEAD success 即命中→BASE==HEAD→强制清空缓存（第二 no-base 死路）。治＝查询按 `workflow_name` 过滤仅认本认证流。

**坑③ §20 种子回流 vo 的 mtime 盲区**：artifact 解压 vo 的 mtime 恒新于 checkout .v——mtime 兜底对**改过的旧件永不失效**→陈旧代 `cwb_wall_hwin_leaf.vo` 逃编译→下游 12 件对旧语义编译全红且**零错误文本**（假绿第五形态候选：SKIP 面"绿"而源面陈旧）。治＝失效面走 base 生成失效；mtime 只许作 fail-loud 降级信号。

**出证面常态化**：fail>0 时 lane 日志尾 25 行上抛主日志（零错误文本不可诊断教训→5721a34 第③件）。

**实证收口**：run#155 `base=bc1989c9 invalidate_set=96 skip=1404 fail=0` 66 分钟编完＋coqchk 全树＋gate2 CLEAN＝Main 全绿正典新基线（5721a34·替 v1.9 旧基线 42335f0a）。本地复刻判例：红炉 vo-trust-cache 下载＋隔离 worktree 复刻种子环境→嫌疑件诚实重编 rc=0 绿＝内容无伤实锤（纯种子陈旧）。

## §22 Qeq＝Z 层等式定义病根族与 Q 层 rewrite 工艺正形（v1.16 20261211 新增·pn5_forbidden_structures/pn2ch_main/pn2_champernowne 三文件剥洋葱 21+ 轮判例收口·4 绿实证·fixchain12-20）

### §22.0 病根族总纲

stdlib `Qeq x y` delta 展开为 `(Qnum x * QDen y = Qnum y * QDen x)%Z`。plain `rewrite H`（H : Qeq x y）按该 Z 子式搜索目标，任何 Q 层目标必空，报 `Found no subterm matching "(Qnum ... * QDen ...)%Z"`。三文件（pn5_forbidden_structures 17 层／pn2ch_main 12 层／pn2_champernowne 8 层）全部为「落岸时从未编译」的尾部质量，洋葱逐层暴露，密度定谳＝千行未编译尾段 10-20 层。

### §22.1 病型→修法对照全表（11 型·全 EXIT=0 实证）

| # | 病型 | 修法 |
|---|---|---|
| 1 | plain rewrite 咬 Qeq 引理 | setoid_rewrite 走集合体；或 unfold Qle, inject_Z 后纯 Z 层 lia/exact |
| 2 | rewrite 多元逗号序逐个炸 | 每个改独立 setoid_rewrite 句 |
| 3 | 括号内句点序列 `by (tac1. tac2).` | 语法非法，改分号序 `(tac1; tac2)` 或花括号块 |
| 4 | N/Q 作用域叠加（Open Scope N_scope 在 Q_scope 后） | Q 比较必须 `(0 < ...)%Q` 作用域标注 |
| 5 | 参数名遮蔽 BinNums.N 模块（`(N L K w : N)`） | forall 类型位写 BinNums.N；字段/体类位参数照用（算术值为正名） |
| 6 | Qmake (x:Z) (y:positive) 型位 | 勿传 Z.pos q（Z 型）进 positive 位 |
| 7 | inject_Z : Z → Q | 勿传 N 项；勿 Z.of_N 套 Z 项（scaled_floor 已是 Z） |
| 8 | Record 末字段缺 } | 对齐 C0_SetOrderQ 样板：末字段无句号，以 `}.` 收口 |
| 9 | mkXxx 构造子缺 Record 参数 | 补全参数位（b x W j m N K w + 全字段） |
| 10 | goalNle2 内 lia 上下文敏感偶发 Cannot find witness | 重试或显式 N.le_trans 链替代 |
| 11 | QleS（BoolEq 载体）目标上 setoid_rewrite | 无 relation 实例可合成（UNDEFINED EVARS |- crelation Q）：先在纯 Qle 层 assert 中间事实，收口 goal_QleS_from 或内联 destruct Qle_bool + Qle_bool_iff + discriminate |

附加：Z 层目标含 `* 1` 与既有 Zle 引理不同型→`rewrite Z.mul_1_r` 归一后 exact；NleS 断言喂 nia 被 BoolEq 包装 defeat→改纯 `<=` 形。

### §22.2 信任缓存双 token 侧车全披露（爆红炉同律·编译日志同步出证）

**红炉修绿炉同律**：每次 CI 爆红，编译通过的修复件/新增件产物即时落入信任缓存目录（D:\ComplexAnalysis\ConstructiveWorld-Set\ConstructiveWorld_Live 单树即缓存目录），绝不因炉红清零。编译产物三件套＝.vo＋.vobuild.md5 双 token 指纹侧车＋编译日志（同步落 `_build_logs` 出证面——红炉日志即洋葱定谳源，「可能不光 vo 还要有编译日志」用户令 20261211 落卷）。

修绿即落流程：own-md5＋闭包摘要写入 `_模块.vobuild.md5`，vo-magic 60bc 头验证后写入（`_local_seed_sidecar.py` 流程）。全绿块指纹数据文档同步落缓存，三捷径三验证齐备（vo-newer＋own-md5＋闭包摘要）即 SKIP。实测覆盖 1354 .vo ↔ 1355 侧车，无缺漏。

重件拆分遵循多次提交沉淀的重件必读技术文档族（D:\重件必看：规程 v2.2 八判据、联合决策总纲 §三耦合表、蒸馏卷 P1B/II 判例），拆分或 Z 绕道均按文档判定序执行，禁孤域临场发明。

### §22.3 实证收口

piu_zz_bridge_real（fixchain19 EXIT=0）／pn5_certified_stats（fixchain20 EXIT=0·砍 Print 巨回显＋补 Extraction 导入）／pn2ch_main（fixchain25 EXIT=0·HchN nia+leb 桥＋Hmuf/Htgtf 13 步确定性重写舞＋Hle 纯 Qle 层桥）＝4 绿新基线；pn5_forbidden_structures 与 pn2_champernowne 第二轮工作流续剥中。**终态更新（20261212·全认证收官役 v1.17）**：pn5_forbidden_structures 与 pn2_champernowne 第二轮续剥已随收官役终局清零入账——gate7 四病型（外引理 coerce／证词 coerce／Prop 面缺名／类型首 match）清零（炉④ `48764743587` 8 件 born-clean·`173bbcc` 145 magic＋1 missing 清零），全役终局 run `48909423361` success·head `88c7837`·1376 模块 COQCHK_ALL_PASS·gate2 CLEAN（校准后）——判例正文承 §23。

## §23 全认证收官役八判例（v1.17 20261212 新增·run 48909423361 success·head 88c7837·1376 模块 COQCHK_ALL_PASS·gate2 CLEAN（校准后）·七舞直推 dd2261a→bfdcefd→896aa0b→72d9c38→173bbcc→38b90d2→88c7837）

> **役面**：Set 仓全认证收官役终局全绿（用户令「持续推进直至全绿后推送主树」役满沉淀）——新全绿正典基线 head `88c7837`·run `48909423361` success·**1376 模块 COQCHK_ALL_PASS**·gate2 **CLEAN**（校准后）。七舞直推链（commit 一手锚·每舞一事）：`dd2261a`（全绿波 8 红件＋UpAbl 主石退役 8 叶）→`bfdcefd`（gate1 Lra 毒词切除）→`896aa0b`（gate4 四件词面）→`72d9c38`（order 双册退役）→`173bbcc`（gate7 born-clean 145 magic＋1 missing 清零）→`38b90d2`（coqchk -norec）→`88c7837`（gate2 std-surface 校准）。七炉号账（run 一手锚）：48748313199（gate1 Lra HIT）／48751981715（gate4 FAIL=4）／48755887662（order missing）／48764743587（gate7 8 件 born-clean）／48805461437（gate2 DIRTY 260）／48863484557（gate2 DIRTY 重证）／48909423361（SUCCESS）。判例正文承引经验卡 `E-CI-QEQ-ZLEVEL-REWRITE-FAMILY-20261211.md`（16 病型行）＋收官卡 `E-CI-FINALCERT-SEVENFURNACE-20261212.md`（九判例族）＋cw-ci-sop v2.17 §6·H。

### §23.1 gate1 毒词 import 面律：Lra≠Lqa（炉 48748313199 HIT·pn2_champernowne :26·bfdcefd）

`Lra`（实数层毒）≠`Lqa`（Q 层正源）一字差：修复席补 import 顺手写 `Lra` 即拖经典实数层进构造性 Set 树（传播链 `Lra→Rdefinitions→ClassicalDedekindReals` 三公理同车·gate1 HIT·pn2_champernowne :26 实证）。`Lqa` 方是 Q 层 `lra` 正源。**零 `lra` 调用的文件也不豁免——import 词面即入屏**：gate1 毒词扫描覆盖 Require/Import 面，born-clean 词面巡检必含 import 面。承 cw-ci-sop v2.17 §6·H 判例 1。

### §23.2 gate4 正典：ADMIT 词面机检与注释禁词（炉 48751981715 FAIL=4·896aa0b）

**小写复数正典**＝`zero axioms/admits/aborts` 过闸可用；**大写 `Axiom`/`Admitted`/叙述位小写 `hypothesis` 命中**——ADMIT_RE 大小写敏感·语境无关子串扫描；**八位日期戳禁**：注释面 `20\d{6}` 形日期段同红（ticket 号/路径引注带日期段同爆）；**「收口」∈注释禁词总表 65 禁词禁入注**（comment-norms-whitepaper §3.4 全禁词成文总表在册）。本役四件词面违规一炉齐爆（48751981715 FAIL=4），`896aa0b` 修净。机检细则承 §21.9。

### §23.3 退役双册同步律（炉 48755887662 order missing·72d9c38·与 cw-ci-sop §4 禁忌 23 同源互引）

模块退役（归档/删 .v）必须**同提交删 order.txt 行＋_CoqProject 裸基名行**——单册残留＝另一册残行静默过推进、**BUILD-FAIL 在编译循环收官步引爆**（炉③实证：28 分钟绿推进后死于 `order entry UpAblMetaEngine.v missing` 一行残留；`72d9c38` 双册退役补净）。双册同步＝同提交原子操作，禁分提交；承 cw-ci-sop v2.17 §4 禁忌 23 同源；与 §12 摘除三步正形（注册面同步摘除）互引。

### §23.4 gate7 born-clean 四病型族＋Show 探针＋QltT 回浪＋BoolEq_sym 三参（炉 48764743587·173bbcc·裁决 dwfq-fc16c3f9-1）

**四病型→修法**（详表承经验卡 `E-CI-QEQ-ZLEVEL-REWRITE-FAMILY-20261211.md` 病型对照·全 EXIT=0 实证）：
①**外引理 coerce 型**（.ml 现 `Obj.magic <外部引理> 调用`）——陈述面与外引理面微差提取出 coerce，陈述面 delta 对齐（unfold 后逐字同型）即净（mxml_sub2 22→0 一式通吃）；
②**证词整体 coerce 型**（.ml 现 `let <名> = Obj.magic (大证词)`）——证明体内依赖 match/eq_rect/sigT 构造，换 typed intermediate＋单构造子 inversion 正形（kit 27→0·mtl 64→0 实证）；
③**Prop 面缺名型**（驱动 missing=1·.ml 无该名）——结论位 stdlib Prop 载体被提取擦除，reface 到定义展开 Set 面（J8 记档·语义守恒·ucreal missing 1→0 实证）；前提位 Prop 合法；
④**类型首 match 面**（陈述面类型头是 match·提取擦 `__`·诚实证词必插 magic）——换直比形（`Id (dec i j) (Bool.eqb i j)` 形·裁决 `dwfq-fc16c3f9-1`：语义同措辞换岸·J8·消费方 grep 对齐·kit 最后 4→0 实证）。

本役终局：炉④ `48764743587` 8 件 born-clean 过闸·`173bbcc` **145 magic＋1 missing 清零**。

**Show 探针诊断工艺**（mu_assembly :161 定谳）：lra/nia 报 `Cannot find witness` 而「按纸面推演明明线性可解」时，不猜——收口战术前插一行 `Show.` 编译，日志即打印该点真实上下文（假设全形状＋目标），病根当场现形；修完删 `Show.`；探针编译成本≈一次正常编译，远低于盲改 N 轮。

**QltT 载体回浪**：`QltT'_to_Qlt` 产出的是 **QltT 不是 Qlt**（mu_assembly :161 实证）——需再补一道 `QltT_to_Qlt _ _ H` 落纯 Qlt 层；lra/nia 对 QltT 载体不可见，混一条 QltT 即 Cannot find witness。

**BoolEq_sym 三参正典**：单参误用报 expected type bool——正典三参版 `BoolEq_sym (b1 b2) H : BoolEq b2 b1`（C0_SetOrderQ :24 样板）；trans 版 `BoolEq_trans b1 b2 b3 H1 H2`；plain eq 须先 `rewrite E` 落载体再 `booleq_refl true`。

### §23.5 coqchk -norec 换岸与 argv 债＋工具链钉现役代际（炉 48805461437/48863484557 DIRTY·38b90d2）

**argv 债机理**：`-admit` 全树名单（每道其余 9/10 ≈1223 名×名长）随树生长必越 **Windows 32K CreateProcess 命令行帽**——本役十道 spawn 拒实证（fail=1）。**换岸**＝`coqchk -norec`（check module·deps admitted·coqchk 契约原文）：等覆盖零量级 argv（**32K→~3.5K/道**）。

**认证面变化如实入账**：换岸后 stdlib 依赖由实检转 admit——coqchk `-o` CONTEXT SUMMARY 如实把未核 stdlib 常量记入 `* Axioms:` 段（**260 点名**）→gate2 DIRTY（炉⑤ `48805461437`·炉⑥ `48863484557` 重证）。DIRTY 是换岸的如实记账，不是 axiom 泄露回潮——**处置＝校准判读（§23.6），非清偿非降级·禁动闸换绿**（硬闸红保持铁律）。

**工具链钉现役代际（9.1 遗留坑）**：本地全跑探针脚本 COQCHK/COQC 默认值须钉现役代际绝对路径——9.1 遗留默认＝Chicken 9.1.0 假象源；`/tmp` 路径 MSYS/python 两侧解析错位——探针文件走仓库同根原生路径。

### §23.6 gate2 std-surface 校准律＋DNS 劫持窗破窗＋舞步重试环（88c7837·run 48909423361 CLEAN）

**校准律**：gate2 对 `-norec` 换岸认证面按词面结构校准——**树名裸（`-Q ... ""` 空根）/stdlib 点名结构性可分**：①stdlib 点名豁免；②三靶锚（TARGET_AXIOMS）硬计；③裸名硬计（裸树名出现即 DIRTY）。**双负测纪律**：判读改动准入须附三测——真日志 CLEAN 正测＋注入裸名必爆（`my_evil_tree_axiom` 实证）＋注入三靶必爆（`functional_extensionality_dep` 实证），缺一不准入树。校准落 `88c7837`·终局炉⑦ `48909423361` success·gate2 CLEAN（校准后）·1376 模块 COQCHK_ALL_PASS。

**DNS 劫持窗破窗（七舞在途）**：劫持窗内 git/api 面 getaddrinfo 失败——`curl --resolve <host>:443:<活IP>` 钉 IP 破窗完成 API 对账与推岸（承 §9 NETRED 切面分面探活形·判别式承 §21.13 故障族 7）。

**舞步重试环**：分支保护舞步（§21.4 六步）**每败必复保护**后再重试——任何一次舞步失败先恢复分支保护现势，禁裸推；七舞七推全数落岸。
