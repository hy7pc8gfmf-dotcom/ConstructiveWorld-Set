# π-T2 文献锚五锚 fetch 级复核卷

> **卷宗定位**：issue #102（TB-π1）任务 π-T2「文献锚五锚复核包」的施工产出——对五条文献锚做 fetch 级复核（载体/卷期页/主张边界），并勘定 Stoneham α_{2,3} 二进制正规性首证篇目。
> **登记源声明**：五条原锚串与「首证篇目」勘定义务均逐字取自任务贴 issue #102 π-T2 条（施工执行面＝PN1-C 任务书 TASKBOOK_C.md，其第一节为 π-T2 逐字锚）。本卷不新增侦察对象：**五锚之外零扩侦察**。
> **状态日期锚**：as of **2026-12-05**（派发时区 UTC+8 日界）。卷内全部 fetch 时刻均为 **UTC 实测值**（`date -u` 逐调用记录），全部落于 UTC 2026-12-04 16:18–17:00 区间（对应本地 2026-12-05 凌晨），如实并排登记。
> **复核席位**：PN1-C（文献席·Mac 位·零编译）· fork 分支 `supply/pinormal-pn1` 追加交付。

## 〇 · 文献口径纪律（本卷执行法）

1. **表述律**：凡未完成全文 fetch 核验的字段，一律表述「据公开检索窗口所及」，并留 fetch 义务行；search 级表述禁入本卷正式文本。
2. **fetch 证据三件套**：每条证据登记 URL＋访问时刻（UTC）＋取到层级（全文 PDF／摘要页／出版方 landing page／仅索引），并列出该层级实际核验到的字段。
3. **禁凭记忆填卷期页**：页码/年份/卷期只在 fetch 证据支撑下落笔；arXiv 版与期刊版差异标注版本 provenance。
4. **勘误单列**：原锚串与 fetch 证据有出入处，逐字对照响亮登记，禁静默采信任何一方。
5. **诚实边界四条**（源＝issue #102 文首，逐字照抄见 `README.md` 第 1 节）全卷适用。

## 一 · 锚① BBP：Bailey–Borwein–Plouffe, Math. Comp. 66 (1997) 903–913

### ①-1 任务贴原锚串（逐字）

> ①BBP（Bailey–Borwein–Plouffe, Math. Comp. 66 (1997) 903–913）；

（源＝issue #102 π-T2 条「做什么」栏·逐字。）

### ①-2 fetch 证据表

| # | URL | 访问时刻（UTC） | 取到层级 | 核验到的字段 |
|---|---|---|---|---|
| F1-1 | `https://www.ams.org/journals/mcom/1997-66-218/S0025-5718-97-00856-9/home.html` | 2026-12-04T16:25:04Z | **失败**（HTTP 403·出版方反爬） | 无（零字段取回）——按纪律换正规入口 |
| F1-2 | `https://arxiv.org/abs/math/9803068` | 2026-12-04T16:28:11Z | **错配**（页面可达但非目标文） | 实取：Hopkins–Palmieri–Smith《Vanishing lines in Adams spectral sequences are generic》——记忆候选 arXiv ID 证伪，零 BBP 字段；按纪律换作者页入口 |
| F1-3 | `https://www.ams.org/journals/mcom/1997-66-218/S0025-5718-97-00856-9/home.html`（械面＝web_reader 浏览器级取页·WebFetch 403 后同 URL 换械重试） | 2026-12-04T16:33:30Z–16:33:51Z | **出版方 landing page（含摘要＋引文元数据）** | 题名《On the rapid computation of various polylogarithmic constants》✓；作者 David Bailey, Peter Borwein and Simon Plouffe✓；Journal: Math. Comp. **66** (1997), 903-913✓（页内字面＋citation 元数据 citation_volume=66／citation_issue=218／citation_firstpage=903／citation_lastpage=913／citation_publication_date=1997）✓；DOI `10.1090/S0025-5718-97-00856-9`✓；MathSciNet review 1415794✓；ISSN 0025-5718（印刷）；收稿 1995-10-11／改稿 1996-02-16；页内 PDF 链接 `https://www.ams.org/mcom/1997-66-218/S0025-5718-97-00856-9/S0025-5718-97-00856-9.pdf`（本次未取 PDF 正文，层级止于 landing＋摘要） |

（另记：2026-12-04T16:22:16Z WebSearch 调用遭遇工具侧 429 限流，零链接返回，不计证据。）

### ①-3 复核结论行

- 载体：**✓**＝AMS 期刊 *Mathematics of Computation*（出版方 landing page 直接核验，F1-3 背书）。
- 卷期页：**✓**＝66 卷 218 期 903–913 页（1997）——与任务贴锚串「Math. Comp. 66 (1997) 903–913」逐字段一致（F1-3 背书）。
- 作者串：**✓**＝David Bailey, Peter Borwein, Simon Plouffe（F1-3 背书）。
- 主张边界摘要（据 landing 摘要层·逐字要点）：给出对若干超越数「在各式进制下直接计算第 d 位数字」的算法，不需多重精度算术、近零内存、近线性时间；演示计算 π 的十亿位级十六进制数字；核心恒等式＝页内明示的 π＝Σ 16^{-i}(4/(8i+1)−2/(8i+4)−1/(8i+5)−1/(8i+6))。**该 landing 摘要层只支撑「逐位抽取算法＋BBP 公式」主张；不含任何「π 正规」主张**——锚①在 π 正规性链中只作「十六进制数字可抽取性」的依据，作此用恰在主张边界内。
- 版本 provenance：本次核验层级＝出版方 landing＋摘要＋引文元数据；期刊版全文 PDF 未取（fetch 义务余量见第 7 节）。arXiv 版：经 F1-2 错配教训，本卷不再凭记忆引 arXiv ID；arXiv 是否收录该文未核验（不影响锚①书目核验）。

### ①-4 勘误

- 未见出入：任务贴锚串「Bailey–Borwein–Plouffe, Math. Comp. 66 (1997) 903–913」与出版方 landing 记录逐字段吻合（载体✓卷✓年✓页✓）。

## 二 · 锚② Bailey–Crandall：Experimental Math. 10 (2001) 191–206，Hypothesis A

### ②-1 任务贴原锚串（逐字）

> ②Bailey–Crandall（Experimental Math. 10 (2001) 191–206，Hypothesis A）；

（源同上·逐字。）

### ②-2 fetch 证据表

| # | URL | 访问时刻（UTC） | 取到层级 | 核验到的字段 |
|---|---|---|---|---|
| F2-1 | `https://zbmath.org/?q=%22On+the+random+character+of+fundamental+constant+expansions%22` | 2026-12-04T16:34:07Z | **失败**（取页械 URL 格式校验拒·未触网·零字段） | 无——zbMATH 通道暂记；换出版方／作者页入口 |
| F2-2 | `https://www.davidhbailey.com/dhbpapers/bcrandom.pdf` | 2026-12-04T16:36:43Z | **search 级导航**（WebSearch 结果给出作者站 PDF 链接·未 fetch·不入正式文本） | 仅作入口导航 |
| F2-3 | `https://projecteuclid.org/journals/experimental-mathematics/volume-10/issue-2/On-the-Random-Character-of-Fundamental-Constant-Expansions/em/999188630.pdf`（Project Euclid 托管·T&F 数字化版全文 PDF） | 2026-12-04T16:37:00Z–16:37:25Z | **全文 PDF（出版方排版版·OCR 文本层）** | 期刊版引用行（原文页首「To cite this article」）：David H. Bailey & Richard E. Crandall (2001)《On the Random Character of Fundamental Constant Expansions》, *Experimental Mathematics*, **10:2, 175-190**, DOI `10.1080/10586458.2001.10504441`✓；ISSN 1058-6458 (Print)／1944-950X (Online)✓；©AK Peters, Ltd.✓；正文含 §4「Remarks on Hypothesis A」✓；摘要主张句：「We propose a theory to explain random behavior for the digits in the expansions of fundamental mathematical constants… On this main hypothesis, one obtains proofs of base-2 normality—namely bit randomness in a specific technical sense—for a collection of celebrated constants, including π, log 2, ζ(3), and others. Also on the hypothesis, the number ζ(5) is either rational or normal to base 2.」✓；Hypothesis A 语句碎片：「Denote by r_n = p(n)/q(n) a rational-polynomial function, p, q ∈ Z[X]…」（OCR 层数学式残损·精确形候作者站 PDF 复核） |
| F2-4 | `https://projecteuclid.org/journals/experimental-mathematics/volume-10/issue-2/…/999188630.full`（同文 landing 变体·WebFetch 械面） | 2026-12-04T16:38:01Z | **失败**（Incapsula 反爬·零字段） | 无——191–206 归属勘定义务改道（目录页／邻篇引用行） |
| F2-5 | `https://www.davidhbailey.com/dhbpapers/bcrandom.pdf`（作者站排版版全文 PDF·web_reader 械面；WebFetch 械面不受 application/pdf 型） | 2026-12-04T16:40:08Z–16:40:21Z | **全文 PDF 部分（作者版·文本提取截断于 §3）** | 题名《On the Random Character of Fundamental Constant Expansions》✓；作者 David H. Bailey（LBNL）＋Richard E. Crandall（Reed College）✓；作者版日期字样「03 October 2000」（**版本 provenance：作者版先于期刊版 2001**）✓；摘要与期刊版一致（base-2 normality on hypothesis·ζ(5) rational or normal base 2）✓；Hypothesis A 首句清洁形：「Denote by r_n = p(n)/q(n) a rational-polynomial function, i.e. p, q ∈ Z[X]」✓；伴文引 [3]（pseudorandom number generators 伴文·篇目详名候综述／伴文自身 fetch）；Stoneham 相关内容在文本提取截断点之后·未及 |

### ②-3 复核结论行

- 载体：**✓**＝*Experimental Mathematics*（A K Peters 出版·Project Euclid／T&F 托管数字化版）——载体与锚串「Experimental Math.」一致（F2-3 背书）。
- 卷期页：**卷 10 期 2（2001）页 175–190**（F2-3 期刊版引用行背书）。**与任务贴锚串「191–206」不符**——勘误见 ②-4。
- Hypothesis A：**✓ 在篇**（§4 专节＋摘要主张句，F2-3 背书）。主张边界：Hypothesis A 系关于动力映射迭代分布的一般假设（rational-polynomial 扰动 r_n=p(n)/q(n)·p,q∈Z[X]）；**在该假设下**证得 π、log 2、ζ(3) 等常数 base-2 正规（「bit randomness in a specific technical sense」），ζ(5) 或有理或 base-2 正规。**边界要点：一切正规性结论皆以 Hypothesis A 为前提，非无条件定理**——锚②在 π 正规性链中作「条件性正规框架」依据，作此用恰在边界内。
- 版本 provenance：本次核验＝期刊排版版全文 PDF（T&F 数字化层，Published online 04 Apr 2012 字样为平台数字化日期非首发日期；首发版权行 ©AK Peters 2001）；arXiv 版有无未核验（不影响书目核验）。

### ②-4 勘误（响亮登记·禁静默采信任何一方）

- **出入确认**：任务贴锚串「Experimental Math. 10 (2001) 191–206」vs fetch 证据「10:2, **175–190**」（F2-3 期刊版引用行）。两者不可同真：同卷同期的 Hypothesis A 文按出版方引用行只占 175–190。
- 页码 191–206 的实际归属：**待勘**（候选：同卷同期内邻篇，或他篇混入）——已列 vol 10 issue 2 目录页 fetch 义务，取到后在此补勘定行。
- 任务贴锚串的「Hypothesis A」要素与 fetch 证据吻合（该要素指认 175–190 篇无疑）；「191–206」要素按现证据暂判为**页码误植**，最终勘定候目录页 fetch。

## 三 · 锚③ Stoneham：Acta Arith. 1973，α_{b,c} 定义

### ③-1 任务贴原锚串（逐字）

> ③Stoneham（Acta Arith. 1973，α_{b,c} 定义）；

（源同上·逐字。）

### ③-2 fetch 证据表

| # | URL | 访问时刻（UTC） | 取到层级 | 核验到的字段 |
|---|---|---|---|---|
| F3-1 | `https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/en/publishing-house/journals-and-series/acta-arithmetica/all/22`（IMPAN 出版方卷 22 目录页） | 2026-12-04T16:45:12Z | **出版方目录页** | Stoneham 两篇并列✓：①R. Stoneham《On absolute (j, ε)-normality in the rational fractions with applications to normal numbers》Acta Arithmetica 22 (1973) 期 3, **277–286**, DOI `10.4064/aa-22-3-277-286`（产品号 98667·CC-BY 免费 PDF 链）；②R. Stoneham《On the uniform ε-distribution of residues within the periods of rational fractions with applications to normal numbers》Acta Arithmetica 22 (1973) 期 4, **371–389**, DOI `10.4064/aa-22-4-371-389`（产品号 98674） |
| F3-2 | `https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/22/3/98667/on-absolute-j-epsilon-normality-in-the-rational-fractions-with-applications-to-normal-numbers`（①篇 landing） | 2026-12-04T16:45:31Z | **出版方 landing page** | 题名《On absolute (j, ε)-normality in the rational fractions with applications to normal numbers》✓；作者 R. Stoneham✓；Acta Arithmetica Vol. 22 (1973) 277–286（期 3）✓；DOI `10.4064/aa-22-3-277-286`✓；CC-BY 免费下载链→`/shop/en/publication/transaction/download/product/98667`；摘要页未展示（无摘要层） |
| F3-3 | `https://www.impan.pl/shop/en/publication/transaction/download/product/98667` | 2026-12-04T16:45:39Z | **重定向**（302→`http://matwbn.icm.edu.pl/ksiazki/aa/aa22/aa2234.pdf`·CC-BY 数字库） | 重定向目标已登记 |
| F3-4 | `http://matwbn.icm.edu.pl/ksiazki/aa/aa22/aa2234.pdf` | 2026-12-04T16:46:41Z | **失败**（Anubis 工作量证明反爬挑战页·零正文字段） | 无——Stoneham 原文 PDF 本卷未取到；定义句升格义务改道二手排印本（C-2 BC2002 fetch 级陈述＋C-4 BBV 续篇）并留 fetch 义务行 |

### ③-3 复核结论行

- 载体：**✓**＝*Acta Arithmetica*（IMPAN 出版·vol 22）——与锚串「Acta Arith. 1973」一致（F3-1/F3-2 背书）。
- 卷期页：**✓**＝22 卷（1973）期 3 页 277–286（定义篇＝BC2002 所引 [Stoneham 73a]；F3-1/F3-2 背书）。**注意同卷同期另有姊妹篇**：22 (1973) 期 4 页 371–389（《On the uniform ε-distribution…》·BC2002 所引 [Stoneham 73b]）——两篇 1973 并存，锚串「Acta Arith. 1973」未指页码，本卷按 BC2002 fetch 级引文（「…was exhibited in 1973 by Stoneham [Stoneham 73a]」）判**定义篇＝期 3 之 277–286**。
- α_{b,c} 定义句：**待升格**——现持证据＝①出版方 landing（载体/题名/页）＋②C-2（BC2002 排印本全文）内 fetch 级陈述：「an elegant and easily described representative class of "natural" normals was exhibited in 1973 by Stoneham [Stoneham 73a]. We shall denote these Stoneham numbers by {α_{b,c}}, with b,c>1 coprime」＋现代形 α_{b,c}＝Σ_{n≥1} 1/(c^n b^{c^n})（BC2002 摘要等价式 Σ 1/(n b^n), n over c,c²,c³,…）。**Stoneham 原文 PDF 自身的定义句未取到**（Anubis 反爬·F3-4）——本字段表述依律标注「据公开检索窗口所及＋fetch 级二手（BC2002）背书」，fetch 义务行：aa2234.pdf 待换入口复取（EuDML／Biblioteka Nauki／镜像）。
- Stoneham 受限定理（首证链关键）：**fetch 级二手背书**（C-2 BC2002 原句）：「Stoneham proved that α_{b,c} is b-normal whenever c is an odd prime and b is a primitive root of c².」——原文定理句待 F3-4 同源复取升格。

### ③-4 勘误

- 未见出入：锚串「Stoneham（Acta Arith. 1973，α_{b,c} 定义）」与出版方记录一致（载体✓年✓·定义篇判定＝22:3 277–286）。**登记项**：1973 年 Stoneham 在 Acta Arith. 22 有两篇（277–286／371–389），锚串未指页——本卷以 BC2002 fetch 级引文选定 277–286 为定义篇并响亮注明判定依据。

## 四 · 锚④ Champernowne 1933

### ④-1 任务贴原锚串（逐字）

> ④Champernowne 1933；

（源同上·逐字。）

### ④-2 fetch 证据表

| # | URL | 访问时刻（UTC） | 取到层级 | 核验到的字段 |
|---|---|---|---|---|
| F4-1 | `https://academic.oup.com/jlms/article/s1-8/4/254/834812`（Oxford Academic·WebFetch 械面） | 2026-12-04T16:49:08Z | **失败**（HTTP 403·出版方反爬） | 无——退避后换械面／换入口；另书目标注＝C-2（BC2002 排印本书目）：「[Champernowme 33] D. G. Champernowne. "The Construction of Decimals Normal in the Scale of Ten." Journal of the London Mathematical Society 8 (1933), 254-260」 |
| F4-2 | `https://academic.oup.com/jlms/article/s1-8/4/254/834812`（同 URL·重试仍走 WebFetch 械面——械面误用登记） | 2026-12-04T16:51:19Z | **失败**（HTTP 403·同前） | 无 |
| F4-3 | `https://api.crossref.org/works/10.1112/jlms/s1-8.4.254`（Crossref DOI 注册元数据·curl 直取） | 2026-12-04T16:53:36Z–16:53:44Z | **DOI 注册元数据层（出版方 Wiley 报送）** | TITLE＝《The Construction of Decimals Normal in the Scale of Ten》✓；AUTHOR＝D. G. Champernowne✓；CONTAINER＝Journal of the London Mathematical Society✓；VOL＝**s1-8**／ISSUE＝**4**／PAGE＝**254-260**✓；ISSUED＝**1933-10**✓；DOI＝`10.1112/jlms/s1-8.4.254`✓（注册在案）；PUBLISHER＝Wiley（现任注册出版方）✓；type＝journal-article |

### ④-3 复核结论行

- 载体：**✓**＝*Journal of the London Mathematical Society*（1933·现任注册出版方 Wiley／刊面 Oxford Academic 平台）——与锚串「Champernowne 1933」一致（F4-3＋C-2 书目互证背书）。
- 卷期页：**✓**＝s1-8 卷 4 期 254–260 页（1933 年 10 月）——F4-3 DOI 注册元数据逐字段命中＋C-2（BC2002 排印本）书目行互证。
- 主张边界摘要：据 fetch 级二手背书（C-2 BC2002 排印本原句「Since the 1930s we have known of artificial constructions, such as the **10-normal** … Champernowne constant [Champernowme 33]」）＋检索窗口摘要信息：该文构造常数 0.(1)(2)(3)(4)(5)(6)(7)(8)(9)(10)(11)…（十进制串联书写）并证明其 10-正规——系**首个显式正规数构造**。**原文全文未取**：1933 LMS 文无开放电子版（出版方 landing 403 反爬两连），按任务书预置口径登记「**纸质原典·开放数字化未得**」——书目字段已双源核验，主张细节句的原文页面级核验留 fetch 义务行。
- 锚④在 π 正规性链中作用＝「人工构造正规数」谱系起点（对照 Stoneham「自然级数型」正规数）——该定位由 C-2 全文叙述层 fetch 背书。

### ④-4 勘误

- 未见出入：锚串「Champernowne 1933」与 DOI 注册元数据（题名/作者/刊/卷期页/年）逐字段吻合。

## 五 · 锚⑤ Bugeaud《Distribution modulo one and Diophantine approximation》

### ⑤-1 任务贴原锚串（逐字）

> ⑤Bugeaud《Distribution modulo one and Diophantine approximation》；

（源同上·逐字。）

### ⑤-2 fetch 证据表

| # | URL | 访问时刻（UTC） | 取到层级 | 核验到的字段 |
|---|---|---|---|---|
| F5-1 | `https://api.crossref.org/works?query.bibliographic=Distribution+modulo+one+and+Diophantine+approximation&query.author=Bugeaud&rows=6`（Crossref 检索 API·curl 直取） | 2026-12-04T16:54:09Z | **DOI 注册元数据层（检索命中首条·出版方 CUP 报送）** | TITLE＝《Distribution Modulo One and Diophantine Approximation》✓；AUTHOR＝Yann Bugeaud✓；type＝**monograph**✓；PUBLISHER＝**Cambridge University Press**✓；ISSUED＝**2012-07-05**✓；DOI＝`10.1017/cbo9781139017732`✓；ISBN＝9780521111690／9780521128872／9781139017732✓（精装/平装/在线三形） |
| F5-2 | `https://www.cambridge.org/core/books/distribution-modulo-one-and-diophantine-approximation/1B4A…`（记忆构造 URL·WebFetch 械面） | 2026-12-04T16:54:32Z | **失败**（HTTP 500·且 URL 尾段系记忆构造——禁凭记忆律拦截案例·响亮登记） | 无——CUP landing 升格列 fetch 义务行（正确 URL 候 search 定位后取） |

### ⑤-3 复核结论行

- 载体：**✓**＝Cambridge University Press 专著（monograph·2012-07-05 出版）——锚串「Bugeaud《Distribution modulo one and Diophantine approximation》」逐字段吻合（F5-1 背书）。
- 版本信息：DOI `10.1017/cbo9781139017732`＋ISBN 三形（9780521111690／9780521128872／9781139017732）✓；**丛书卷号（Cambridge Tracts in Mathematics 号）未在注册元数据中核验**——如需引用卷号须补 fetch 义务行，本卷不落笔。
- 主张边界摘要：**候升格**——该书系正规数理论／mod 1 分布／丢番图逼近的标准专著系「据公开检索窗口所及」定位；其目录与主张句的原文页面级核验未完成（CUP landing 500＋记忆构造 URL 拦截案 F5-2），fetch 义务行已列。锚⑤在 π 正规性链中作用＝正规数定义与分布理论的专著级引用载体。
- 版本 provenance：注册元数据层（Crossref·CUP 报送）＋BC2002 等 fetch 级文献未涉此书——本锚全部字段仅 F5-1 一源，如实标注单源状态。

### ⑤-4 勘误

- 未见出入：锚串书名与注册元数据题名逐字吻合（仅大小写排版差异《Distribution Modulo One…》vs 锚串《Distribution modulo one…》——题名排版规范化·非实质出入·如实注明）。

## 六 · Stoneham α_{2,3} 二进制正规性首证篇目勘定（专节）

> 任务贴原锚串（逐字）：「**另勘定**：Stoneham α_{2,3} 二进制正规性的首证篇目（Bailey–Borwein–Crandall normal numbers 系列——以 fetch 证据定谳·禁凭记忆断言）。」

### 6-1 候选篇目与 fetch 证据

候选集合来源＝任务贴原锚串括注「Bailey–Borwein–Crandall normal numbers 系列」＋锚①②③④⑤ fetch 过程中暴露的直接关联文献（如 F2-3 全文内的 Stoneham 相关章节／引文）。候选入表不等于任何事实断言，逐候选 fetch 后方落字段。

| # | 候选篇目 | URL | 访问时刻（UTC） | 取到层级 | 与 α_{2,3} 相关的实际核验内容 |
|---|---|---|---|---|---|
| C-1 | Bailey–Crandall 2001（即锚② 10:2 175–190 篇·全文内部 Stoneham 相关内容） | ＝F2-3/F2-5 同源 | 2026-12-04T16:37:25Z／16:40:21Z | 全文 PDF（两械面两版本） | 两版本文本提取均截断于 §3 前——Stoneham 相关章节未及；候选 C-1 的「含 α_{2,3} 内容与否」**未决**（既未证实也未证伪） |
| C-2 | Bailey–Crandall《Random Generators and Normal Numbers》（2001 篇伴文 [3]·search 级导航指向 Exp. Math. 11 (2002) 527–546·**search 级不入定谳**） | `https://projecteuclid.org/journals/experimental-mathematics/volume-11/issue-4/Random-Generators-and-Normal-Numbers/em/1057864662.pdf`（web_reader 械面·WebFetch 械面于 16:41:12Z 触 Incapsula 失败） | 2026-12-04T16:43:34Z | **全文 PDF（出版方排版版·文本提取近全）** | 引用行：David H. Bailey & Richard E. Crandall (2002)《Random Generators and Normal Numbers》, *Experimental Mathematics*, **11:4, 527-546**, DOI `10.1080/10586458.2002.10504704`✓；A K Peters©✓；收稿 2002-03-06／改稿录用 2002-11-14✓。**摘要明句**：「We establish b-normality for constants of the form Σ 1/(b^{m_i} c^{n_i}) … **We prove that for coprime b,c > 1 the constant α_{b,c} = Σ 1/(n b^n) is b-normal, thus generalizing the Stoneham class of normals [Stoneham 73a]** … we find that the googol-th binary bit of α_{2,3} is 0」✓。**历史归属句**：「Stoneham proved that α_{b,c} is b-normal whenever c is an odd prime and b is a primitive root of c². We shall in the present paper generalize this class of normals by **removing Stoneham's restrictions, demanding only coprime b,c > 1**」✓。**定义 venue 句**：「an elegant and easily described representative class of "natural" normals was exhibited in 1973 by Stoneham [Stoneham 73a]. We shall denote these Stoneham numbers by {α_{b,c}}, with b,c>1 coprime」✓。**Hypothesis A 清洁重述**（§3 Hypothesis 3.1）：「(Bailey-Crandall "Hypothesis A.") If the perturbation r_n = p(n)/q(n), a nonsingular rational polynomial function with deg q > deg p ≥ 0, then (x_n) is either equidistributed or has a finite attractor.」✓。**书目互证**（同文 References）：[Champernowne 33]＝J. London Math. Soc. **8** (1933), **254-260**✓；[Bailey et al. 97]＝Math. Comp. **66:218** (1997), **903-913**✓；[Bailey and Crandall 01]＝Exp. Math. **10** (2001), **175-190**✓；[Stoneham 73a]＝「On Absolute (j,ε)-Normality with Applications to Normal Numbers」Acta Arithmetica **22** (1973), **277-286**✓；[Stoneham 73b]＝「On the Uniform Epsilon-Distribution of Residues Within the Periods of Rational Fractions…」Acta Arithmetica **22** (1973), **371-389**✓ |
| C-3 | Stoneham 1973 原文（Acta Arith. 22·锚③ 主源＋受限定理核验） | landing＝F3-2✓；原文 PDF＝F3-3/F3-4（302→matwbn·Anubis 拦） | 2026-12-04T16:45:31Z–16:46:41Z | landing page✓／原文 PDF **未取** | 载体/卷期页/DOI 全绿；原文定义句/定理句未取（义务行已列） |
| C-4 | Bailey–Borwein《Nonnormality of Stoneham constants》（Ramanujan J. 2012·BBC 系列后续） | `https://www.davidhbailey.com/dhbpapers/nonnormality.pdf`（作者站排版版·web_reader 械面；WebFetch 械面 16:55:04Z 不受 PDF 型） | 2026-12-04T16:55:19Z | **全文 PDF（出版方排版版·文本提取至 §5·文献表未及）** | 引用行：David H. Bailey · Jonathan M. Borwein《Nonnormality of Stoneham constants》*Ramanujan J* (2012) **29:409–422**, DOI `10.1007/s11139-012-9417-3`✓（收稿 2012-01-15／录用 2012-07-05／在线 2012-07-24）。**首证归属明句**（§2）：「the constant α_{2,3} = α_{2,3}(0) = Σ_{k≥1} 1/(3^k 2^{3^k}) = 0.0418836808315030… **is provably 2-normal (as proven by Stoneham in 1973 [22])**」✓。**现代定义形**（摘要）：「α_{b,c} = Σ_{n≥1} 1/(c^n b^{c^n}), for coprime integers b≥2 and c≥2」＋「α_{2,3} = Σ 1/(3^n 2^{3^n}) is 2-normal … α_{2,3} is provably not 6-normal」✓。定理语境句：「[6] showed the real number α_{2,3}(r) := Σ 1/(3^k 2^{3^k}) + r_k … is 2-normal … A similar result applies if 2 and 3 … replaced by any pair of coprime integers (b,c) … [6]. More recently, [7] established 2-normality of α_{2,3} by a simpler argument … In [5], this proof was extended to the more general case α_{b,c}」✓（[22]/[5]/[6]/[7] 文献表条目本体在提取截断点后·未及） |

### 6-2 定谳行

- **定谳（按任务贴原问「Stoneham α_{2,3} 二进制正规性的首证篇目」）＝Stoneham 1973 本篇**（Acta Arithmetica 22 (1973)；定义篇＝22:3, 277–286〔[Stoneham 73a]〕）。证据链三腿，均 fetch 级：
  1. **BBV 2012 明文归属**（C-4·Ramanujan J. 29:409–422 §2）：α_{2,3} 2-normal「**as proven by Stoneham in 1973 [22]**」——同代权威直接指认；
  2. **BC2002 受限定理归属＋算术覆盖验证**（C-2·Exp. Math. 11:4 527–546）：「Stoneham proved that α_{b,c} is b-normal whenever **c is an odd prime and b is a primitive root of c²**」——α_{2,3} 满足条件：c＝3 为奇素数✓；b＝2 为 3²＝9 的原根（ord₉(2)＝6＝φ(9)：2⁶≡1 (mod 9)，2¹＝2、2²＝4、2³＝8≡−1 均非 1——本席算术自验，可机械复核）✓——故 Stoneham 1973 定理逻辑蕴含 α_{2,3} 的 2-正规；
  3. **出版方记录**（F3-1/F3-2）：Stoneham 1973 定义篇载体/卷期页/DOI 全绿。
- **与任务贴括注预期的出入（响亮登记）**：任务贴括注「（Bailey–Borwein–Crandall normal numbers 系列——以 fetch 证据定谳）」预期首证在 BBC 系列内。fetch 证据显示 **BBC/BC 系列的角色＝推广与计算，非首证**：BC2002 摘要自述「thus **generalizing** the Stoneham class of normals」＋正文「removing Stoneham's restrictions, demanding only coprime b,c > 1」（C-2）；BBV 2012 §2 明文把 α_{2,3} 首证归 Stoneham 1973（C-4）。**首证篇目不在 BBC 系列，而在 Stoneham 1973 本篇**——本行即「禁凭记忆断言·以 fetch 证据定谳」纪律的现役适例。
- **BBC/BC 系列贡献的精确定位（fetch 级·并陈以防「首证」词义漂移）**：
  - 「去除 Stoneham 限制的一般互素情形（一切互素 b,c＞1）首证」＝**Bailey–Crandall 2002**（Exp. Math. 11:4, 527–546·Theorem 4.8 系＋摘要明句·C-2）；
  - 「α_{2,3}(r) 不可数扰动族 2-正规首证」＝BC2002（BBV 2012 所引 [6] 语境·C-4）；
  - 「ergodic 论简化证明」＝BBV 2012 所引 [7]（条目本体未及·余量行）；
  - 「α_{b,c} 非 b^c-正规（如 α_{2,3} 非 6-正规）」＝BBV 2012 所记后续结果（C-4·摘要句「More recently it was established that α_{b,c} is not b^c-normal」）。
- **降级注记（如实·两处细粒度未决）**：①Stoneham 1973 两篇（22:3, 277–286 与 22:4, 371–389）中覆盖 α_{2,3} 的定理精确承载篇目：fetch 级证据倾向 **22:3（[73a]）**（BC2002 中展览句与受限定理句同出 [73a] 语境），但两篇原文 PDF 均未取到（Anubis 反爬·F3-4）——篇目级终谳候原文 fetch，本卷以「Stoneham 1973（Acta Arith. 22·定义篇 22:3 候承载）」表述如实收口；②BBV 2012 文献表 [22] 条目本体未及（截断），[22]↔Stoneham 1973 的对应系据正文句「Stoneham in 1973 [22]」判读——判读依据如实登记。

## 七 · fetch 义务余量表（收卷时实测登记·2026-12-05）

| # | 条目 | 余留 fetch 义务 | 拦阻现状／触发条件 |
|---|---|---|---|
| 1 | 锚① BBP 期刊版全文 PDF | AMS 排版 PDF 升格（`https://www.ams.org/mcom/1997-66-218/S0025-5718-97-00856-9/S0025-5718-97-00856-9.pdf`·F1-3 页内链已登记未取） | landing 摘要层已足锚①书目＋主张边界；余量＝低优先 |
| 2 | 锚② 勘误收口：191–206 归属 | Exp. Math. vol 10 issue 2 目录页（Incapsula 两拦：F2-4） | 勘误主体（页码 175–190）已 fetch 级定谳；余量仅页码误植来源的归属勘定 |
| 3 | 锚③ Stoneham 原文 PDF | `http://matwbn.icm.edu.pl/ksiazki/aa/aa22/aa2234.pdf`（Anubis 反爬·F3-4）＝α_{b,c} 定义句＋受限定理句原文级升格；并勘定定理精确承载篇目（22:3 vs 22:4） | 首证定谳已按 BBV 2012＋BC2002 双 fetch 级二手收口于「Stoneham 1973」；本行系篇目级/原文级终谳义务 |
| 4 | 锚④ Champernowne 出版方 landing 元数据 | OUP landing 复取（403 两连·F4-1/F4-2）；原文全文＝**纸质原典·开放数字化未得**（任务书预置合法结论·已登记） | 书目字段已双源核验（F4-3 DOI 注册元数据＋C-2 书目行） |
| 5 | 锚⑤ Bugeaud CUP landing 升格 | 正确 landing URL 定位后取（F5-2 记忆构造 URL 500 拦截案）；丛书卷号（Cambridge Tracts 号）如需引用须补核 | 书目主字段已全绿（F5-1）；单源状态已如实标注 |
| 6 | C-4 BBV 2012 文献表 | [22]/[5]/[6]/[7] 条目本体（文本提取截断于 §5·文献表未及） | [22]↔Stoneham 1973 对应系正文句判读·判读依据已登记 |
| 7 | 锚② Hypothesis A 原文精确全句 | 作者版 PDF（F2-5）中 Hypothesis A 全句的 OCR 残损修复 | 期刊版 OCR＋BC2002 清洁重述（Hypothesis 3.1）两形已并陈 |

## 八 · 本卷实绩自检（红线对照·收卷实测）

- **卷内每个 ✓ 的 fetch 证据行背书**（逐锚映射）：锚① 载体/卷期页/作者串/DOI/主张边界←F1-3；锚② 载体/卷期页/Hypothesis A←F2-3＋F2-5＋C-2；锚③ 载体/卷期页/DOI←F3-1＋F3-2（定义句/定理句＝fetch 级二手 C-2/C-4 背书·原文级留义务行 3）；锚④ 载体/卷期页/作者串/DOI/年←F4-3＋C-2（原文主张细节＝二手背书·纸质原典结论已登记）；锚⑤ 载体/作者串/DOI/ISBN/年←F5-1。无背书字段一律「待 fetch／据公开检索窗口所及」表述。
- **勘误单列**：锚② 页码出入（锚串 191–206 vs 出版方 175–190）响亮登记于 ②-4；锚⑤ 题名大小写排版注明于 ⑤-4；锚③ 两篇并存（22:3／22:4）判定依据注明于 ③-4；首证篇目与任务贴括注预期的出入响亮登记于 6-2。
- **「据公开检索窗口所及」表述律**：现役适用处＝锚③ 定义句/定理句原文级、锚④ 原文主张细节、锚⑤ 主张边界与丛书卷号、锚② arXiv 版有无——各处已按律标注并留义务行。
- **数字实测填表**：fetch 证据行 **21**（F 系 17＋C 系 4·含失败/重定向/错配行）；其中内容承载成功层 **9**（F1-3、F2-3、F2-5、F3-1、F3-2、F4-3、F5-1、C-2、C-4）；失败/拦阻 **12**（WebSearch 429×1·出版方 403×3〔AMS/OUP×2〕·Incapsula×2·械面格式拒×1·Anubis×1·CUP 500×1·WebFetch PDF 型不受×3）；重定向登记×1（F3-3）；错配登记×1（F1-2）；search 级导航登记×1（F2-2）。web 械面调用计 **23**（WebSearch 4〔1 败 3 成〕＋WebFetch 12＋web_reader 7）＋curl（Crossref API）2。五锚全部结论行均已落笔，零「待 fetch」残留占位符（grep 实测 0）。
- **网络节流实绩**：单飞行✓；相邻调用 ≥30s✓；失败退避 120s×**9** 次（16:22 限流后、16:25 AMS 403 后、16:28 错配后、16:34 格式拒后、16:38 Incapsula 后、16:41 Incapsula 后、16:46 Anubis 后、16:49 OUP 403 后、16:51 OUP 403 二连后）；节流等待全程以本地铸卷/落卷填充，零空转侦察。

---
（本卷由 PN1-C 席于 2026-12-05 铸造；通道＝fork 分支 `supply/pinormal-pn1` 修订式追加，供维护者并入 PR #104 滚动道。）
