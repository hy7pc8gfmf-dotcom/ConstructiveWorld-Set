# 复杂度轴四文献 fetch 核验单（π-T3 · TB-π1）

> **卷宗定位**：issue #102（TB-π1）π-T3「复杂度轴四文献 fetch 核验单」执行件（PN1-D 席·2026-12-05）。
> **纪律锚**：诚实边界四条全卷适用；每个 ✓ 须有 fetch 证据行背书；未达全文层的字段表述为「据公开检索窗口所及」并登记 fetch 义务；search 级表述禁入正式文本（本卷唯一例外＝显式标注 search 级并附升格义务行）。
> **fetch 时刻基准**：UTC。取到层级分四级：全文（PDF/HTML 全文本）／摘要页（abs）／landing（出版方落地页）／仅索引（search 级）。
> **provenance 总注**：本卷定理号与引文一律取自 arXiv 版全文本（arXiv v3 2017-08-23〔条目 1〕等，各条目证据行内注明）；期刊版（若有）页码与定理号可能与 arXiv 版有出入，逐条目标注 provenance，未经期刊版 fetch 对表的字段不填期刊页码。

## 条目 1 · arXiv:1510.00279（Bugeaud–Kim·「A new complexity function, repetitions in Sturmian words, and irrationality exponents of Sturmian numbers」）

### 原锚串（逐字）

> `arXiv:1510.00279`（Bugeaud–Kim 2019, Trans. AMS）：①2.5099＝5/3＋4√10/15 的精确表达式与到达例连分式；②复杂度函数 r(n,x) 与 μ(ξ) 的普适不等式精确形（是否对任意无理数成立）；③Fibonacci 数的 μ 闭式（2+φ 还是 1+2φ）。

### fetch 证据表

| # | URL | UTC 时刻 | 取到层级 | 核验字段 |
|---|---|---|---|---|
| 1.1 | https://arxiv.org/abs/1510.00279 | 2026-12-04T16:39:00Z | 摘要页 | 标题逐字「A new complexity function, repetitions in Sturmian words, and irrationality exponents of Sturmian numbers」；作者串「Yann Bugeaud, Dong Han Kim」；comments「38 pages」；v1 2015-10-01／v2 2017-01-07／v3 2017-08-23；math.NT·MSC 68R15, 11A63, 11J82；**该页无 journal-ref 字段** |
| 1.2 | https://ar5iv.labs.arxiv.org/html/1510.00279 | 2026-12-04T16:41:10Z 起取，16:44Z 取齐 | 全文（HTML 全文本·786750 字节·本地 grep） | 全部定理号与引文（见下）·基准版＝arXiv v3 经 ar5iv 转写 |
| 1.3 | https://zbmath.org/?q=…（标题检索） | 2026-12-04T16:45:40Z | 失败（HTTP 403） | —— |
| 1.4 | WebSearch（期刊版卷期页） | 2026-12-04T16:45:20Z | 仅索引（search 级） | 「Trans. Amer. Math. Soc. 371 (2019), no. 5, 3281–3308」——**search 级·禁入正式文本·升格见 1.5** |
| 1.5 | https://api.crossref.org/works?query.bibliographic=…（AMS 托管元数据） | 2026-12-04T16:56:40Z | landing（出版方元数据 API） | 逐字字段：TITLE 与标题完全一致；AUTHORS「Bugeaud Yann／Kim Dong Han」；CONTAINER「Transactions of the American Mathematical Society」；VOLUME 371·ISSUE 5·PAGE 3281-3308；published date-parts [2018-12-03]（online）；DOI「10.1090/tran/7378」；publisher「American Mathematical Society (AMS)」；ISSN 0002-9947/1088-6850 |

### 子项① · 2.5099 精确表达式与到达例连分式

- ✓ **精确表达式逐字**（全文·定理 4.3）：
  `μ(∑_{j≥1} s_j/b^j) ≥ 5/3 + 4√10/15 = 2.5099…`，
  全句：「Let b ≥ 2 be an integer. Let s = s₁s₂… be a Sturmian or a quasi-Sturmian word over {0,1,…,b−1}. Then, μ(∑ s_j/b^j) ≥ 5/3 + 4√10/15 = 2.5099…, **with equality when s is the Sturmian word s′ defined in Theorem 3.4**.」（定理 4.3）
- ✓ **等号到达例**：定理 3.4 给上界 `rep(s) ≤ √10 − 3/2 = 1.6622776…`，且若 Sturmian 词 s′ 达等则其斜率连分式「eventually periodic and of the form `[0; a₁, a₂, …, a_K, \overline{2,1,1}]` for some integer K」（定理 3.4 第二句）。第 7 节显式例：「the Sturmian word s′ of slope `(√10−2)/3 = [0; \overline{2,1,1}]` and intercept `1/3`」满足条件（即**到达例连分式＝斜率 [0; 2,1,1 周期循环]**·截距 1/3）。
- ✓ **复杂度轴到达例**（定理 4.6 第二断言）：「Furthermore, for every integer b ≥ 2, there exists an irrational real number ξ_b with `μ(ξ_b) = 5/3 + (4/15)√10` and `p(n, ξ_b, b) = n + 1` for n ≥ 1.」——即 p(L)=L+1（Sturmian 复杂度）处 μ 的最小值恰为 2.5099…。
- 结论行：**子项① ✓**——2.5099＝5/3＋4√10/15 精确形（定理 4.3）、到达例斜率连分式 [0; \overline{2,1,1}]（定理 3.4＋第 7 节）、p(n)=n+1 处到达例 ξ_b（定理 4.6）均有全文级证据。

### 子项② · r(n,x) 定义与普适不等式精确形（是否对任意无理数成立）

- ✓ **r(n,x) 定义逐字**（Introduction 未编号显示式）：
  `r(n, x) = min{m ≥ 1 : x_i^{i+n−1} = x_{m−n+1}^{m} for some i with 1 ≤ i ≤ m−n}`；
  释义逐字：「r(n, x) denotes the length of the smallest prefix of x containing two (possibly overlapping) occurrences of some word of length n.」
- ✓ **rep 定义逐字**（Definition 3.2）：`rep(x) = liminf_{n→+∞} r(n, x)/n`。
- ✓ **普适不等式逐字**（定理 4.2）：「Let b ≥ 2 be an integer and x = x₁x₂… an infinite word over {0,1,…,b−1}, **which is not eventually periodic**. Then, the irrationality exponent of the irrational number ξ_{x,b} := ∑_{k≥1} x_k/b^k satisfies `μ(ξ_{x,b}) ≥ rep(x)/(rep(x) − 1)`, where the right hand side is infinite if rep(x) = 1.」
- ✓ **适用面判定**：前提加在**数字词**上（非最终周期），且该前提对**任一无理数的任一 b 进数字词自动成立**（无理数数字词永不最终周期）。故定理 4.2 的不等式**对任意无理数 ξ 与任意整数底 b ≥ 2 成立**（右端 rep 按 ξ 的数字词计）。另注：定理 4.5 对 Sturmian 词升格为等式 `μ = rep/(rep−1)`（逐字：「Let b ≥ 2 be an integer and x = x₁x₂… a Sturmian word. Then, … μ(∑ x_k/b^k) = rep(x)/(rep(x) − 1)」）。
- 结论行：**子项② ✓**——不等式精确形 `μ(ξ_{x,b}) ≥ rep(x)/(rep(x)−1)`（定理 4.2），对任意无理数成立（前提＝数字词非最终周期·无理数自动满足）；非 Sturmian 专属。

### 子项③ · Fibonacci 数的 μ 闭式（2+φ 还是 1+2φ——以原文定理号定谳）

- ✓ **原文实有句**（Section 2·逐字）：「The Fibonacci word is a Sturmian word and it satisfies `r(m, f) = F_n + m` for `F_n − 2 < m ≤ F_{n+1} − 2`, `n ≥ 3`.」（Fibonacci 词 f = 01001010…，F₀=0, F₁=1, F_{n+2}=F_{n+1}+F_n）
- ✓ **原文实有句**（Section 3·定理 3.4 后·逐字）：「(note that the Fibonacci word f satisfies `rep(f) = φ`)」其中 φ := (1+√5)/2。
- ✓ **全文grep定谳**：全文本（含全部 alttext 公式）中 `2+φ` 与 `1+2φ` 两形**均零出现**（本地全文检索「2+\varphi」「1+2\varphi」0 命中；「Fibonacci number」0 命中）——**原文未给 Fibonacci 数（Fibonacci 词驱动数）μ 的任何显式闭式句**。
- ✓ **由原文定理推得（推导标注·非原文引句）**：rep(f) = φ（原文）＋定理 4.5（Sturmian 词等式 μ = rep/(rep−1)·原文）⟹ μ(∑ f_k/b^k) = φ/(φ−1) = φ² = **φ+1 ≈ 2.618**。
- 勘误对照：内部侦察卷两候选形 **2+φ ≈ 3.618 与 1+2φ ≈ 4.236 均不成立**（本卷全文零出现）；由本卷定理机制唯一可导的闭式为 **φ+1 ≈ 2.618**（推导行如上）。
- 结论行：**子项③ ✓（定谳：两候选形皆误）**——原文无显式 Fibonacci 数 μ 闭式；原文实有＝r 公式＋rep(f)=φ＋定理 4.5 等式，导出 μ = φ+1 ≈ 2.618。

### 条目 1 结语

- 三子项全 ✓（全文级）。arXiv 版与期刊版差异 provenance：定理号/引文取 arXiv v3（2017-08-23）全文本；期刊版卷期页已升 landing 级（Trans. Amer. Math. Soc. 371 (2019), no. 5, 3281–3308·DOI 10.1090/tran/7378·AMS 托管元数据·证据行 1.5）；期刊版全文定理号对表仍未达（义务 F-1 余项）。

## 条目 2 · arXiv:2510.02059 与 arXiv:2510.17177

### 原锚串（逐字）

> `arXiv:2510.02059` 与 `arXiv:2510.17177`：①2.324 的精确代数表达式；②是否给出随 c 连续退化的 Θ(c) 函数；③Rauzy 图论证是否仅用有限组合分析（无子空间定理依赖——若然则天然适配构造性形式化）。

### fetch 证据表

| # | URL | UTC 时刻 | 取到层级 | 核验字段 |
|---|---|---|---|---|
| 2.1 | https://arxiv.org/abs/2510.02059 | 2026-12-04T16:48:47Z | 摘要页 | 标题「On the b-ary expansion of a real number whose irrationality exponent is close to 2」；作者「Yann Bugeaud, Dong Han Kim」；journal-ref 逐字「Math. Scand. 132 (2026) 319-333」；comments「14 pages」；v1 2025-10-02／v2 2026-04-20；摘要句「if the irrationality exponent of ξ is less than 2.324…, then the b-ary expansion of ξ cannot be 'too simple'」 |
| 2.2 | https://arxiv.org/html/2510.02059 | 2026-12-04T16:49:31Z | 全文（HTML·364505 字节·本地 grep） | 定理 1.2/1.3/1.4、μ₁/μ₂ 多项式、r/rep/Rep 定义 |
| 2.3 | https://arxiv.org/abs/2510.17177 | 2026-12-04T16:50:49Z | 摘要页 | 标题「On the irrationality exponent of real numbers with low complexity expansion」；作者「Yann Bugeaud, Hajime Kaneko, Dong Han Kim」；无 journal-ref；comments「23 pages, 2 figures」；v1 2025-10-20／v2 2025-11-20／v3 2026-03-20；摘要句「μ(ξ)=2 ⟹ limsup p(n,x)/n ≥ 4/3」「The proof is based on a careful study of the evolution of the Rauzy graphs」 |
| 2.4 | https://arxiv.org/html/2510.17177 | 2026-12-04T16:51:28Z | 全文（HTML·598388 字节·本地 grep） | 定理 1.1/1.2/1.3/1.4、Rauzy 图论证、参考文献 [4] Adamczewski 2010 |

### 子项① · 2.324 的精确代数表达式

- ✓ **2510.02059 定理 1.4 后释义逐字**：「Inequality (1.3) gives a non-trivial result … for `2 ≤ μ(ξ) < μ₁` where μ₁ is the root greater than 2 of the polynomial `X³−2X²−X+1`」；「Inequality (1.4) gives a non-trivial result … for `2 ≤ μ(ξ) < μ₂` where μ₂ is the root greater than 2 of the polynomial `X(X−1)(X−2)−1`」。
- ✓ **摘要句逐字**（证据行 2.1）：「if the irrationality exponent of ξ is less than `2.324…`」。
- ✓ **定谳（推导标注）**：2.324…＝**μ₂＝多项式 X³−3X²+2X−1（＝X(X−1)(X−2)−1）大于 2 的根**。推导：不等式 (1.4) 右端 `(μ+√(4(μ−1)³+μ²))/(2μ(μ−1)) > 1` ⟺ `(μ−1)(μ³−3μ²+2μ−1) < 0` ⟺ μ < μ₂（μ≥2 段）；摘要「μ < 2.324…⟹ 不太简单」恰为 (1.4) 非平凡域的十进制截断。
- ✓ **数字实测**：μ₂ = 2.3247179572447463（本地二分 200 轮）；μ₁ = 2.2469796037174667（同法）。文献只写「2.324…」（截断），全精度值系本席实测补充（标注）。
- 结论行：**子项① ✓**——2.324 精确代数表达式＝X³−3X²+2X−1 的大于 2 实根 μ₂（全文级证据＋代数推导＋数值实测）。

### 子项② · 是否给出随 c 连续退化的 Θ(c) 函数

- ✓ **2510.17177 定理 1.4（直向形·逐字）**：「Let x = x₁x₂… be an infinite word over {0,1,…,b−1} which is not ultimately periodic and satisfies `ρ = limsup_{n→+∞} p(n,x)/n` < 4/3. Then, we have `liminf r(n,x)/n ≤ 1 − (4−3ρ)/(2(1+2ρ)(2−ρ))` and (1.6) `μ(∑ x_j/b^j) ≥ 2 + (4−3ρ)/(ρ(9−4ρ))`.」——**这就是「p(L)≤cL ⟹ μ≥Θ(c)」的直向已发表形**：Θ(c) = 2 + (4−3c)/(c(9−4c))，c ∈ [1, 4/3)。
- ✓ **连续退化实测（推导标注）**：Θ(1) = 2+1/5 = 2.2（精确）；c→4/3⁻ 时 Θ→2（连续退化）；Θ 在 [1,4/3) 单调递减、取值 [2, 2.2]。**最大值 2.2 ＜ 7.1032**。
- ✓ **2510.17177 定理 1.3（μ 向形·逐字）**：「If μ=2, then (1.4) `limsup p(n,ξ,b)/n ≥ 4/3`. If μ>2, then (1.5) `limsup p(n,ξ,b)/n ≥ 1 + (μ+1−√(81(μ−2)²−10μ+29))/(8(μ−2))`.」＋「the right-hand side of (1.5) tends to 4/3 when μ tends to 2. Furthermore, it is greater than one … for `μ < 2.2`.」
- ✓ **2510.02059 定理 1.4（μ 向形·逐字）**：(1.3) `liminf p(n,ξ,b)/n ≥ 1 + (−μ³+2μ²+μ−1)/(μ⁴−2μ³+3μ²−3μ+1)`；(1.4) `limsup p(n,ξ,b)/n ≥ (μ+√(4(μ−1)³+μ²))/(2μ(μ−1))`；μ=2 处右端＝8/7 与 (1+√2)/2=1.207…（逐字）。反演后隐式给 Θ(c)（c ∈ (1, 1.2071]，Θ 最大＝μ₂≈2.3248 于 c=1）——该文未显式写 Θ(c)，仅 μ→复杂度方向显式。
- 结论行：**子项② ✓**——已发表直向 Θ(c)＝2+(4−3c)/(c(9−4c))（2510.17177 定理 1.4 不等式 (1.6)·c∈[1,4/3)·连续退化·峰值 2.2）；2510.02059 给 μ 向显式连续函数、Θ 需反演（隐式·峰值 μ₂≈2.3248）。

### 子项③ · Rauzy 图论证是否仅用有限组合分析（无子空间定理依赖）

- ✓ **2510.17177**：全文 grep『Rauzy』43 命中（定义节 2.1「Rauzy graph of ∞-shape」、证明主体「evolution of their Rauzy graphs」）；『Subspace/subspace』**0 命中**；『Schmidt』『Ridout』**0 命中**；『adic』2 命中皆属「contradiction」词内子串（非 p-adic）——**纯有限组合分析（Rauzy 图演化＋初等丢番图估计 (11)-型），无子空间定理依赖** ✓。
- ✓ **2510.02059**：全文 grep『Rauzy』『graph』『Subspace』『Schmidt』『Ridout』**全 0 命中**——该文连 Rauzy 图都不用（r/rep/Rep 函数＋辅助组合引理路线·Proposition 1.6 与定理 2.1），无子空间定理依赖 ✓。
- 结论行：**子项③ ✓**——两文均无子空间定理依赖（fetch 全文 grep 级证据）；2510.17177 走 Rauzy 图演化（纯有限组合）、2510.02059 走 r/rep/Rep 组合不等式（连 Rauzy 图都不用）。天然适配构造性形式化的判断成立。

### 条目 2 结语

- 三子项全 ✓（全文级）。provenance：2510.02059 已有期刊版（Math. Scand. 132 (2026) 319-333·abs 页 journal-ref 字段 fetch 级）；2510.17177 暂无 journal-ref（v3 2026-03-20）；定理号基准＝arXiv HTML 版。

## 条目 3 · Adamczewski《On the expansion of some exponential periods in an integer base》（Math. Annalen 346 (2010) 107–116 / arXiv:1205.0961）

### 原锚串（逐字）

> Adamczewski《On the expansion of some exponential periods in an integer base》（Math. Annalen 346 (2010) 107–116 / `arXiv:1205.0961` / 作者页 PDF）：①精确署名（单人/合著）；②主定理对 μ=2 与一般 μ<∞ 分别给出的显式复杂度函数；③stammering 引理剥离代数前提后是否对一般实数有效。

### fetch 证据表

| # | URL | UTC 时刻 | 取到层级 | 核验字段 |
|---|---|---|---|---|
| 3.1 | https://arxiv.org/abs/1205.0961 | 2026-12-04T16:52:49Z | 摘要页 | 标题逐字「On the expansion of some exponential periods in an integer base」；作者「Boris Adamczewski」；journal-ref 逐字「Math. Ann. 346 (2010), 107-116」；comments「11 pages」；仅 v1（2012-05-04·后置归档）；math.NT+math.CO |
| 3.2 | https://ar5iv.labs.arxiv.org/html/1205.0961 | 2026-12-04T16:53:14Z | 全文（HTML·164049 字节·本地 grep） | 定理 1、推论 2/3、命题 4、不等式 (11)、备注 5/7 |
| 3.3 | （2510.17177 全文参考文献 [4]·证据行 2.4 内） | 同 2.4 | 全文内引文串 | 逐字「B. Adamczewski (2010) On the expansion of some exponential periods in an integer base. Math. Ann. 346 (1), pp. 107–116」——独立第三方书目佐证 |

### 子项① · 精确署名（单人/合著）

- ✓ **单人**：abs 页作者字段唯一「Boris Adamczewski」（CNRS, Université de Lyon）；ar5iv 全文页头同；2510.17177 参考文献 [4] 串同（「B. Adamczewski (2010)」无合作者）。三源一致。
- 结论行：**子项① ✓**——单人署名 Boris Adamczewski。

### 子项② · 主定理对 μ=2 与一般 μ<∞ 分别给出的显式复杂度函数

- ✓ **主定理逐字（定理 1·仅 μ=2）**：「Let b ≥ 2 be an integer and ξ be an irrational real number such that `μ(ξ)=2`. Then, (2) `lim_{n→∞} p(ξ,b,n) − n = +∞`.」——μ=2 情形的显式复杂度函数＝**发散形 p(ξ,b,n)−n → +∞**（定性·无数值常数）。
- ✓ **一般 μ<∞ 情形：全文无相应定理**（fetch 确认：全文定理仅定理 1（μ=2）＋推论 2（e 的 μ=2）＋推论 3（有界部分商⟹μ=2）＋命题 4（词级）——**无任何 2<μ<∞ 的复杂度下界定理**；带数值常数的 μ 向函数系 2025 两文（2510.02059 定理 1.4／2510.17177 定理 1.3）后出）。
- 结论行：**子项② ✓（原锚两问定谳）**——μ=2：定理 1 给发散形 lim(p−n)=+∞（无数值常数）；一般 μ<∞：本文未涉及（0 定理）。

### 子项③ · stammering 引理剥离代数前提后是否对一般实数有效

- ✓ **术语勘误**：全文 grep『stamm』『Stamm』『stutt』**0 命中**——本文无「stammering」命名引理；对应组合核＝**命题 4**（逐字）：「Let a be an infinite word such that the difference `p(a,n) − n` is bounded. Then `dio(a) > 2`.」
- ✓ **前提剥离有效性**：命题 4 是**纯词级定理**（前提只加在无限词复杂度上·无任何代数性前提）；配合不等式 (11)（逐字）`dio(a) ≤ μ(ξ)`（初等推导·UV^w 前缀⟹有理逼近）得：任意实数（不问代数与否）只要 p−n 有界即 dio>2；定理 1 形态＝「μ(ξ)=2 ⟹ p−n→∞」前提只加在 μ 上——**推论 2（e）与推论 3（有界部分商数）即非代数应用例**，原文显式以超越数 e 为首例。故**剥离代数前提后对一般实数有效** ✓（原文本身就是无代数前提形态）。
- ✓ **旁证（备注 5 逐字）**：「the main ingredient in the proof of Theorem FM is a p-adic version of Roth's theorem due to Ridout. Incidentally, our proof of Theorem 1 provides a new proof of Theorem FM. In particular, this shows that it can be obtained with the use of Roth's theorem only.」——本文路线的代数性输入（Roth）仅在「由代数⟹μ=2」一步；命题 4／(11) 环节零代数前提。
- 结论行：**子项③ ✓（含勘误）**——原文无「stammering」字样；对应命题 4＋不等式 (11) 本就无代数前提、对一般实数有效（原文以 e 为非代数首例）。

### 条目 3 结语

- 三子项全 ✓（全文级；子项③含术语勘误一行）。provenance：定理号基准＝arXiv v1（2012-05-04 后置归档）经 ar5iv；期刊版 Math. Ann. 346 (2010) 107-116 卷期页经 abs 页 journal-ref 字段＋2510.17177 参考文献 [4] 双源 fetch 级一致（期刊版全文未取，页码级定理号对表未做——登记义务 F-3）。

## 条目 4 · 综合判定（只依据本卷已 fetch 条目）

### 原锚串（逐字）

> 综合判定：存在「p(L)≤c·L ⟹ μ≥Θ(c)」且在某 c 处 Θ(c)＞7.1032 的已发表组合吗？（内部现判定：无——因 2.5099 锁门；**请以 fetch 证据确认或推翻**——确认或推翻皆合法·推翻则响亮升格。）

### 判定行

**确认「无」——且升格：不止「无已发表组合」，凡此形（对一切实数普适）的真定理其 Θ(c) 在全 c≥1 域被结构性封顶 ≤ 2.5099＜7.1032。**

### 证据链（全 fetch 级·逐条给定理号）

1. **直向已发表形唯一实例**＝2510.17177 定理 1.4 不等式 (1.6)：`ρ<4/3 ⟹ μ ≥ 2+(4−3ρ)/(ρ(9−4ρ))`——Θ 峰值 2.2（ρ=1 处·精确值 2+1/5）。
2. **反演隐式 Θ**＝2510.02059 定理 1.4 不等式 (1.4)：`limsup p/n ≥ (μ+√(4(μ−1)³+μ²))/(2μ(μ−1))`——c=1 处隐式 Θ 峰值＝μ₂≈2.3248（非平凡域 2≤μ<μ₂·逐字）。
3. **p 轴已发表最强常数**＝2.5099（1510.00279 定理 4.3/4.6 第一断言：`μ(ξ)<2.5099 ⟹ lim(p(n,ξ,b)−n)=+∞`）。
4. **封顶论证（推导标注·仅由 fetch 定理合成）**：1510.00279 定理 4.6 第二断言（逐字）：「for every integer b ≥ 2, there exists an irrational real number ξ_b with `μ(ξ_b)=5/3+(4/15)√10` and `p(n,ξ_b,b)=n+1` for n ≥ 1」。对任何 c≥1 有 (n+1)/n→1≤c，故该 ξ_b 属于「p(L)≤c·L」类而 μ(ξ_b)=2.5099…——任何形如「p(L)≤c·L ⟹ μ≥Θ(c)」的普适真定理必满足 Θ(c)≤2.5099。**故 Θ(c)>7.1032 在此形内不可能为真（遑论已发表）**。
5. **大 c 处上界佐证**＝1205.0961 备注 7（逐字引值）：`ξ:=Σ_{n≥0} 2^{−2^n}` 有界部分商（[22]）而 `p(ξ,2,n)≤(2+ln 3)n+4`（[15] 引理 2.4 证明可推）——于 c≥2+ln3≈3.0986 处连 Θ(c)>2 都不可能（该例 μ=2·由推论 3 路线 μ=2）。
6. **μ=2 复杂度下界的演进链**（fetch 对表）：1205.0961 定理 1（μ=2⟹p−n→+∞·发散形）→ 2510.17177 定理 1.3（μ=2⟹limsup p/n≥4/3）→ 前者无常数、后者的 4/3 与 (1.6) 的 2.2 均远低于 7.1032。
7. **7.1032 门线的窗内 fetch 锚**（v1.1 补）＝2510.02059 正文逐字：「At present, the best known estimate for π is `μ(π) ≤ 7.10321`, established in [14]」＋文献 [14] 逐字：「D. Zeilberger and W. Zudilin, The irrationality measure of π is at most `7.103205334137…`, Mosc. J. Comb. Number Theory 9 (2020), 407–419」——本卷判定所用 7.1032 门线在四条目窗内即有 fetch 级出处（非仅任务书给定值；本席自有全文 grep 自证·零新增网络）。

### 判定结语

- 内部现判定「无——因 2.5099 锁门」：**确认**。升格点：2.5099 锁门不是「已发表常数之最大值」层面的记录性锁门，而是**结构性 sharp cap**（定理 4.6 第二断言的等号例 ξ_b 把一切此形定理的 Θ 封在 ≤2.5099）。「p(L)≤c·L 复杂度轴」对「μ>7.1032」方向全程锁死；dio(x) 轴与 recurrence 轴不受此门限制之判（π-T3 背景句）与本卷 fetch 证据无冲突——本卷四条目外不扩侦察，该两句仅为背景衔接。

## 勘误对照表（全卷汇总）

| # | 原锚／内部侦察表述 | fetch 定谳 | 证据行 |
|---|---|---|---|
| E-1 | Fibonacci 数 μ 闭式两候选形「2+φ」／「1+2φ」 | **两形皆误**：1510.00279 全文 0 命中两形（含公式 grep）；原文实有 r(m,f)=F_n+m（F_n−2<m≤F_{n+1}−2, n≥3）＋rep(f)=φ＋定理 4.5 等式 ⟹ 导出 μ=φ/(φ−1)=φ+1≈2.618（推导标注·原文无显式闭式句） | 1.2 |
| E-2 | 「stammering 引理」（条目 3③问句术语） | 1205.0961 全文『stamm/stutt』0 命中——无此命名；对应组合核＝命题 4（词级·无代数前提） | 3.2 |
| E-3 | 「Rauzy 图论证」（条目 2③问句对两文并述） | 仅 2510.17177 用 Rauzy 图（43 命中）；2510.02059 全文『Rauzy』『graph』0 命中——走 r/rep/Rep 组合路线（连 Rauzy 图都不用）；两文均无子空间定理依赖 | 2.2／2.4 |
| E-4 | 任务书条目 1 锚「Bugeaud–Kim 2019, Trans. AMS」 | 与 fetch 一致（2019 年·Trans. AMS·search 级卷期页 371(5) 3281–3308）；arXiv abs 页无 journal-ref 字段——非勘误·登记 provenance 与升格义务 F-1 | 1.1／1.4 |

## fetch 义务余量表（未达层的入口·逐条登记）

| # | 义务 | 现状 | 升格路径 |
|---|---|---|---|
| F-1 | 条目 1 期刊版定理号对表 | 卷期页已升 landing 级（Crossref AMS 元数据·证据行 1.5：371(5) 3281–3308·DOI 10.1090/tran/7378）；期刊版全文未取（ams.org 卷页 403×2·zbMATH 403×1） | 期刊 PDF/全文学对定理号（防 arXiv v3 与期刊版编号漂移） |
| F-2 | 2510.17177 期刊版 journal-ref | abs 页暂无（v3 2026-03-20 在飞） | 待刊后核 |
| F-3 | 1205.0961 期刊版（Math. Ann. 346 (2010) 107-116）全文页码级对表 | 卷期页已双源 fetch 级一致（abs 页 journal-ref＋2510.17177 文献 [4]）；期刊版全文未取 | Springer 渠道取全文后对表定理号/页码 |
| F-4 | 条目 3「作者页 PDF」入口 | 未启用（abs＋ar5iv＋第三方引文串已三源足证·义务以备选入口登记非缺证） | 如需另核可取作者页 PDF 复对 |
| F-5 | 2510.02059 出版版（Math. Scand. 132 (2026) 319–333·DOI 10.2140/mscand.2026.132.319）页面级原文未直 fetch | 本卷定理号基准＝arXiv v2 HTML 全文本；期刊 ref 字段已 abs 页 fetch 级（证据行 2.1） | 出版商渠道取出版版后对表页码/定理号 |

## 结论行总表（四条目·一行一条）

- 条目 1（1510.00279）：①✓ ②✓ ③✓（③定谳：两候选形皆误·导出 φ+1≈2.618）——全文级。
- 条目 2（2510.02059＋2510.17177）：①✓（2.324=X³−3X²+2X−1 之 >2 根 μ₂·实测 2.3247179572447463）②✓（直向 Θ(c)=2+(4−3c)/(c(9−4c))·峰值 2.2；μ 向连续函数于 2510.02059）③✓（两文皆无子空间定理依赖·17177 走 Rauzy 图·02059 连 Rauzy 都不用）——全文级。
- 条目 3（Adamczewski 2010）：①✓ 单人 Boris Adamczewski（三源一致）②✓（定理 1 仅 μ=2·发散形 p−n→+∞；一般 μ<∞ 无定理）③✓（无 stammering 字样·命题 4 词级一般有效·原文即无代数前提形态）——全文级。
- 条目 4（综合判定）：**确认「无」＋升格**——2.5099 为结构性 sharp cap（1510.00279 定理 4.6 第二断言等号例 ξ_b 封顶一切此形定理 Θ(c)≤2.5099·全 c≥1），7.1032 不可达；证据链全 fetch 级。

## 沿革

- v1.0（2026-12-05·PN1-D 席）首铸——四条目全 ✓／综合判定确认＋升格；fetch 义务余量 4 行（F-1～F-4）；勘误 4 行（E-1～E-4，其中 E-4 为 provenance 登记）。全卷 fetch 证据行 11 条（1.1–3.3＋1.5），UTC 时刻逐条登记。
- v1.1（2026-12-05·PN1-D 席）修订——冷读交叉校对（误派孪生席让位遗产·只读参考·未采用其文本）：四条目结论全项吻合零出入（Fibonacci 导出 φ²≈2.618／Adamczewski 仅 μ=2 定性发散／2510.02059 已接收 Math. Scand. 132 (2026) 319–333／综合判定确认「无」）；并入孪生席登记之出版版页面级 fetch 义务（新增 F-5）＋补 7.1032 门线的窗内 fetch 锚（2510.02059 正文＋[14] Zeilberger–Zudilin 2020·本席自有全文 grep 自证·证据链第 7 条）。


