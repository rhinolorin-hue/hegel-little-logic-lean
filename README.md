# Hegel’s Little Logic · 黑格尔《小逻辑》

**What can a counterexample tell us about a philosophical argument?**

**一个反例究竟指出了原文的困难，还是解释者遗漏的条件？**

[English discussion](DISCUSSION.md) · [中文研究意义与讨论](DISCUSSION.zh.md) · [22 篇原典校读](docs/index.md) · [Reproduce the results](REPRODUCE.md)

This AI-assisted research project examines one selected question for each of the 244 numbered sections of Hegel’s *Encyclopaedia Logic* (1830). It publishes the proposed readings, their limitations, machine-checked proofs and counterexamples, and an explicit register of open questions. The overview and discussion are bilingual. The detailed notes and section guide are in Chinese.

## Results · 首轮主问题

| Method · 方法 | Supported or constructed · 成立或可构造 | Counterexample · 有反例 | Open · 待判 | Total |
|---|---:|---:|---:|---:|
| Propositional tests · 命题逻辑 | 58 | 77 | 0 | 135 |
| Special models · 专项模型 | 12 | 7 | 0 | 19 |
| No primary formal judgement · 暂未作主判定 | 0 | 0 | 90 | 90 |
| **Total · 合计** | **70** | **84** | **90** | **244** |

A counterexample certificate is itself a successful proof. It establishes that a proposed inference can fail under the stated assumptions. An open question has no primary verdict. These counts describe chosen readings. They cannot be interpreted as a score for Hegel.

**建议从 [§173 的玫瑰](guide/160-244.md#s173) 开始。** 已知它是玫瑰、它不红、凡红的都有颜色，能否推出它有颜色？补上“玫瑰都有颜色”之后，连“不红”也用不上了。要让否定真正参与推理，试把目标换成“至少有一种不同于红的颜色”。[查看相邻的两个证明](HegelCommunity.lean#L270-L276)。

## Read by section · 逐节导读

| Section guide | 成立 | 反例 | 待判 |
|---|---:|---:|---:|
| [§§1–18　导论 · Introduction](guide/001-018.md) | 6 | 7 | 5 |
| [§§19–83　预备概念 · Preliminary conception](guide/019-083.md) | 17 | 24 | 24 |
| [§§84–111　存在论 · Being](guide/084-111.md) | 9 | 10 | 9 |
| [§§112–159　本质论 · Essence](guide/112-159.md) | 13 | 20 | 15 |
| [§§160–244　概念论 · Concept](guide/160-244.md) | 25 | 23 | 37 |

The [section register](data/sections.csv) preserves the initial judgement alongside alternative readings. Each guide links the printed page and the corresponding Lean declaration when available. The three prefaces have separate passage records.

## Three findings · 三点发现

* **73 single-variable witnesses.** In 73 of 77 Boolean counterexamples, changing a single atom absent from the premises reverses the conclusion while preserving all premises. The other four occur in §§86, 131, 173 and 222. [Assignments](data/one-flip.csv) · [Lean examples](OneFlip.lean)
* **29 changes in 38 comparisons.** Of 43 deliberately selected alternatives, five change the target. Among the remaining 38, sixteen regain entailment, thirteen lose it and nine retain their initial result. See [§70](guide/019-083.md#s070) for why changing a target matters. [Recomputed counts](evidence/counts.json)
* **The status of the speaker matters.** Fourteen of the 84 counterexamples concern reported reasoning. At [§47](docs/T047.md), the distinction between reporting a metaphysical inference and endorsing it affects what a counterexample can establish. [The later identity model](LittleLogic3.lean#L9972) examines a separate question about memory and numerical identity.

73 组反例只需要改变一个前提中没有出现的字母。它们提醒我们检查概念是否被拆得过细。另有 38 组改读保持结论和字母解释，29 组因前提改变而改变判定。它们是有意选取的对照。84 个反例中有 14 个涉及转述，必须分清说话者。

90 个待判问题中，定义或分类占 42 项，语义待建模 36 项，历史或经验问题 8 项，规范或编写说明 4 项。文献证据和解释工作有时比再补一个形式证明更有用。

## Two further units of analysis · 另外两种计数

**Passages.** The [510-row guide](data/coverage.csv) includes the prefaces, printed locations and limits of interpretation. Of 281 passages lacking a direct first-round or proved-example pointer, 56 now have a local conditional analysis, 76 only a test of a stronger reading or a boundary case, and 149 retain an explicit open question. The [audited links](data/links.csv) distinguish these from context-only references.

**Theorems.** [First study](HegelCommunity.lean) · [103 later models](LittleLogic3.lean) · [Theorem index](data/claims.csv) · [Proof references](data/proof-usage.csv). Lean 3.42.1 checked 1,139 and 675 named theorems in the two main files. These counts include technical lemmas and proofs of counterexamples. Four auxiliary lemmas and 73 anonymous one-variable examples are counted separately.

旧缺口按行块统计，首轮判定按编号节统计，Lean 按定理统计。三者不能相加。一节可以同时有首轮反例和后续成立的局部定理，参见 [§76](docs/T076.md)。

## Sources and scope · 资料与范围

The principal witness is the [1830 third edition, ETH-Bibliothek Zürich, Rar 41679](https://doi.org/10.3931/e-rara-91779). A separate [comparison of 44 passages](data/edition-links.csv) traces the Idea across 1817, 1827 and 1830. The publisher’s contents list a concordance at p. 761 of [GW 13](https://doi.org/10.28937/978-3-7873-3393-6). No rows of that concordance were inspected or used. See [edition notes](docs/T213.md).

公开版保留论证、逐节表、页码、校读和复验程序。行号用于跨表定位，整部现代转录、书影文件和影音未收入本仓库。校读可沿原典链接复查。研究采用 AI 辅助整理和形式化，尚待独立学术复核。

**Discussion welcome.** To challenge a reading, open an issue with a section ID, page, alternative premise or goal, and a case that distinguishes the two interpretations. 欢迎按“节号、印页、建议改动、区别两种读法的例子”提出异议。

**哲学 · 数学 · 黑格尔 · 数理逻辑 · 数学哲学 · 形式验证 · 数字人文**

`philosophy` `mathematics` `hegel` `logic` `mathematical-logic` `philosophy-of-mathematics` `formal-verification` `lean` `lean3` `theorem-proving` `digital-humanities`
