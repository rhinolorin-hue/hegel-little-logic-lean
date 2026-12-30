# Replication guide · 复核说明

Run the commands from the root of a clean checkout. Tested with Python 3.12 on Linux x86-64 and Lean 3.42.1, commit 68455b087d87, using the Lean core library. No Mathlib, API key, hosted service or private source file is required for the formal checks.

## Inspect the encoded questions

```sh
python3 -B tools/check.py
python3 -B tools/flip.py
python3 -B tools/guide.py
python3 -B tools/validate.py
```

These commands use only the Python standard library. They compare the encoded questions with the saved answers and the declarations in the distributed sources. They do not invoke Lean.

* [sections.csv](data/sections.csv) has one row per numbered section. Status 成立 identifies support for the selected inference or construction, 反例 a counterexample and 待判 an open primary question. Status for a special model is an editorial interpretation of the theorem. Read the named statement to evaluate it.
* [logic.csv](data/logic.csv) combines 135 primary questions (S), 43 alternatives (A), 53 illustrative cases (E) and 90 auxiliary probes (M). The M probes are separate questions. They do not resolve the 90 open primary readings. Later models have names of the form LL3-Mnn.
* In `code`, commas separate premises, a colon separates the goal, and `! & | > =` denote negation, conjunction, disjunction, implication and equivalence in descending precedence. Operators associate to the right. All assignments use the listed variable order. Keep leading zeroes in bit strings when importing CSV data.
* The independent enumerator checks 321 truth tables and 2,304 assignments. It reconstructs the headers of 641 Grid and 348 Measure declarations from the formula encodings and observation choices. In Measure the observer is given the conjunction of the premises as an extra bit. This can affect recoverability.
* [sensitivity.csv](data/sensitivity.csv) records fresh atoms, the first pair matching on **all premise atoms** if one exists, and the indices of individually removable premises in valid primary tests. Pair order is true goal then false goal. [one-flip.csv](data/one-flip.csv) imposes the stronger restriction that the two assignments differ in exactly one fresh variable. Here pair order is the changed atom set to zero then one. The two files can choose different witnesses.
* Check [counts.json](evidence/counts.json) for the full alternative-reading transition table. A fixed target means identical goal code with the same atom definitions. No frequency is weighted by the length of a paragraph or the number of theorems.

## Run the proof checker and independent enumerations

Use the [official Lean 3 release](https://github.com/leanprover-community/lean/releases/tag/v3.42.1). The optional first line below downloads the Linux x86-64 archive over HTTPS, checks the pinned digest, and extracts it into `.cache`. It requires curl and tar. If you already have this version, skip that line and set L to the executable. The companion leanchecker must be in the same directory for the last replay.

```sh
python3 -B tools/resources.py --lean-linux-x64
L=.cache/lean-3.42.1-linux/bin/lean
python3 -B tools/proofs.py "$L" --jobs 2
python3 -B tools/check.py --lean "$L"
python3 -B tools/flip.py --lean "$L"
python3 -B tools/cases.py
python3 -B tools/usage.py "$L" --jobs 2
python3 -B tools/validate.py
```

The verification commands rewrite the corresponding evidence and proof-reference table. Use one job for less concurrency. Each Lean process runs with one worker. The export replay can take several minutes. To check the standalone files directly, pass each separately to Lean, for instance `"$L" -j1 OneFlip.lean`. Measure.lean is an extension of HegelCommunity.lean compiled by check.py.

| Evidence | Interpretation |
|---|---|
| [First](evidence/v2-theorems.csv) and [later](evidence/v3-theorems.csv) declarations | Lean line numbers and per-theorem axiom queries. Of 1,139 and 675 named declarations, 1,130 and 674 respectively report no axioms. Explicit hypotheses may still be substantial. |
| [Type check](evidence/type-check.json) | Lean accepts 989 reconstructed type assignments and four additional supporting lemmas on observation. |
| [Finite tests](evidence/finite-tests.json) | Independent finite implementations for 34 models. Their domains differ. Summing their case counts would have no clear interpretation. |
| [Proof paths](data/proof-usage.csv) and [replay](evidence/usage.json) | leanchecker replays both low-level exports. The larger replay counts include core declarations and generated items. The tool independently reconstructs axiom dependencies. A path establishes use, without establishing indispensability. |

## Passage and edition data

[Coverage](data/coverage.csv) uses stable LL-L numbers inherited from an electronic working text. They are identifiers, not printed line numbers. The guide supplies section, printed pages, reading and limitation. Compare `section` with `printed_section` for displaced notes. The underlying modern transcription, scans and multimedia are excluded from this public edition.

The original 281 gaps lacked both a primary test at the line and a proved example. D marks a local conditional analysis, B a boundary test only, N no new theorem. RD, RB and R0 distinguish the corresponding situations for 229 passages with prior references. A local analysis takes precedence when both roles occur. In [links.csv](data/links.csv), C is a comparison only, without theorem credit. See the bridge and limit columns before assigning philosophical significance.

[Edition links](data/edition-links.csv) are original judgements on 44 passages in §§213–244. The linked primary sources and the [22 notes](docs/index.md) allow a reader to dispute a transcription, attribution or translation. The historical witness lists are bibliographic metadata with checksums. The optional download switches in tools/resources.py contact the named archives and are independent of all proof checks. Access and reuse conditions are set by the respective collections. The supplied digests record the files examined, not publisher signatures.

## 中文复核提示

先用第一组命令核查 244 项主判定、321 个二值测试、73 对单字母见证和导读链接。第二组用同版 Lean 实际编译、逐项查公理并回放导出。只想看一项时，可从导读点击定理名，再查同一行的解释边界。证明成立只回答指定的形式问题。历史版本、语义是否合适、原句由谁主张，仍需对读。
