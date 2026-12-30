# What should change after a counterexample?

[Overview](README.md) · [中文讨论](DISCUSSION.zh.md) · [Data](data/sections.csv) · [Replication](REPRODUCE.md)

## A rose, two conclusions, and the work done by negation

In [§173, printed pp. 172–173](https://www.e-rara.ch/download/pdf/26271603.pdf#page=147), Hegel moves between two closely related claims about a rose that is not red. It still has a colour. It has a different colour. A formal reconstruction reveals a difference between the two tasks.

Let **a** mean that the object is a rose, **b** that it is red and **c** that it has a colour. In [S173](guide/160-244.md#s173) the premises are a, ¬b and b → c. Both 100 and 101 satisfy them in the order abc. The first assignment tells us that the stipulated premises allow the conclusion to fail. Finding a colourless rose in a garden would require a quite different kind of evidence.

Suppose we restrict the domain by adding a → c, as in A173. We now derive c from a alone together with this restriction. We can delete ¬b. A successful proof has left the negation idle, just where the philosophical question concerns what survives negation.

Now require a colour *different from red*. Suppose every rose in the domain has at least one colour. Choose one that this rose has. If it were red, it would contradict the given negative judgement. Without that judgement, a rose whose sole colour is red supplies a countermodel. [Two adjacent Lean proofs](HegelCommunity.lean#L270-L276) establish the inference and exhibit the countermodel. They allow multiple colours and leave open which other colour the rose has.

The example suggests a test for proposed repairs. After adding a premise, try removing the expression that motivated the investigation. If the repaired proof still succeeds, check whether its target retained the distinction at issue. A further interpretive question remains. Is the restriction on colour supplied by background knowledge, or does the form of the judgement itself preserve this determination? Adding a premise models the first possibility.

## What a single change can reveal

Of the 135 primary propositional questions, 58 entail their targets. Each of the remaining 77 admits both a satisfying assignment with a true conclusion and one with a false conclusion. For **73 of these 77**, we can keep all but one truth value fixed. The flipped variable occurs in the conclusion and nowhere in the premises. See the [assignments](data/one-flip.csv) and [Lean checks](OneFlip.lean).

For any formula, agreement on its atoms guarantees agreement on its truth value, by induction on its construction. Thus the change preserves the premises. A separate check is needed to show that the conclusion actually changes. A fresh atom in a tautology such as b ∨ ¬b would have no effect. The witnesses establish both outcomes at each of the 73 selected encodings.

The interpretation of this result depends on the choice of atoms. In [§47](guide/019-083.md#s047), S047 separates being a subject of consciousness from being a substance. Treating these as independent variables leaves open exactly the connection a stronger interpretation would have to establish. Moreover, the passage reports a line of reasoning associated with earlier metaphysics. Fourteen of the 84 counterexamples in the first study concern reported arguments. Attribution must precede any assessment of Hegel's commitments.

Four Boolean counterexamples remain even though every atom in the conclusion occurs in the premises.

| Question | Missing inferential step |
|---|---|
| [§86](guide/084-111.md#s086) | A necessary condition for a beginning need not identify what the beginning is. |
| [§131](guide/112-159.md#s131) | What follows once reflection unfolds leaves open why it unfolds. |
| [§173](guide/160-244.md#s173) | The classification of red as a colour leaves the domain of roses unspecified. |
| [§222](guide/160-244.md#s222) | Overcoming the immediacy of this individual leaves a transition to the immediacy of individuals in general to be explained. |

The 135 questions use just 57 distinct formula strings. In 33 cases the form is simply a ⊨? b. The frequencies therefore reflect repeated modelling decisions. Treating the 73 witnesses as independent observations would overstate the evidence.

## Sensitivity to a change of reading

Five of the 43 alternative readings change the conclusion. [§70](guide/019-083.md#s070) illustrates the danger. Two implications in opposite directions entail a biconditional. The earlier target asked about reciprocal mediation. A successful proof of equivalence leaves that question open.

The other 38 pairs preserve both the target formula and the recorded meanings of its atoms. The [recomputed transition counts](evidence/counts.json) show that 29 outcomes change.

| Initial result | Alternative entails | Alternative admits counterexample |
|---|---:|---:|
| Entails | 1 | 13 |
| Admits counterexample | 16 | 8 |

These were deliberate changes, including both additions and deletions. They were selected to probe the effect of interpretation. They do not estimate the likelihood of success under a randomly chosen reading.

In the one case that succeeds twice, [§177](docs/T177.md), exhaustiveness guarantees that excluding a first species leaves membership in the remaining species. Disjointness is dispensable in that direction. In the converse direction, membership in the remaining species excludes the first only under a further restriction on overlap. The direction of inference determines what counts as redundant.

## Open questions and the limits of a proof

The 90 open primary questions concern definitions or classifications (42), semantics still to be developed (36), historical or empirical claims (8), and normative or editorial remarks (4). A later result on the same passage can coexist with an open primary question.

For instance, [§223](guide/160-244.md#s223) distinguishes identity in itself from identity explicitly posited. [The edition comparison](docs/T213.md) locates the additional sentence in the third edition. Model M72 examines when available evidence uniquely determines a matching. A theorem about matching would bear on the original target only with a defensible interpretation of positing as identification by an observer. The open status keeps that interpretive burden visible.

## A useful objection

Give the section, printed page and question ID. Specify a premise or conclusion that should change and the textual reason for changing it. A pair of cases on which the readings disagree can help locate the dispute in the textual evidence, semantics or formal inference.
