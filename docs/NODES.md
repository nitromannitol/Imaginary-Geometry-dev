# The 367 nodes

This file belongs to the [README](../README.md).

The proofs follow a written proof of the three papers, divided into 367 statements, numbered like `71.1`: node 71.1 is
the declaration `IGBlueprint.n71_1`. **The nodes are not theorems of the papers.** Most of them are lemmas and
intermediate steps; one node can carry several printed theorems (71.1 is used for 1.13, 1.16, 1.19 and 4.12), and one
printed theorem can need several nodes. So "367 of 367" counts steps of this proof, and says nothing about how many
printed theorems are done; that is what the tables of the README are for. Several theorems of Part IV are stated as printed only
in the files `IGBlueprint/Lib/Printed*.lean`, which are joined from the nodes and are not counted in the 367.

A node is **proved strictly** when `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. An open
node has the body `by sorry`; there is none now.

<!-- counts:start -->
| State | Nodes |
|---|---|
| Proved, strictly | 367 |
| Proved modulo the named theorems | 0 |
| Without a proof | 0 |
| Total | 367 |
<!-- counts:end -->

The table counts the nodes of this library; the proofs of 76.2 to 76.5 use the files in `companion/`.

[`docs/nodes.tsv`](nodes.tsv) lists for every node its declaration, title, file and its state in this repository
(`strict` or `open`).
[`docs/WHO-DOES-WHAT.md`](WHO-DOES-WHAT.md) says which group works on what, and which statements were changed from
their first form and why.

## Nodes 76.2 to 76.5

The work is divided into 367 statements, called *nodes*. All have proofs. The
last four to be proved use the mating of trees:

| Node | Title | Where | State |
|---|---|---|---|
| 76.2 | Equal lengths at repeated visits | [`n76_2`](../IGBlueprint/S76QuantumWeld.lean) | proved, by the theorem in `companion/` |
| 76.3 | Cutting a thin cone | [`n76_3`](../IGBlueprint/S76Welding.lean) | proved, by the theorem in `companion/` |
| 76.4 | Welding a diagonal bridge | [`n76_4`](../IGBlueprint/S76WeldingRoot.lean) | proved, from 76.3 |
| 76.5 | Conditioning on a small bead | [`n76_5`](../IGBlueprint/S76LimitRoot.lean) | proved, from 76.3 and 76.4 |

The theorems behind 76.2 and 76.3 are those of the leobon12 group in [`companion/`](../companion/README.md), published here
with its permission. Node 76.5 belongs to a second proof of Theorem 1.20, and it is not a numbered theorem of the
papers. Its Lean statement has been corrected. The last correction: it asked for an analytic function with compact
support where a smooth one is meant ([`docs/WHO-DOES-WHAT.md`](WHO-DOES-WHAT.md)).

Of the nodes proved, 69.2, 69.3, 69.4 and 70.1 are statements on an event (`lowerFirstGenuine`). The event has positive probability for every
parameter, word and starting point which these nodes allow (`pos` in [`N69Pos`](../IGBlueprint/Lib/N69Pos.lean)), also
together with a regular landing in any given interval of the line (`pos_in`).

## Theorems of other authors

Five theorems of other authors were at first quoted without a proof. Four are proved here in the quoted form:

| Declaration | Source |
|---|---|
| `IGBlueprint.Lib.ExtYu.prop_2_1` | P. Yu, *Time-reversal of multiple-force-point chordal SLE_κ(ρ)*, arXiv 2211.04581v2, Proposition 2.1 |
| `IGBlueprint.Lib.ExtWangWuLevel.two_level_lines` | M. Wang and H. Wu, *Level lines of Gaussian free field I*, arXiv 1412.3839v3, Proposition 2.4.5 |
| `IGBlueprint.Lib.ExtWangWuLevel.level_line_reversal` | M. Wang and H. Wu, arXiv 1412.3839v3, Theorem 1.1.6 |
| `IGBlueprint.Lib.ExtZhan.reversal_one_force` | D. Zhan, *Reversibility of some chordal SLE(κ; ρ) traces*, arXiv 0807.3265v2, Theorem 1.1 |

The fifth (P. Yu, Theorem B, case κ ∈ (0, 4]) is not proved in general. Only node 6.5 used it, for words with one mark,
and that case is proved as `IGBlueprint.Lib.ExtYuOne.wY_rev_one`.
