# Imaginary Geometry II–IV in Lean 4

This is a formalization in Lean 4 of statements from Jason Miller and Scott Sheffield's papers
*Imaginary Geometry* II, III and IV. The work is divided into 367 statements, called nodes and
numbered like `71.1`. Node 71.1 is the declaration `IGBlueprint.n71_1`. The formalization is not
complete: the table below says what is proved.

## Where things are

- `IGBlueprint.lean` imports all 367 statements.
- The statements are in the files `IGBlueprint/SxxName.lean`.
- Definitions used by the statements are in `IGBlueprint/SxxNameData.lean` and in the other files
  directly under `IGBlueprint/`.
- Proofs are in `IGBlueprint/Lib/`.
- Theorems of other authors which the proofs use are proved here too, in the files `IGBlueprint/Lib/Ext*.lean`.
- [`docs/nodes.tsv`](docs/nodes.tsv) lists for every node its declaration, title, file and
  state.
  The states are `strict`, `written` and `open`; they are explained in the next section
  (`written`: the proof is there, but it uses nodes that are not yet proved).

A node without a proof has the body `by sorry`.

## Two groups work here

Before starting a node, read [`docs/WHO-DOES-WHAT.md`](docs/WHO-DOES-WHAT.md): it says which nodes are
taken, and which are proved elsewhere and are being transferred.

## What is proved

A node is **proved strictly** when `#print axioms` reports only `propext`, `Classical.choice` and
`Quot.sound`.
<!-- counts:start -->
| State | Nodes |
|---|---|
| Proved, strictly | 363 |
| Proved modulo the named theorems | 0 |
| Open | 4 |
| Total | 367 |

**Strict (363):** 1.1, 1.2, 1.3, 1.4, 2.1, 2.2, 2.3, 2.4, 2.5, 2.6, 2.7, 2.8, 2.9, 3.1, 3.2, 4.1, 4.2, 4.3, 4.4, 4.5, 4.6, 4.7, 5.1, 5.2, 5.3, 5.4, 6.1, 6.2, 6.3, 6.4, 6.5, 6.6, 7.1, 7.2, 7.3, 7.4, 8.1, 8.2, 8.3, 8.4, 9.1, 9.2, 9.3, 9.4, 9.5, 9.6, 9.7, 9.8, 10.1, 10.2, 10.3, 10.4, 10.5, 10.6, 10.7, 10.8, 10.9, 10.10, 11.1, 11.2, 11.3, 11.4, 12.1, 12.2, 13.1, 13.2, 13.3, 13.4, 13.5, 14.1, 14.2, 14.3, 14.4, 15.1, 15.2, 15.3, 15.4, 15.5, 15.6, 15.7, 15.8, 16.1, 16.2, 17.1, 17.2, 17.3, 18.1, 19.1, 19.2, 19.3, 19.4, 19.5, 20.0, 20.1, 20.2, 21.1, 21.2, 21.3, 22.1, 23.1, 24.1, 24.2, 24.3, 24.4, 24.5, 25.1, 25.2, 25.3, 25.4, 25.5, 25.6, 25.7, 26.1, 26.2, 26.3, 26.4, 26.5, 26.6, 27.1, 27.2, 27.3, 27.4, 27.5, 27.6, 28.1, 28.2, 28.3, 28.4, 29.1, 29.2, 29.3, 29.4, 29.5, 29.6, 29.7, 29.8, 29.9, 29.10, 29.11, 29.12, 29.13, 29.14, 29.15, 29.16, 30.1, 30.2, 30.3, 30.4, 30.5, 31.1, 31.2, 31.3, 31.4, 31.5, 31.6, 31.7, 31.8, 31.9, 32.1, 32.2, 32.3, 33.1, 33.2, 34.1, 34.2, 34.3, 34.4, 34.5, 35.1, 35.2, 35.3, 35.4, 36.1, 36.2, 36.3, 37.1, 37.2, 37.3, 37.4, 38.1, 38.2, 38.3, 38.4, 38.5, 38.6, 39.1, 39.2, 39.3, 39.4, 40.1, 40.2, 40.3, 40.4, 41.1, 42.1, 42.2, 42.3, 42.4, 43.1, 43.2, 43.3, 43.4, 43.5, 43.6, 44.1, 44.2, 44.3, 45.1, 46.1, 46.2, 46.3, 47.1, 47.2, 47.3, 47.4, 48.1, 48.2, 48.3, 48.4, 48.5, 48.6, 49.1, 49.2, 49.3, 49.4, 49.5, 50.1, 50.2, 51.1, 51.2, 51.3, 51.4, 52.1, 53.1, 53.2, 53.3, 53.4, 53.5, 54.1, 54.2, 54.3, 55.1, 56.1, 56.2, 56.3, 56.4, 56.5, 56.6, 56.7, 56.8, 56.9, 56.10, 56.11, 56.12, 56.13, 56.14, 57.1, 57.2, 58.1, 59.1, 59.2, 60.1, 60.2, 60.3, 60.4, 61.1, 61.2, 61.3, 61.4, 62.1, 62.2, 62.3, 62.4, 62.5, 62.6, 62.7, 62.8, 63.1, 63.2, 63.3, 63.4, 63.5, 63.6, 63.7, 63.8, 63.9, 64.1, 64.2, 64.3, 64.4, 64.5, 64.6, 64.7, 64.8, 65.1, 65.2, 65.3, 65.4, 66.1, 66.2, 66.3, 67.1, 67.2, 68.1, 68.2, 68.3, 68.4, 69.1, 69.2, 69.3, 69.4, 70.1, 70.2, 71.1, 71.2, 71.3, 71.4, 71.5, 71.6, 71.7, 72.0, 72.1, 72.2, 72.3, 72.4, 72.5, 72.6, 72.7, 72.8, 72.9, 72.10, 72.11, 73.1, 74.0, 74.1, 74.2, 74.3, 75.0, 75.1, 76.1, 76.6, 76.7, 76.8, 76.9, 76.10, 76.11, 77.0, 77.1, 77.2, 77.3, 77.4, 77.5, 78.1, 78.2, 79.1, 80.1, 80.2, 80.3, 80.4, 80.5, 81.1, 81.2, 81.3.

**Modulo (0):** none.
<!-- counts:end -->

The four open nodes, 76.2, 76.3, 76.4 and 76.5, are not needed for *Imaginary Geometry* II to IV: no other
node needs them. They are in work, see [`docs/WHO-DOES-WHAT.md`](docs/WHO-DOES-WHAT.md).

## Theorems of other authors

Five theorems of other authors were at first quoted without a proof. No node counted above rests on an
unproved theorem from the literature any more. Four of the five are proved here in the form in which
they were quoted; the documentation comment at each declaration quotes the source.

| Declaration | Source |
|---|---|
| `IGBlueprint.Lib.ExtYu.prop_2_1` | P. Yu, *Time-reversal of multiple-force-point chordal SLE_κ(ρ)*, arXiv 2211.04581v2, Proposition 2.1 |
| `IGBlueprint.Lib.ExtWangWuLevel.two_level_lines` | M. Wang and H. Wu, *Level lines of Gaussian free field I*, arXiv 1412.3839v3, Proposition 2.4.5 |
| `IGBlueprint.Lib.ExtWangWuLevel.level_line_reversal` | M. Wang and H. Wu, arXiv 1412.3839v3, Theorem 1.1.6 |
| `IGBlueprint.Lib.ExtZhan.reversal_one_force` | D. Zhan, *Reversibility of some chordal SLE(κ; ρ) traces*, arXiv 0807.3265v2, Theorem 1.1 |

The fifth, the one-sided reversal of P. Yu (arXiv 2211.04581v2, Theorem B, case κ ∈ (0, 4]), is not proved
in general. Only node 6.5 used it, and only for words with one mark; that case is proved, as
`IGBlueprint.Lib.ExtYuOne.wY_rev_one`.

## Open nodes and statements that need repair

Open nodes have state `open` in [`docs/nodes.tsv`](docs/nodes.tsv). Some statements were found to
be false, empty or too strong as written. The changes made are listed with the reason in
[`docs/WHO-DOES-WHAT.md`](docs/WHO-DOES-WHAT.md); what still needs repair would stand in
[`docs/statements-to-repair.md`](docs/statements-to-repair.md).

<!-- repair:start -->
At present 0 statements are marked REPAIR and 0 CHECK_SCOPE.
<!-- repair:end -->

## Building

The project uses Lean 4.34.0-rc2 (see `lean-toolchain`), Mathlib at the revision in
`lakefile.lean`, and the library in `formalizations/` of
[`leobon12/lean-research`](https://github.com/leobon12/lean-research) at commit
`0ffd58f86b0b856a455afb227d0d551721456bed`. That repository is private, so you need access to it.

At present the upstream library has to be put in place by hand. The entry `ig` in this repository is
a symbolic link that does not resolve in a fresh clone. Replace it by a link to the upstream
`formalizations` directory:

```sh
git clone https://github.com/leobon12/lean-research
git -C lean-research checkout 0ffd58f86b0b856a455afb227d0d551721456bed
# from the root of this repository:
rm ig
ln -s /path/to/lean-research/formalizations ig
lake exe cache get
lake build
```

The build is large and takes a long time.

## Checking a node

After building, put the following in a file `Check.lean` at the root of the repository

```lean
import IGBlueprint
#print axioms IGBlueprint.n1_1
```

and run

```sh
lake env lean Check.lean
```

For a node proved strictly the answer names only `propext`, `Classical.choice` and `Quot.sound`.
