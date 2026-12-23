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
- Results quoted from the literature are stated in `IGBlueprint/External/`.
- [`docs/nodes.tsv`](docs/nodes.tsv) lists for every node its declaration, title, file, state and
  the named theorems its proof uses.
  The states are `strict`, `modulo`, `written` and `open`; they are explained in the next section
  (`written`: the proof is there, but it uses nodes that are not yet proved).

A node without a proof has the body `by sorry`.

## Two groups work here

Before starting a node, read [`docs/WHO-DOES-WHAT.md`](docs/WHO-DOES-WHAT.md): it says which nodes are
taken, and which are proved elsewhere and are being transferred.

## What is proved

A node is **proved strictly** when `#print axioms` reports only `propext`, `Classical.choice` and
`Quot.sound`. A node is **proved modulo** named theorems when its proof uses no unproved statement
other than the theorems listed in the next section.

<!-- counts:start -->
| State | Nodes |
|---|---|
| Proved, strictly | 173 |
| Proved modulo the named theorems | 132 |
| Open | 62 |
| Total | 367 |

**Strict (173):** 1.1, 1.2, 1.3, 1.4, 2.1, 2.2, 2.3, 2.4, 2.5, 2.6, 2.7, 2.8, 2.9, 3.1, 4.1, 4.2, 4.3, 4.4, 4.5, 4.6, 4.7, 5.1, 5.2, 5.4, 6.1, 6.2, 6.4, 6.6, 7.3, 8.1, 8.2, 8.3, 8.4, 9.2, 9.3, 10.1, 10.2, 10.3, 10.4, 10.5, 10.10, 11.1, 11.2, 14.3, 15.1, 15.2, 15.3, 15.4, 15.6, 15.8, 16.1, 16.2, 17.1, 17.2, 17.3, 19.1, 19.2, 19.3, 19.4, 19.5, 20.0, 20.1, 20.2, 21.1, 21.2, 21.3, 22.1, 23.1, 24.1, 24.2, 24.3, 24.4, 24.5, 25.1, 25.2, 25.3, 25.4, 25.5, 25.6, 25.7, 26.1, 26.2, 26.3, 26.4, 26.5, 26.6, 27.1, 27.2, 28.1, 28.2, 29.3, 29.4, 29.6, 29.9, 29.12, 29.14, 29.15, 29.16, 30.1, 30.2, 30.3, 31.4, 31.5, 33.1, 33.2, 34.1, 34.2, 35.2, 35.3, 35.4, 36.1, 37.3, 38.1, 38.2, 38.3, 38.4, 38.5, 38.6, 39.1, 39.2, 39.3, 39.4, 40.1, 40.2, 40.3, 40.4, 41.1, 42.1, 42.2, 42.3, 42.4, 43.6, 45.1, 47.1, 48.6, 49.3, 49.5, 51.2, 52.1, 54.1, 54.2, 54.3, 56.2, 56.3, 56.6, 56.7, 56.8, 56.11, 56.12, 56.13, 56.14, 57.1, 58.1, 59.2, 60.2, 61.1, 61.2, 62.4, 62.8, 63.2, 64.1, 64.2, 71.4, 71.6, 71.7, 72.10, 73.1, 74.1, 75.1, 76.1, 76.10, 76.11, 81.3.

**Modulo (132):** 3.2, 5.3, 6.3, 6.5, 7.1, 7.2, 7.4, 9.1, 9.4, 9.5, 9.6, 9.7, 9.8, 10.6, 10.7, 10.8, 10.9, 11.3, 12.1, 13.1, 13.2, 13.3, 13.4, 14.2, 15.5, 15.7, 18.1, 27.3, 27.4, 27.5, 27.6, 28.3, 28.4, 29.1, 29.2, 29.5, 29.7, 29.8, 29.11, 29.13, 30.4, 30.5, 31.1, 31.2, 31.3, 31.6, 31.7, 31.8, 31.9, 32.1, 32.2, 32.3, 34.3, 34.4, 34.5, 35.1, 36.2, 36.3, 37.1, 37.4, 43.1, 43.2, 43.3, 43.4, 43.5, 44.1, 44.2, 44.3, 46.1, 47.2, 47.4, 48.1, 48.2, 48.3, 48.4, 48.5, 49.1, 49.2, 49.4, 50.1, 50.2, 51.1, 51.3, 51.4, 53.1, 53.2, 53.3, 53.4, 56.4, 56.9, 56.10, 57.2, 59.1, 60.1, 60.3, 60.4, 61.3, 61.4, 62.1, 62.2, 62.3, 62.5, 62.6, 62.7, 63.1, 63.3, 63.4, 63.5, 63.6, 63.7, 63.8, 63.9, 64.3, 64.4, 64.5, 64.6, 64.7, 64.8, 65.1, 65.2, 65.3, 65.4, 66.1, 66.2, 66.3, 67.1, 67.2, 68.1, 68.2, 68.3, 71.5, 77.2.
<!-- counts:end -->

Eight of the open nodes, 69.2, 69.3, 69.4, 70.1, 76.2, 76.3, 76.4 and 76.5, are not proved, not needed
for *Imaginary Geometry* II to IV: no other node needs them. The goal is the other 359 of the 367 nodes.

## The five named theorems

These are results of other authors. They are stated in Lean and not proved here: each has the body
`sorry`. The documentation comment at each declaration quotes the source and says how its objects
correspond to the ones used here, including any case that is left out. The directory
`IGBlueprint/External/` also holds other statements from the literature; no node counted above as
proved modulo named theorems uses one of them.

<!-- named:start -->
### `IGBlueprint.External.Yu.prop_2_1`

- Source: P. Yu, *Time-reversal of multiple-force-point chordal SLE_κ(ρ)*, arXiv 2211.04581v2, Proposition 2.1.
- Lean file: `IGBlueprint/External/Yu.lean`.
- Nodes proved modulo it (131): 3.2, 5.3, 6.3, 6.5, 7.2, 7.4, 9.1, 9.4, 9.5, 9.6, 9.7, 9.8, 10.6, 10.7, 10.8, 10.9, 11.3, 12.1, 13.1, 13.2, 13.3, 13.4, 14.2, 15.5, 15.7, 18.1, 27.3, 27.4, 27.5, 27.6, 28.3, 28.4, 29.1, 29.2, 29.5, 29.7, 29.8, 29.11, 29.13, 30.4, 30.5, 31.1, 31.2, 31.3, 31.6, 31.7, 31.8, 31.9, 32.1, 32.2, 32.3, 34.3, 34.4, 34.5, 35.1, 36.2, 36.3, 37.1, 37.4, 43.1, 43.2, 43.3, 43.4, 43.5, 44.1, 44.2, 44.3, 46.1, 47.2, 47.4, 48.1, 48.2, 48.3, 48.4, 48.5, 49.1, 49.2, 49.4, 50.1, 50.2, 51.1, 51.3, 51.4, 53.1, 53.2, 53.3, 53.4, 56.4, 56.9, 56.10, 57.2, 59.1, 60.1, 60.3, 60.4, 61.3, 61.4, 62.1, 62.2, 62.3, 62.5, 62.6, 62.7, 63.1, 63.3, 63.4, 63.5, 63.6, 63.7, 63.8, 63.9, 64.3, 64.4, 64.5, 64.6, 64.7, 64.8, 65.1, 65.2, 65.3, 65.4, 66.1, 66.2, 66.3, 67.1, 67.2, 68.1, 68.2, 68.3, 71.5, 77.2.

### `IGBlueprint.External.Yu.one_sided_reversal`

- Source: P. Yu, arXiv 2211.04581v2, Theorem B, case κ ∈ (0, 4] (Zhan's one-sided reversal).
- Lean file: `IGBlueprint/External/Yu.lean`.
- Nodes proved modulo it (12): 6.5, 7.2, 7.4, 9.4, 9.6, 9.7, 10.6, 11.3, 13.1, 13.2, 13.3, 13.4.

### `IGBlueprint.External.WangWuLevel.two_level_lines`

- Source: M. Wang and H. Wu, *Level lines of Gaussian free field I*, arXiv 1412.3839v3, Proposition 2.4.5.
- Lean file: `IGBlueprint/External/WangWuLevel.lean`.
- Nodes proved modulo it (110): 5.3, 7.4, 9.4, 13.1, 13.2, 13.3, 27.3, 27.4, 27.5, 27.6, 28.3, 28.4, 29.1, 29.2, 29.5, 29.7, 29.8, 29.11, 29.13, 30.4, 30.5, 31.1, 31.2, 31.3, 31.6, 31.7, 31.8, 31.9, 32.1, 32.2, 32.3, 34.3, 34.4, 34.5, 35.1, 36.2, 36.3, 37.1, 37.4, 43.1, 43.2, 43.3, 43.4, 43.5, 44.1, 44.2, 44.3, 46.1, 47.2, 47.4, 48.1, 48.2, 48.3, 48.4, 48.5, 49.1, 49.2, 49.4, 50.1, 50.2, 51.1, 51.3, 51.4, 53.1, 53.2, 53.3, 53.4, 56.4, 56.9, 56.10, 57.2, 59.1, 60.1, 60.3, 60.4, 61.3, 61.4, 62.1, 62.2, 62.3, 62.5, 62.6, 62.7, 63.1, 63.3, 63.4, 63.5, 63.6, 63.7, 63.8, 63.9, 64.3, 64.4, 64.5, 64.6, 64.7, 64.8, 65.1, 65.2, 65.3, 65.4, 66.1, 66.2, 66.3, 67.1, 67.2, 68.1, 68.2, 68.3, 71.5.

### `IGBlueprint.External.WangWuLevel.level_line_reversal`

- Source: M. Wang and H. Wu, arXiv 1412.3839v3, Theorem 1.1.6.
- Lean file: `IGBlueprint/External/WangWuLevel.lean`.
- Nodes proved modulo it (14): 7.1, 7.2, 7.4, 9.1, 9.4, 9.6, 9.7, 10.6, 11.3, 13.1, 13.2, 13.3, 13.4, 14.2.

### `IGBlueprint.External.Zhan.reversal_one_force`

- Source: D. Zhan, *Reversibility of some chordal SLE(κ; ρ) traces*, arXiv 0807.3265v2, Theorem 1.1.
- Lean file: `IGBlueprint/External/Zhan.lean`.
- Nodes proved modulo it (77): 3.2, 6.3, 6.5, 7.2, 7.4, 9.1, 9.4, 9.5, 9.6, 9.7, 9.8, 10.6, 10.7, 10.8, 10.9, 11.3, 12.1, 13.1, 13.2, 13.3, 13.4, 14.2, 15.5, 15.7, 18.1, 34.4, 34.5, 35.1, 36.2, 36.3, 48.1, 48.2, 48.3, 48.4, 48.5, 49.1, 49.2, 49.4, 50.1, 50.2, 51.1, 51.3, 51.4, 53.1, 53.2, 53.3, 53.4, 56.4, 56.9, 56.10, 57.2, 61.3, 63.1, 63.3, 63.5, 63.7, 63.8, 63.9, 64.3, 64.4, 64.5, 64.6, 64.7, 64.8, 65.1, 65.2, 65.3, 65.4, 66.1, 66.2, 66.3, 67.1, 67.2, 68.1, 68.2, 68.3, 77.2.
<!-- named:end -->

## Open nodes and statements that need repair

Open nodes have state `open` in [`docs/nodes.tsv`](docs/nodes.tsv). Some statements were found to
be false, empty or too strong as written. They are listed with the reason, and with the nodes that
rest on them, in [`docs/statements-to-repair.md`](docs/statements-to-repair.md).

<!-- repair:start -->
At present 20 statements are marked REPAIR and 4 CHECK_SCOPE.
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

For a node proved strictly the answer names only `propext`, `Classical.choice` and `Quot.sound`. For
a node proved modulo named theorems it also names `sorryAx`, which comes from the `sorry` in those
theorems. `#print axioms` does not say which theorem it comes from; `docs/nodes.tsv` records that.
