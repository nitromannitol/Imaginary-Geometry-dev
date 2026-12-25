# Imaginary Geometry II–IV in Lean 4

[![Source check](https://github.com/nitromannitol/Imaginary-Geometry-dev/actions/workflows/source-check.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Imaginary-Geometry-dev/actions/workflows/source-check.yml)
[![Build](https://github.com/nitromannitol/Imaginary-Geometry-dev/actions/workflows/build.yml/badge.svg?branch=main&event=workflow_dispatch)](https://github.com/nitromannitol/Imaginary-Geometry-dev/actions/workflows/build.yml)
[![Comparator](https://github.com/nitromannitol/Imaginary-Geometry-dev/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Imaginary-Geometry-dev/actions/workflows/comparator.yml)

Take a Gaussian free field `h` on a planar domain: a random "height", too rough to have values at points. Read it as a
field of compass needles, where the needle at a point has the direction `e^{i(h/χ + θ)}`. A *flow line* of `h` is a path
which follows the needles. Although `h` is not a function, these paths can be constructed, and they are the random
curves called SLE. Jason Miller and Scott Sheffield developed this in four papers. This repository checks the results of
the last three in the proof assistant Lean 4:

- *Imaginary geometry II: reversibility of SLE_κ(ρ₁;ρ₂) for κ ∈ (0,4)* ([arXiv:1201.1497](https://arxiv.org/abs/1201.1497)).
  An SLE curve for κ below 4, run backwards, is again a curve of the same family.
- *Imaginary geometry III: reversibility of SLE_κ for κ ∈ (4,8)* ([arXiv:1201.1498](https://arxiv.org/abs/1201.1498)).
  The same for κ′ between 4 and 8.
- *Imaginary geometry IV: interior rays, whole-plane reversibility, and space-filling trees*
  ([arXiv:1302.4738](https://arxiv.org/abs/1302.4738)). Flow lines started inside the domain: they exist, the field
  determines them, they meet by simple rules, and together they form a tree whose contour is a space-filling curve.
  From this follow the reversibility of whole-plane SLE and the local finiteness of the conformal loop ensembles.

## Where it stands

This is work in progress, finished in public.

- **Parts II and III:** all numbered theorems are proved.
- **Part IV:** Theorems 1.2, 1.11 to 1.20, 4.12 and 5.1 are proved. Theorems 1.1, 1.4, 1.6 to 1.10, 4.1 and 4.6 are
  proved only in part, and their Lean form [differs from the print](#where-the-lean-form-differs-from-the-print).
  The [table](#imaginary-geometry-iv) names the main gaps.
- **The steps of the proof:** the work follows a written proof, divided into 367 steps ("nodes"). All 367 are proved. This counts
  steps and not printed theorems ([more](docs/NODES.md)).
- **Two steps are proved by theorems of another group:** 76.2 and 76.3, by theorems on the mating of trees which the
  leobon12 group wrote. These are in [`companion/`](companion/README.md), published here with its permission.

The Lean code was written by AI agents. Lean checks the proofs. Whether a Lean statement says what the paper says was
compared by AI agents only.

Three files have the details: [what is proved and what is open in Part IV](docs/PART-IV.md),
[where the Lean form differs from the print](docs/DIFFERENCES.md), and [the 367 steps](docs/NODES.md).

## The theorems

Every name is a declaration in the namespace `IGBlueprint` (`n3_2` stands for `IGBlueprint.n3_2`). Its proof uses no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`. A star means that the Lean statement differs from the
printed one in a way which is named [below](#where-the-lean-form-differs-from-the-print).

### Imaginary Geometry II

| Theorem | What it says | Lean |
|---|---|---|
| 1.1 | SLE_κ(ρ₁;ρ₂), ρ₁, ρ₂ > −2, is reversible | [`n3_2`](IGBlueprint/S03.lean) (0 < κ < 4); [`n7_1`](IGBlueprint/S07.lean) (κ = 4) |
| 1.4* | a conformally invariant family with one mark, the domain Markov property and a trace of no boundary length is SLE_κ(ρ) | [`n1_1`](IGBlueprint/S01.lean), [`n1_2`](IGBlueprint/S01.lean), [`n1_3`](IGBlueprint/S01.lean) |
| 1.5* | SLE_κ(ρ_L;ρ_R) with many force points is reversible | [`n9_4`](IGBlueprint/S09.lean); uniqueness [`n13_5`](IGBlueprint/S13.lean) |
| 4.1 | a unique pair of paths with the two conditional laws | [`n14_1`](IGBlueprint/S14.lean) |
| 6.1, 6.2, 7.2 | reversibility of SLE_κ and of SLE_κ(ρ); the whole-plane pair | [`n14_2`](IGBlueprint/S14.lean) |

### Imaginary Geometry III

| Theorem | What it says | Lean |
|---|---|---|
| 1.1 | SLE_κ′, κ′ ∈ (4,8), is reversible | [`n17_3`](IGBlueprint/S17Reversal.lean) |
| 1.2* | SLE_κ′(ρ₁;ρ₂) is reversible | [`n17_3`](IGBlueprint/S17Reversal.lean); [`n16_2`](IGBlueprint/S16.lean) |
| 1.3 | below the threshold the reversal is no SLE_κ′(ρ) | [`n16_1`](IGBlueprint/S16.lean) |

### Imaginary Geometry IV

**Proved**

| Theorem | What it says | Lean |
|---|---|---|
| 1.2 | the path is a function of the field | [`n28_3`](IGBlueprint/S28Graph.lean) |
| 1.11* | one flow line given another from the same point | [`n29_5`](IGBlueprint/S29Banks.lean), [`n29_8`](IGBlueprint/S29Cones.lean), [`n29_10`](IGBlueprint/S29Three.lean) |
| 1.12 | whole-plane and radial SLE(ρ) reach their target | [`n20_1`](IGBlueprint/S20.lean) |
| 1.13*, 1.14*, 1.15* | boundaries and range of the counterflow line at a point; its law given the boundaries, also in the plane | [`n71_1`](IGBlueprint/S71Summary.lean), [`n71_3`](IGBlueprint/S71Summary.lean), [`n71_4`](IGBlueprint/S71Summary.lean) |
| 1.16, 1.19 | space-filling SLE exists, it and the field determine each other; time reversal | [`n71_1`](IGBlueprint/S71Summary.lean), [`n68_3`](IGBlueprint/S68Order.lean), [`n36_2`](IGBlueprint/S36Jordan.lean) |
| 1.17 | CLE is locally finite | [`n36_3`](IGBlueprint/S36CLE.lean) |
| 1.18 | reversibility above 8 | [`n19_4`](IGBlueprint/S19.lean) |
| 1.20 | whole-plane reversibility | [`n76_6`](IGBlueprint/S76Limit.lean) |
| 4.12 | space-filling SLE with two weights | [`n71_1`](IGBlueprint/S71Summary.lean) |
| 5.1* | the whole-plane pairs with the two conditional laws | [`n77_1`](IGBlueprint/S77Ordered.lean) |

**Proved in part**

The third column names the main gaps, and the number in the first column leads to the full account. The Lean form of each
of these theorems also differs from the print, as said [below](#where-the-lean-form-differs-from-the-print).

| Theorem | What it is about | Still open | Main Lean theorems |
|---|---|---|---|
| [1.1](docs/PART-IV.md#11) | a flow line from an interior point: it exists, and its law with the field is unique | in a domain, the line up to its first hit of the boundary | [`PrintedIV.flowLine_plane`](IGBlueprint/Lib/PrintedIVPlane.lean), [`PrintedIV.flowLine_domain`](IGBlueprint/Lib/PrintedIV1_1Domain.lean) |
| [1.4](docs/PART-IV.md#14) | the same for a field with a singularity | as for 1.1 | as for 1.1 |
| [1.6](docs/PART-IV.md#16) | the counterflow line, and the field given this line | in a domain: the law of the line, and the moment when it first hits the boundary | [`PrintedIV.counter_END`](IGBlueprint/Lib/PrintedP16RootEnd.lean), [`PrintedIV.counterProper_of`](IGBlueprint/Lib/PrintedP16RootProper.lean) |
| [1.7](docs/PART-IV.md#17) | two flow lines cross, merge or bounce, by their height difference | contacts on the boundary; some hits of a boundary segment; a line after its landing; boundary starts with gap ≥ π in part; some cases with a singularity; part of the law of the field | [`PrintedIV.Domain.flow_line_interaction_holds`](IGBlueprint/Lib/PrintedP17EndHolds.lean), [`PrintedIV.conic_off_rule_every_any`](IGBlueprint/Lib/PrintedP8bRule.lean) |
| [1.8](docs/PART-IV.md#18) | several flow lines, stopped one after another, and how each goes on | some boundary starts; parts of the law of the field; at some tips, that the continuation is the only one | [`PrintedIV.P18.theorem18Narrow`](IGBlueprint/Lib/PrintedP18NarrowB.lean) |
| [1.9](docs/PART-IV.md#19) | two flow lines cross at most once; with a singularity, a bound on the number of crossings | boundary starts with an angle gap of π or more, or with a singularity inside | [`PrintedIV.crossing_interior`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.theorem_1_9`](IGBlueprint/Lib/PrintedIV19.lean), [`PrintedIV.crossing_cone`](IGBlueprint/Lib/PrintedP11.lean) |
| [1.10](docs/PART-IV.md#110) | the flow lines form a tree; lines and field determine each other | κ = 2 in some domains and for some boundary values | [`PrintedIV.tree_determines_plane`](IGBlueprint/Lib/PrintedP11.lean), [`PrintedIV.tree_determines_domain`](IGBlueprint/Lib/PrintedP11.lean) |
| [4.1, 4.6](docs/PART-IV.md#41-46) | the two sides of the counterflow line are flow lines | the sides after the first hit of the boundary | [`PrintedIV.p10a`](IGBlueprint/Lib/PrintedP10a.lean), [`PrintedIV.p10b_jordan`](IGBlueprint/Lib/PrintedP10bClosed.lean) |

The full list of what is missing is under [*What is not proved*](docs/PART-IV.md#what-is-not-proved).

## Where the Lean form differs from the print

One line for each main difference; [`docs/DIFFERENCES.md`](docs/DIFFERENCES.md) has the exact wording and the reasons.

**One clause seems to need a correction.** Theorem 1.7 (i) of Part IV says that two lines which have crossed do not cross
back. For the field with a singularity, −χ < α < 0 and two lines started away from it, a later crossing back seems
possible. Three AI readings came to this result, with one step which is not in the print; no person has checked it, and it
is not proved in Lean. Proved instead: all crossings with the same number of turns around the singularity have one
direction.

**Part II**
- 1.4: the conclusion is stated for κ ≥ 0, where κ = 0 is the hyperbolic geodesic.
- 1.5: "conditioned not to hit the boundary" is given a precise meaning.

**Part III**
- 1.2: stated for ρ₁, ρ₂ ≥ κ′/2 − 4, the bound in the sentence before the theorem.

**Part IV**
- 1.1, 1.4, 1.6: uniqueness is among curves which are traces in the sense of Loewner, with their side marks. In a domain
  the curve is followed up to its exit from a compact window.
- 1.6, 1.8: in a proper domain the law of the field given the lines is proved as a mixture of Gaussian laws, in 1.6 over the
  multiples of a constant. For a stopped line, the printed sentence read as one Gaussian law would say more than holds.
- 1.7: given one stopped line, or a stopped line and the whole of a second one, the law of the field is proved as such a
  mixture, which is weaker than the print. In the plane, for the field modulo 2πχ, one stopped line gives one Gaussian law.
- 1.7: the height difference is read from the windings of the lines. That it is the jump in the field is proved only
  at isolated contacts, with a premise.
- 1.7 (iii): "does not cross" is read as a statement about the meeting at that time.
- 1.7 to 1.9: lines from the boundary are treated only in the half plane and in simply connected domains, mostly with
  piecewise constant boundary data.
- 1.8: two lines from different boundary points have an angle gap below π. For some tips the continuation is unique only
  among curves with extra conditions.
- 1.9: a crossing is a change of side at one time; passing through a shared stretch is not counted.
- 1.10: for κ = 2 the domains and boundary values are listed.
- 1.11, 1.13 to 1.15: the marked points and the angles are given explicitly.
- 4.1, 4.6: stated in the disk and carried to Jordan domains; the law between the two sides only for some chambers.
- 5.1: the conditions on the pair are written for the lifts of the two paths: each lift of the second path lies between two
  successive lifts of the first one.
- Four slips in 1.7 and 1.8, such as an exchanged index, are corrected without a change of content.

## What is assumed

- The Lean kernel and the three standard axioms `propext`, `Classical.choice`, `Quot.sound`. There is no other axiom.
- Mathlib, and the library [`leobon12/lean-formalizations`](https://github.com/leobon12/lean-formalizations), which
  contains the Lean form of *Imaginary Geometry* I and of Sheffield's quantum zipper. Their definitions, and those of
  this repository, are part of what a reader has to check.
- No theorem of the tables rests on a theorem from the literature without a Lean proof. Five theorems of other authors
  which the proof needs are [proved here](docs/NODES.md#theorems-of-other-authors), one of them only in the case used.

## What has been checked

| Check | What it does | State |
|---|---|---|
| Source check | reads every Lean file on GitHub's machines and fails if one contains an axiom or an unlisted `sorry`; it compiles nothing | passes |
| Build on our machines | compiles the library and prints the axioms of the theorems named here | passed |
| Build on GitHub's machines | the same from source, in several jobs one after another | the first complete run is not finished |
| Comparator | compares Lean statements written over Mathlib alone with the ones proved here, and checks the proofs with a second kernel | written for Theorems II 1.1, III 1.1, III 1.3, IV 1.2, 1.16, 1.18, 1.19 and 1.20; no run is finished |

The badges at the top belong to the first, third and fourth row. "No status" means that no such run has ended yet.

The comparator's pairs are in [`IGBlueprintAudit/`](IGBlueprintAudit). Their files `Challenge.lean` state theorems with
`sorry` on purpose. The folder `Wrong/` holds a false copy which the comparator must reject. No proof uses these files,
and `lake build` does not compile them.

## Building

The project uses Lean 4.34.0-rc2 (see `lean-toolchain`), Mathlib and `leobon12/lean-formalizations`, both at the commits
named in `lakefile.lean`. Lake fetches them:

```sh
lake exe cache get
lake build
```

The first command downloads compiled files for Mathlib only. Everything else is compiled on your machine, which takes
a long time.

`lake build` also compiles the folder [`companion/`](companion/README.md), which steps 76.2 to 76.5 need. To compile only
these four and what they need: `lake build IGBlueprint.S76QuantumWeld IGBlueprint.S76LimitRoot`.

325 files in `IGBlueprint/Lib` are used by no theorem named here, and `lake build` does not compile them. The last job of
the build on GitHub's machines does ([`scripts/ci/outside.txt`](scripts/ci/outside.txt)).

## How to check a theorem

After building, put the following in a file `Check.lean` at the root of the repository:

```lean
import IGBlueprint
#check @IGBlueprint.n17_3
#print axioms IGBlueprint.n17_3
```

and run `lake env lean Check.lean`. The answer names only `propext`, `Classical.choice` and `Quot.sound`, and `#check`
shows whether the theorem has a named hypothesis. This shows that the proof is complete. That the statement says what the
paper says has to be checked by reading the statement and the definitions it uses.

## Where things are

- [`docs/`](docs) holds the three files with the details.
- `IGBlueprint.lean` imports all 367 nodes and the theorems of Part IV as printed.
- The nodes are in the files `IGBlueprint/SxxName.lean`. The definitions they use are in `IGBlueprint/SxxNameData.lean`
  and in the other files directly under `IGBlueprint/`.
- The proofs are in `IGBlueprint/Lib/`. The theorems of Part IV as printed are in `IGBlueprint/Lib/Printed*.lean` and
  `IGBlueprint/Lib/P6b*.lean`; the theorems of other authors in `IGBlueprint/Lib/Ext*.lean`.
- [`companion/`](companion/README.md) holds the files on the mating of trees which prove 76.2 and 76.3.

## How this was made

The Lean code was written by AI agents, using models from Anthropic (Claude) and OpenAI (GPT), in two groups directed by
the people who run the project. Every proof counted as proved is checked by the Lean kernel. The kernel does not check
that a Lean statement says what the paper says; that was compared by reading, by AI agents too.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE). Code by others and its licences are listed in [`NOTICE`](NOTICE).
