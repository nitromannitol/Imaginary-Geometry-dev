# The DecorLaw root (node 78.1), w1

Root: `DL78/Root.lean`, `IGBlueprint.E3.decorLaw_of_pieces`. It compiles with exactly these texts.

## The two open statements
These are the only declarations that the root uses with `sorry` (`AxW.lean` lists them from the compiled constants).

| statement | file:line | file sha256 | who |
|---|---|---|---|
| `cross_exists` | `DL78/Cross.lean:92` | 2097011f5567 | w1 |
| `means_exist` | `DL78/PiecesLanding.lean:556` | a33f24aea496 | w3 |

`lands_measurable`, `pocket_reach` and `pocket_before` are group L's proofs (`N78_MokLnd`, `N78_MpqTop`, `N78_MpqBef` at 0d5d72020);
the stubs of those names are gone from OneCut.lean and PiecesChambers.lean, and the unused `flow_kernel` from OneCut.lean.

## `cross_exists` over group L's words (second root)
`DL78/CxRoot.lean:20` `cross_exists_of_parts` has the conclusion of `cross_exists` over `N78_MufWrd` (`leo/78-80-11-pieces`
`8796e2a7`). Compiled; `#print axioms` gives propext, Classical.choice, Quot.sound, no `sorry`; the `DL78` modules under it are
`CxEqDef CxEq CxInputs CxBefore CxRest CxRoot` (`DL78/CxRootAx.lean`). Its inputs, all hypotheses (table with files and
provers in `DL78/CxInputs.lean`):
- OPEN: `WorldStepEq`, `ReadStepEq` (ours, for `cx_cond`), `ChordStepB` (group L).
- `CxMassStep`: group L's `cx_mass_ofM` from `WorldStepM` (proved by their word), `StopStep`, `ChordStepB`, `ReadStepM`.
- Proved elsewhere: `StopStep`, `LinesValuedOnce`, `TargetChange`, `cx_term`, `cx_split`, `CxFlow` (group L), `cx_held` (c1).

| file | sha256_12 |
|---|---|
| `DL78/CxEqDef.lean` | ba26e7b16bf1 |
| `DL78/CxEq.lean` | 7057acdbb946 |
| `DL78/CxInputs.lean` | bdfaaaa98678 |
| `DL78/CxBefore.lean` | 26500c87261e |
| `DL78/CxRest.lean` | 372c18dee5f9 |
| `DL78/CxRoot.lean` | b3835696dd91 |
| `DL78/CxRootJoin.lean` | bc7d26c42624 |
| `DL78/CxRootAx.lean` | 980b4bb304d8 |
| `DL78/CxHeld.lean` | 24cbebb51e53 |
| `DL78/CxHeldAx.lean` | 348734413683 |

`DL78/CxRootJoin.lean` (joins to the proved theorems) is NOT compiled; it waits for group L's library on main. Its
`readStepM_of_eq` (`ReadStepEq` gives their `ReadStepM`) was compiled separately, over `N78_MyvTxt` with its one import line
`N78_MxyTie` replaced by `N78_MxyTxt`, `N78_MkvTxt`. `DL78/CxHeld.lean` is c1's `cx_held` (`team/c1` `cec080325`) with
its first import `DL78.CxWords` replaced by `N78_MufWrd`; it compiles, and `DL78/CxHeldAx.lean` proves `CxHeldStep` from it
(standard axioms). `MANIFEST-cx.tsv` lists the modules compiled here, over c1's build `board2/c1/lensL/farm` (238 modules, `ece79ee3`).

### Removed
`CxPath.lean`, `CxModel.lean`, `CxSame.lean`, `CxCond.lean` (git keeps them; last at `faef1e7c4`). `chamber_path`
(`CxPath`) is FALSE as typed (free `2 pi` branch of the lift `alpha`), so `cx_model`, `cx_same` and the old `cx_cond` are not
used. The old `CxBefore`, `CxRest`, `CxRoot` over `CxWords` rested on it and are replaced. `CxWords.lean` and the statement
files `CxTerm`, `CxSplit`, `CxFlow`, `CxMass`, `CxSameDef` are no longer under any root.

## Files
`MANIFEST.tsv` lists the 543 modules of the first root that do not come from the main build, in build order.
`HERE x` is `x` in this folder; `ref:path` is a file of that GitHub branch with these bytes.
Module `IGBlueprint.Lib.X` is compiled under that name wherever its file lies.

Branches used:
- `group-a/79-1-open` at 06c06651af1e
- `group-a/open-pieces` at 4e9f14b427c1
- `leo/77-79-pieces` at b324094015f2
- `leo/78-80-11-pieces` at 0d5d72020dcf
- `main` at a156514c0476
- `team/c5` at da93b54d2b77
- `team/man-w8` at f5aa302e7612
- `team/s1` at e2cf0a323f69
- `team/w1` at ba6151f88599

The remaining 13472 modules come from the main build at commit 46dc8c19b3fb (in `main`).
Its `IGBlueprint/BoxData.lean` (3282a4d31fa3) and `IGBlueprint/S77Ordered.lean` (bd401dc3ea51) differ from `main` a156514c0476.
All its oleans were checked against its current sources.

## Not on GitHub
These files of the lead's group L merge are in no fetched branch and are not copied here:
- `IGBlueprint.Lib.GaMeasurable79` 8a3867eb811a `/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/leadq/m_gl/src/IGBlueprint/Lib/GaMeasurable79.lean`
- `IGBlueprint.Lib.GaTransport79` 6776db98ce49 `/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/leadq/m_gl/src/IGBlueprint/Lib/GaTransport79.lean`
- `IGBlueprint.Lib.GaLines79` cb6d5337253f `/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/leadq/m_gl/src/IGBlueprint/Lib/GaLines79.lean`
- `IGBlueprint.Lib.N78_1Hmean` 493495c674a8 `/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/leadq/m_gl/src/IGBlueprint/Lib/N78_1Hmean.lean`
- `IGBlueprint.Lib.N78_1Whole` 6fb27c76f5d7 `/mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/leadq/m_gl/src/IGBlueprint/Lib/N78_1Whole.lean`
