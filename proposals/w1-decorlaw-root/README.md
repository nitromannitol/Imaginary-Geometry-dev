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

## `cross_exists` from five statements (second root)
`DL78/CxRoot.lean:24` `cross_exists_of_parts (L : LinesValuedOnce) (hc : TargetChange)` has the conclusion of
`cross_exists`, word for word. `L` is the statement of group L's `linesValuedOnce` (`N78_MvtTxt`) and `hc` the change of
target (`CxTargetW`): both are hypotheses. The words are in `DL78/CxWords.lean`; a later piece takes the conclusions of
the earlier ones (`CxHeldOK`, `CxTermOK`, `CxSplitOK`) as hypotheses. Each statement is open (`sorry`) in its own file.

| statement | file:line | file sha256 | who |
|---|---|---|---|
| `cx_held` | `DL78/CxHeld.lean:17` | 17b5338634e9 | proved by c1: `board2/c1/cx/P148_cxHeld.lean` b2167744e89b (note below) |
| `cx_flow` | `DL78/CxFlow.lean:17` | d5280d40532e | Penn P127 |
| `cx_term` | `DL78/CxTerm.lean:17` | e6aaab8b2744 | Penn P128 |
| `cx_split` | `DL78/CxSplit.lean:17` | c8834a84401b | Penn P129 |
| `cx_rest` | `DL78/CxRest.lean:22` | 603e172b535a | **proved from `cx_before`** |
| `cx_before` | `DL78/CxBefore.lean:23` | 97f36c541b85 | **proved from `cx_cond` and `cx_mass`** |
| `cx_cond` | `DL78/CxCond.lean` | 1b5461a09fd0 | **proved from `cx_same` and `chamber_markov`** |
| `cx_same` | `DL78/CxSame.lean` | 5bdbde40f828 | **proved from `cx_model`, `chamber_path`, `terminal_same`, `TargetChange`**; words in `DL78/CxSameDef.lean` 3afd219130ad |
| `cx_model` | `DL78/CxModel.lean` | 9e68118d94a5 | open: the success law from one field of the moving path |
| `chamber_path` | `DL78/CxPath.lean` | 82caa38c2e9f | open: the same path on one field, no experiment (`q < 4`) |
| `chamber_markov` | `DL78/CxMarkov.lean` | 1e805ec376e0 | proved by group L (`N78_Mxr`, 5461dea1690b), same words; not compiled here |
| `cx_mass` | `DL78/CxMass.lean:21` | d555be63ad53 | open: the experiment before the landing test |
| equality forms | `DL78/CxEq.lean` | 7057acdbb946 | **`WorldStepEq`, `ReadStepEq` (`DL78/CxEqDef.lean` 0e1df559a1ad, open; both ask `IndexOnce` of the set `G`) with `StopStep`, `ChordStepB` give `cx_cond`; `ReadStepEq` gives `ReadStepB`; `cx_mass` is to come from the `≤` forms** (standard axioms only) |
| `TargetChange (def)` | `DL78/CxTargetW.lean:18` | 75e33e5d2fec | group L proves it |
| `terminal_same` | `DL78/CxTerminalSame.lean:17` | 96a065d68b91 | free; for flowPart_unique only |

`DL78/CxHc.lean:18` `targetChange_of_terminalLaw`: `TargetChange` from the statement of group L's `terminal_law`
(`N78_MtoFin`, 6816a705), proved; where that module is imported, `targetChange_of_terminalLaw terminal_law` is `hc`.
`terminal_same` is group L's `Lib.N78_Mto.last_same`.

Name clash in group L's tree: `IGBlueprint.E3.turn` is declared in `N78_1FinCutA:38` and in `N78_MkvTxt:49`. c1's proof of
`cx_held` imports the first (through `PiecesChambers`), `cx_same` and `cx_rest` the second, so `CxRoot` still imports the
statement file `DL78/CxHeld.lean`. After one of the two is renamed, c1's text replaces it.

## Files
`MANIFEST.tsv` lists the 515 modules of the root that do not come from the main build, in build order.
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
