# The DecorLaw root (node 78.1), w1

Root: `DL78/Root.lean`, `IGBlueprint.E3.decorLaw_of_pieces`. It compiles with exactly these texts.

## The five open statements
These are the only declarations that the root uses with `sorry` (`AxW.lean` lists them from the compiled constants).

| statement | file:line | file sha256 | who |
|---|---|---|---|
| `cross_exists` | `DL78/Cross.lean:92` | 2097011f5567 | w1 |
| `lands_measurable` | `DL78/OneCut.lean:42` | 11b8e5116b50 | group L |
| `means_exist` | `DL78/PiecesLanding.lean:556` | a33f24aea496 | w3 |
| `pocket_reach` | `DL78/PiecesChambers.lean:4878` | b2336b45fc49 | group L |
| `pocket_before` | `DL78/PiecesChambers.lean:5500` | b2336b45fc49 | group L |

`lands_measurable`: OneCut.lean is unchanged from commit 11819dae. It still contains `flow_kernel` with `sorry`, which the root no longer uses.

## Files
`MANIFEST.tsv` lists the 509 modules of the root that do not come from the main build, in build order.
`HERE x` is `x` in this folder; `ref:path` is a file of that GitHub branch with these bytes.
Module `IGBlueprint.Lib.X` is compiled under that name wherever its file lies.

Branches used:
- `group-a/79-1-open` at 06c06651af1e
- `group-a/open-pieces` at 4e9f14b427c1
- `leo/77-79-pieces` at b324094015f2
- `leo/78-80-11-pieces` at d95b1911fa82
- `main` at a156514c0476
- `team/c5` at da93b54d2b77
- `team/man-w8` at f5aa302e7612
- `team/s1` at e2cf0a323f69
- `team/w1` at c12be0a95c08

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
