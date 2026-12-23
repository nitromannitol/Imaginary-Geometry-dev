# Open pieces that group L may take over (23 December 2026)

This branch is `group-a/next-main` (3eb050e2, block Q with the repaired 77.4), then our helper modules
(`IGBlueprint/Lib/N77*` to `N81*`), then this folder. It is for reading and for building on; it is not for main.

- The node texts are those of block Q, agreed by both groups. They are in the modules `S77Support` to `S81Ends` here.
- Every other named statement in this folder is ours only. If a word of one changes we write it in issue 1.
- A definition `X : Prop` in these files is a named open or closed part; a theorem that takes it as a hypothesis is proved
  from it. `sorry` stands in `77.0/N77_5PairRoot.lean` (two parts of 77.5, yours), in `78.1/XoneRoot.lean` (`step`), in `11.4/FreeModel-STATEMENT.lean`, and in
  `81.2/EndsBeforePole.lean`, where it marks open parts of 78.1 that are quoted there.
- The files repeat some definitions of each other. Join them when a node is assembled.

| folder | node | main theorem | still open under it |
|---|---|---|---|
| `77.0` | 77.0 | `ConstantRoot.lean` | 77.5, 81.2 (nodes); `PiecesCheck.lean` proves `Pieces` (it wants `N77_5PairRoot.lean` as the module `IGBlueprint.Lib.N77_5PairRoot`; compiled over an earlier base, not yet over this branch); assembly |
| `80.2` | 80.2 | `Root80_2.lean`, `n80_2_root` | nothing of its own; `P25`, `P26`, `P27` prove its three parts; join |
| `80.4` | 80.4 | `Root80_4.lean`, `n80_4_of` | nothing of its own; `LawCode` is yours; join |
| `80.5` | 80.5 | `Root80_5.lean`, `n80_5_of` | see the answers in issue 1; new: `Root80_5Stubs.lean` (first steps for `LevelStubs`, `LevelApproach`), `BanksAtStop.lean` |
| `81.1` | 81.1 | `Root81_1.lean`, `n81_1_root` | `Resample` (yours), `WpFirst` in `FirstEndExists.lean` (corrected version of the second round; notes and an unfinished attempt beside it) |
| `81.2` | 81.2 | `Root81_2.lean`, `n81_2_root` | `SingleLevel`, `EndsAe`, the join of `GrowthAlong.lean` |
| `78.1` | 78.1 | `XoneRoot.lean`, `xoneFibre` | `step`; plan in `STEP.md` |
| `78.1` | 78.1 | `CutUnique.lean`, `cutUnique_of_liftShift` | `LiftShift` |
| `78.1` | 78.1 | `CutCoding-STATEMENT.lean` | `CutCoding`, not begun |
| `78.1` | 78.1 | `StubLenses.lean`, `stub_lenses_of_open` | `OuterSuffix`, `SecondFromStub`: not tested on paper |
| `78.1` | 78.1 | `MarkAccess-STATEMENT.lean` | `mark_access`, not begun in Lean |
| `78.1` | 78.1 | `Cuts.lean`, `cuts_E4` | `first_lift_ae`, `second_exists_ae`, `order_of_lifts` |
| `78.1` | 78.1 | `PairAtRealLevels-STATEMENT.lean` | 77.5 at real levels: `retained_measurable`, `stubs_ae`, `pair_support_ae` |
| `79.1` | 79.1 | `PartFollow.lean`, `partFollow_all` | nothing: proved, for reading |
| `79.1` | 79.1 | `SecondLine.lean`, `line_reference_second` | `fore_followed`, `fore_edge` (yours if you want them); the other open statements in the file are proved elsewhere or in work, see the fifth answer |
| `78.1` | 78.1 | `KernelMean.lean`, `hmean_of_pieces`, `hmean_stopped` | `thin_trace` proved: `IGBlueprint.E3.thin_trace` in `IGBlueprint/Lib/N78_1Thin.lean` on this branch, in the words of `Lib/N78_KmnTxt.lean`; the other five reported proved by the other group |
| `78.1` | 78.1 | `BaseMeasurable.lean` | `base_measurable`, `trial_measurable`: reported proved by the other group |
| `78.1` | 78.1 | `MovingLaw.lean`, `moving_law` | `trial_factor`, `crossing_select`: reported proved by the other group; `cross_law` and `chamber_glue` are ours, in work; for `decor_exists` and `goodOn_of_trueData` see the fourth round |
| `78.1` | 78.1 | `NOTES-MarkovStep.md` | the Markov step under `cross_law`: paper statement, no Lean words yet |
| `11.4` | 11.4 | `FreeModel-STATEMENT.lean` (older form, see the answer) | `FreeModel`; its modules are on `team/w3` |
| `11.4` | 11.4 | `WallChange-STATEMENT.lean`, `compare_of_parts` | `past_ok`, `wall_change`: reported proved by the other group; `crossing_lift` is not needed; compiled over `team/s2`, commit 9b2a2af64ec37872313c8672d1b26e40a8da2b2f, not over this branch |
| `11.4` | 11.4 | `RedrawRoot.lean` | `RedrawDensity`; compiled over the same commit of `team/s2` |
| `11.4` | 11.4 | `NOTES-ReadingsDown.md` | `ReadingsDown`, stated on `team/s2` |

## Second round (23 December 2026, 17:30 UTC)

In the files of the second round `sorry` also marks the parts of 78.1 that stand at their beginning as words
(`geometry_ae`, `retained_measurable`, `ends_ae` and others) and are not used as proved. The words of `Succeeds` and `trialMap` there are being
corrected by us; none of the statements above names them. Files ending in `.lean.txt` are for reading only: they do not
compile here.

## Third round (23 December 2026, 18:00 UTC)

All five files compile over the modules of this branch, without `sorry` and with the three standard axioms.

| Folder | Node | File and theorem | What is left |
|---|---|---|---|
| `81.2` | 81.2 | `GrownMark.lean`, `IGBlueprint.GrownStub.grownMark` | nothing: `GrownMark` word for word, no hypothesis (`grown_cut_stubMark` is the same with named arguments) |
| `79.1` | 79.1 | `GrowthAnalytic.lean`, `IGBlueprint.Piece.growthAnalytic : RayAnalytic → GrowthAnalytic` | the join with `rayAnalytic : RayAnalytic` in `80.5/P31_rayAnalytic.lean` |
| `79.1` | 79.1 | `EdgeBorelRoot.lean`, `IGBlueprint.QEdge.edgeBorel_of` | `EdgeBorel p` from three inputs, each proved here: `LineReader` by `exists_stopped_line_reader` (`IGBlueprint/Lib/N79HalfDiscLine.lean`), `EdgeAC p` by `edgeAC` (`EdgeAC.lean`), `TurnSpec p` by `cut_lift` (`EdgeAC.lean`); the join is not made |
| `81.1` | 81.1 | `GoodNull.lean`, `IGBlueprint.QGood.goodBorelAE : RayAnalytic → MapAnalytic → ∀ p, GoodBorelAE p` | the join with `rayAnalytic` and with `mapAnalytic` (`IGBlueprint/Lib/N80_4MapAnalytic.lean`) |

## Fourth round (23 December 2026, 19:00 UTC)

These files compile over the modules of this branch. `sorry` marks the statements named in the last column and the parts of
78.1 that stand at the beginning of each file as words. `Base` has its present words in all of them.

| Folder | Node | File and theorem | What is left |
|---|---|---|---|
| `78.1` | 78.1 | `KernelProof.lean`, `lens_meas`, `kernel_exists`, `source_exists_all` | nothing: proved, standard axioms |
| `78.1` | 78.1 | `CutLevelMeas.lean`, `measurable_cutLevel` | nothing: proved, standard axioms |
| `78.1` | 78.1 | `TrueMarks.lean`, `decor_of_measurable` (proves `decor_exists`) | `trueDec_measurable` |
| `78.1` | 78.1 | `Receivers.lean`, `goodOn_of_pieces` (proves `goodOn_of_trueData`) | `boundary_steps`; `receiver_arc` is proved: `IGBlueprint/QScratch/E4Good2.lean` on `team/w1` at `895fcddd`; `heights_of_stepped` is ours, in work |
| `78.1` | 78.1 | `MarkovStep.lean`, statements only | `seedLine_spec`, `one_field`, `line_local`, `cut_local` |
| `78.1/joined` | 78.1 | `DepthLocalJ.lean` (`depth_local`), `HeldFreeJ.lean` (`held_free`), `J78/E5Rules.lean` | nothing: both theorems have standard axioms only; they build over your modules of `leo/78-80-11-pieces`. The files in `J78` with `sorry` only carry the words of 78.1; no proof here uses those statements |
| `78.1/joined` | 78.1 | `Assembly78.lean`: `n78_1_of_two`, `experimentsEndWell_of_two`, `Opening` | the node from 77.1, `DecorLaw` (words of `Lib/N78_1FinObs.lean`, `Base` with `GapZero`) and `Opening` (l. 50); neither of the two is proved |
| `79.1` | 79.1 | `PLAN-ForeFollowed.md`, notes on `fore_followed` | a paper plan, nothing in Lean |
| `79.1` | 79.1 | `Lines79.lean`, `Measurable79.lean`, `Transport79.lean`, `Steps79.lean` | the former files without the copied definitions, so without import cycles; `disk_followed`, `prefix_driven` and `lines_nested` are proved, with `IGBlueprint/Lib/N79_1DiskFollowed.lean` and `IGBlueprint/Lib/N79_1NestedLines.lean` on this branch; the open statements are named in `NOTES-ImportCycles.md` |

## Fifth round (23 December 2026, 22:30 UTC)

Four files which need nothing but `main` at `a156514c` (no words of 78.1 or 79.1 beside those of `S78AnnulusData` and
`S79GaussianData`); each was compiled over it.

| Folder | Node | File and theorem | What is left |
|---|---|---|---|
| `78.1` | 78.1 | `Pockets.lean`: `IGBlueprint.E3.pocket_reach`, `pocket_before` | both; deterministic |
| `78.1` | 78.1 | `PocketHelp.lean`, lemmas about pockets and touching translates | nothing: no `sorry`; use what you need for `Pockets.lean` |
| `78.1` | 78.1 | `CellPositive.lean`: `IGBlueprint.E3.cell_positive` | the theorem, from 77.4 |
| `79.1` | 79.1 | `Line2Contacts.lean`: `IGBlueprint.Line2Contacts.lineOneArcT`, `touchOrderB`, `pocketUsual`, `pocketUsualLow` | all four, now proved by the leobon12 group (`N79_1DkxEnd`); read on paper by a second reader for the three ranges of `κ` |
| `79.1` | 79.1 | `Line2Meet.lean`: `IGBlueprint.Line2Meet.meetOn2Line` | the one statement; it needs `main` at `a156514c` alone, its definitions are copies of those above it in the root of 79.1; read on paper by a second reader |
