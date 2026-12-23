# fore_followed, fore_edge: hand-over to group L (igx-s4, 23 Dec)
Root: QLinesRoot.lean (team/s4: tasks/79.1/). `fore_followed` and `fore_edge` are `sorry`; keep their words (res-w12 Inside.lean uses them).
PROVED over them: `fore_inside` (from fore_followed, via follows_inside_gen), `line_reference_second` (with fore_edge; force_tip = Lib/N79_1ForceTip).
`fore_data`: foreWord has the same strength and harmonic function as refWord; calibration C = refC p + p.d.
STATED ONLY: PathAC.lean `path_ac` (driver laws of two words are AC while all gaps stay delta away); its two tests compile.
PAPER ONLY: q-lines.md, last section. Its step (ii) with cm_gau / ae_shift as they stand is NOT enough (shift vanishes on K, not near it).
ig-max's route (~/ig-max/a/ig-79.1-fore-followed.md, a draft, not Lean-checked): n24_1 second part + n4_1 first part, replaces (i) and (ii).
ig-max's gap: for r < q*lam/2 the second line touches itself at interior points; "once merged, stays merged" needs its own piece.
Library: c1 `clause_of_rest`, `ae_charts` (N79_1FollowedTransfer), `measurable_clauseQ` (N79_1FollowedRestart), `ae_map_pair` (root);
cm_gau, ae_shift (N37_4FinGrpCam); shift_ac_stopped (N62_4ChartLawShift); followed words for one mark: followed_gap (sorry), disk_followed.
fore_edge: group L's follows_edge (leo/77-79-pieces) is for the first line only; it must be stated for side s (StayRepeatStep open there).
Committed root: aa9d88a29b95 (compiles; prefix_driven still sorry there). It imports Lib files of other lanes that are not on team/s4:
N79_1RayWindow, N79_2CutMaps, N79_2Cover, N79_2EdgeArg, N79_2DiskTurn, N79_2Glue, N79_2EdgeLimit, N79_2Collar, N79_1DriverGlue, N79_1GapMoves.
