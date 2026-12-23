# 78.1, open pieces of the lifts of the crossing (23 Dec 2026, 17:10 UTC)

Statements: `Cuts.lean`, namespace `IGBlueprint.E3`: `first_lift_ae`, `second_exists_ae`,
`order_of_lifts`. Everything else there is proved from them (`lifts_ae`, `second_lift_ae`, `cuts_of_pieces`, `cuts_E4`).
Paper: IG.tex lem:singlestub, l.33739-33870.

## Proved (branch `team/s1`, commit b62fe358f29c952dd0f692d99f584f956c00a2f8; IGBlueprint/Lib/N78_*)
- `cut_map` (N78_CutMap): the ring map of the cut; `depth` (N78_RingDepth): modulus of small stubs.
- `capTime_lt_outerAt` (N78_Ends): the cut is before the exit. `tip_facts`, `run_capTime` (N78_TipFacts).
- `lift_closed` (N78_RingLift): a path from the stub side to the outer edge lifts continuously to the closed strip,
  given (hd) dense free times and (hLC) local connectedness of the free part.
- `first_access` (N78_FirstAccess): exactly hd and hLC for path 1, from `Cuts a.pos`, `a.lifts x.1`, `stubGeometry`.
- Under it: `dense_free` (N78_FreeTimes), `free_loc` (N78_SideFree), `down_loc`/`up_loc` (N78_SideLoc),
  `line_loc`/`stub_loc` (N78_PlaneAccess; the side is chosen by `N77_2Fin.Cuts.order`), `coord_eta`.
- Toward the strip facts: N78_CrossPath (`Lifted`, `crossing_of_lifts`), N78_CrossLift (`sphere_arc`,
  `tendsto_cluster`, `circle_out`), N78_StubHull, N78_Access (`closed_lift`).
- `Cuts a.pos`, `Cuts b.pos` from `orderedLifts`: `N77_2Fin.cuts_of_ordered`.

## Not proved
1. `first_lift_ae`: assemble `Lifted (turn I n) false x.1` from `lift_closed` + `first_access`: the ring data of the
   cut (`cut_map` with `chartSet`), t1 = firstTime of the stub tip, t2 = exit time, the turn n from `beta 0`, then the
   fields `inj` (global log of `logPoint` on the open strip; double points), `off`, `tail`, `lands` (DecorGood), and
   the clause that beta1 does not return to the inner segment below the mark.
2. `second_exists_ae`: the same for x.2 from the access at the seed. Free times of x.2: off the stub of x.1 by
   `N77_2Fin.shared_of_sub` (no common arc). Local connectedness: as `line_loc` with the old branches of the OTHER
   line (old branches on both sides of a later point of q would include the two adjacent ones; paper, after the proof).
3. `order_of_lifts`: deterministic topology, not started.

## Compile
The `N78_*` modules named above are on `team/s1`; those that use `AnnularCut` or `Lifted` need the words of block Q, which that branch does not have in the tree. Merge it into this branch to use them.
