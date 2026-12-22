# Node 7.4: remaining work as cards (igc-c6, 22 Dec 2026)

Goal: `IGBlueprint.Lib.N7_4.n7_4_root` accepted with the standard axioms, then READY. Worktree `neon2/lean`, branch
`team/c6`, board `board2/c6`. The proof is n2's route; `better/7.4.tex` covers the same ground and is not shorter.
Frozen statements are not touched. 7.2 and 7.3 enter only as the hypotheses `N7_2At k`, `N7_3At k`.

## The proof in five lines
1. `n7_4_of_exchange` (Assembly, accepted) reduces 7.4 to `UpPassExchange k physRemaining`, plus 3.2 and 7.1.
2. SideKernel, DownFiber, TwoSideUp, TwoWallOrderB, OppFactor (accepted) reduce that to `UpExchangeOppPosAt k`.
3. That is an identity of two joint laws of (middle curve, upward arc). The ambient arc has the same joint law seen
   from both sides: `comparison1` (middle curve given the arc) and `comparison2` (arc given the middle curve).
4. Both compare a chordal curve read in a pocket field with one read in the ambient field: opening prefix
   (OpenTwoAngle, OpenInv), then continuation (`pocket_prefix_continue`, RandomLocality).
5. `comparison2` runs the ambient and the pocket cursor in parallel (StepCoupling, StepMatch).

## Modules and order (`IGBlueprint/Lib/N7_4<Name>.lean`)
RatPoly, PocketBank, PocketReader, AmbientGeom (01), AmbientTerminal (02) -> RandomLocality (03 to 07) -> SampleStage (08)
-> CurveTools (09) -> RootMarks (10) -> SideAvoid (11); PrefixTower (12), OpenGeom (13), OpenInv (15), PocketCursor (17),
PocketConj (18) need only 09 and 10 -> OpenTwoAngle (14) -> Compare1 (16); StepCoupling (19) -> StepMatch (20)
-> AmbientCoupling (21) -> Root, 7.3 merge, S07 patch (22).
The current state of each module is in the table at the end of `board2/c6/STATUS.md` and in the logs `board2/c6/dev/out/`.

The files 09 to 21 are the old `N7_4AmbientCoupling.lean` (9880 lines), cut by `split.py` on 22 Dec without any change of
the proofs; `private` was removed, five unused lemmas and the duplicate `translate_realPt` were dropped. The uncut file
is `board2/c6/drafts/N7_4AmbientCoupling.unsplit.lean`; n2's originals are on `team/n2-checkpoint-20261221`.
From RandomLocality three unused theorems were deleted (`exists_coupling_of_map_ac`, `disintegrate_given_condKernel`,
`opening_prefix_match_at_zero`).

## Work loop (from the worktree root, one lq ticket at a time)
- Check: `LQ_LOCAL=1 bash /mnt/bigfiles/lean-coord-suna/teams/bin/lq --cmd "$PWD" bash /mnt/bigfiles/lean-coord-suna/codex-takeover/ig-20261217/board2/c6/dev/dev2.sh A B -- C D`
  in the background. Groups run one after another, two modules at a time inside a group. A module takes 20 to 90 s.
  It writes an olean even with errors, so later modules can be checked before earlier ones are clean.
- Read errors: `python3 ../../board2/c6/dev/errs.py NAME -n 12 -g 7 -w 180 [-f line] [-t line]`. A thrown error hides
  the rest of its proof: expect new errors after each round. 0 errors and `sorries=0` in the DEV line means clean.
- Accept: `python3 ../../board2/c6/mkprobes.py NAMES`, then `accept.sh NAMES` through `lq --cmd` (ordinary `lake build`,
  then `#print axioms` for every theorem). Needed: lake rc=0, `== probes PASS`, asked = answered, nonstandard = 0.
- Gates before the commit: `/mnt/bigfiles/lean-coord-suna/teams/IG/tools/{check-frozen,leakcheck,dupcheck}.py "$PWD"`,
  `git diff --cached --check`.
- Commit only accepted modules: one plain sentence, no trailers. Push to `team/c6` (never main, never force), verify with
  `git ls-remote`, five lines in STATUS.md, one line to ig-general with `/home/nitro/astra-1219/igc/ig-send.sh`.
- Limits: MemAvailable at least 44 GiB before a ticket, 60 GiB free on /mnt/bigfiles, look at a build at most every 10 minutes,
  never change lq settings or other sessions' processes.

## Recurring errors in n2's drafts
- `hz.le` for `z ∈ H`: `le_of_lt (show (0:ℝ) < z.im from hz)`. `H` may mean `IGBlueprint.H` or `QuantumZipper.H`.
- Goals or hypotheses with `(fun …) z` or a `let`: `show`/`simp only []` before `rw`. `linarith`, `omega` and `rw` do not see
  through `set`/`let` values nor membership in `Ioo`.
- `Side.opp_opp` does not exist: `show s.opp.opp = s by cases s <;> rfl`.
- `ContinuousOn`/`ContinuousWithinAt`: there is no `.comp_continuousWithinAt` for `ContinuousOn`; use
  `ContinuousWithinAt.comp (t := …)` or `ContinuousAt.comp_continuousWithinAt (g := …) (f := …)`.
- `(measurable_X).comp …` against an expected type can time out: state the function in a `have` with its type, or
  prove a small general lemma first. Never write `(hmeas) hset` directly against a set-builder goal; bind it first.
- `Measure.map_map`, `Measure.restrict_apply`, `Measure.sum_apply` match syntactically: `show` the set as a preimage.
- `Measure.isProbabilityMeasure_map` → `(Measure.isProbabilityMeasure_map_iff haem).2 inferInstance`.
- Almost sure statements for a non-measurable property of `Z ω`: `ae_map_of_ae` (AmbientTerminal).
- `choose` does not work on `Nonempty`: use `(h …).some`.
- Pocket facts by projection: chart maps `H` into the domain `hq.2.2.2.2.1.1.1.1.2.2.1.1`, continuity on `closure half`
  `hq.2.2.2.2.1.1.1.2`, injectivity `hq.2.2.2.2.1.2`, the lift `hq.2.2.2.2.2.2.2.2.2.1`, argument 0 on the side ray
  `hq.2.2.2.2.2.2.2.2.2.2`. `N9_8.dom_subset hq : points q.dom ⊆ H ∩ …`.
- `fun -` and `with … -` are invalid patterns: use `_`. `∞` inside identifiers is a parse error.
- `endsOK p` → `p.endsOK`. `Profile.x` lemmas declared in `IGBlueprint.Lib.N7_4` need the prefix `_root_.IGBlueprint.`.
- A long proof whose first error is early hides everything: cut it into lemmas before repairing.

## Order of work recommended
Independent and small first, to publish early: 12, 05, 09, 10, 17. Then 03, 04, 06, 07 (RandomLocality), 08, 13, 15, 18, 11,
then 14, 19, 16, 20, 21, 22. The two risks are 16 and 20: long proofs whose real error count is not known yet.
