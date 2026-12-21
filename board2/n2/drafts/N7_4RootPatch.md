# Node 7.4 (`IGBlueprint.n7_4`) — Complete 36-Module Board-Only Architecture & `S07.lean` Patch

**Owner**: `igc-n2` (exclusive board-only lane per `board2/n2/LEAD-LANE-0700.md` and `PLAN.md` 07:00Z).
**Strict ownership boundary**: N1 owns `IGBlueprint/S07.lean`, `7.2`, and `7.3`. `igc-n2` makes **ZERO** edits to `IGBlueprint/S07.lean`; all 36 `N7_4*` modules, probes, `run-n7_4-permod.sh`, and the additive `S07.lean` root patch live on `board2/n2/` until promoted to `IGBlueprint/Lib/` (after `15.5` and `15.7` verification).
**Published-base isolation**: ALL 36 `N7_4*` board drafts depend **ONLY** on published `github/main` (`534eea0925c38413326b4882d32c1fc6736ecf3d`) + exact frozen `N7_2At k` and `N7_3At k`, with **ZERO** cross-lane imports from unmerged `N15_5*` or `N15_7*` and **ZERO** `sorry`s.

---

## 1. Complete 36-Module Board Inventory (`board2/n2/drafts/N7_4*.lean`)

1. `N7_4FreeLeft.lean` — published-base `legal_adjacent`, `FreeLeft`, `joinLeft`, `measurable_map_exchange`
2. `N7_4Stationary.lean` — `measurable_shield`/`shields`, `stationary_of_balanced`, `ordinaryLaw_of_n7_2`
3. `N7_4WallAlgebra.lean` — wall/height-shift algebra (`±2 lp k`, shield height recovery to `avoid k`)
4. `N7_4SurviveField.lean` — all-pocket conditional GFFs + `Across` on `{c.finish = pole}`, `restrict_avoids_given`
5. `N7_4SideFieldLaw.lean` — `pocket_shifted_fieldLaw_eq_passWord`
6. `N7_4ShieldGeom.lean` — `alongRay_*`, `isBetween_composite`
7. `N7_4ShieldUniq.lean` — universal conformal Cayley-disk winding-number `isBetween_unique`, `betweenLaw_eq_inChart`, `aemeasurable_redraw_*`
8. `N7_4TwoWall.lean` — `balanced_of_oneSide_{left,right}`, `n7_4_of_balanced`
9. `N7_4ReversalBridge.lean` — `Wall.flip_props_of_nonpos`, `reverseLaw_ordinaryLaw_eq_turned`, `ordinaryLaw_zero_eq_adjLaw`
10. `N7_4OnePass.lean` — Raywise opening collar for `n5_3` at ALL `ordinary k` (including `k = 4`), `reverseLaw_adjLaw_of_n3_2_n7_1`
11. `N7_4Disintegrate.lean` — `given_map_invol`, `given_of_disintegrate_snd`, `given_prod_split`
12. `N7_4BayesRestrict.lean` — `given_normalize_restrict`, `restrictedPaired`, `remaining_ends_zero_of_good`, `turnedField_law_eq_passWord`
13. `N7_4PassChart.lean` — `Profile.afterUp`, `stripChart_exchange`, `isBetween_of_exchange`, `isBetween_push_pocket`
14. `N7_4Assembly.lean` — complete Order-B assembly for all three profile shapes (`n7_4_of_exchange`)
15. `N7_4SinglePassCore.lean` — `SafeWalks_of_good`, `afterUp_avoids_iff_map`, `inChart_normalize_restrict`, `up_exchange_of_ambient_coupling`
16. `N7_4AmbientWord.lean` — `ambientWord p k s`, `ambient_shifted_field_law`, `ambientWord_ready_iff`
17. `N7_4RetainedChart.lean` — `upArc_free_opp`, `retained_stripChart_eq_incident_dil`
18. `N7_4PassMeasurable.lean` — Borel measurability of `Wall.inSide`, `aemeasurable_kernel_map_prod`
19. `N7_4DilationInvariance.lean` — `Wall.dil`, `fieldDil`, `passWord_field_dil`
20. `N7_4CursorDilation.lean` — step-by-step dilation equivariance of `Cursor.step`
21. `N7_4PassDilLaw.lean` — conformal dilation invariance of `upPass` law
22. `N7_4RemainingBridge.lean` — `physRemaining` / `physDescribes` exact identification
23. `N7_4PassCode.lean` — Borel `CursorCode`, `stepCode`, `cursorCodeN`, `upArcCode`, `upArcCode_eq_of_fresh`
24. `N7_4WallCode.lean` — Borel `inSideCode`, `upWalkCode`, `upWalkCode_eq`, `downWalkCode`
25. `N7_4SideKernel.lean` — complete discharge of `UpPassExchange.sideKernel_ok` (`sideKernel_ok_of_n7_2_n7_3`)
26. `N7_4DownFiber.lean` — complete discharge of `UpPassExchange.down_fiber_oneWall` (`down_fiber_oneWall_of_n7_2_n7_3`)
27. `N7_4TwoSideUp.lean` — two-wall upward pass factorization and retained-chart conjugacy
28. `N7_4TwoWallOrderB.lean` — complete discharge of `UpPassExchange.twoWall_orderB` (`twoWall_orderB_of_up_exchange`)
29. `N7_4OppFactor.lean` — exact Bayes reweighting `UpExchangeOppPosAt k → UpExchangeAt k` (`upExchange_of_oppPos`)
30. `N7_4ActiveFresh.lean` — active step Markov freshness and stage-code correspondence
31. `N7_4AmbientFresh.lean` — `ambCodeN`, `ambHistCode`, `ambArcCode`, `stepCode_one_fresh`, `ambStep_fresh`, `ambGoodStep`, `ambCursor_terminates`
32. `N7_4AmbientGeom.lean` — `AmbGeom` conformal/height invariant and `ambCursor_terminal_geom`
33. `N7_4AmbientTerminal.lean` — `exists_measurable_inPocket`, `ambient_terminal_pocket_fresh`
34. `N7_4RandomLocality.lean` — `pocket_prefix_continue` (generalized for both `sd = s.opp` and `sd = s`), `exists_intermediate_chart_launch`
35. `N7_4AmbientCoupling.lean` — `reword_cum_at_newRecord`, `finite_life_endpoint_on_side`, `ae_avoid_open_reading_ge`, `exists_measurable_factor_of_ae_det`, `ae_of_tower_disintegrate`, `opening_two_angle_trace_sub`, `opening_prefix_match_at_zero_inv`, `comparison1`, `comparison2`, `upExchangeOppPos_of_n7_2_n7_3`, and **`upPassExchange_of_n7_2_n7_3 : UpPassExchange k physRemaining`**
36. `N7_4Root.lean` — `n7_4_root` taking ONLY exact `N7_2At k` and `N7_3At k`

---

## 2. Exact Additive `IGBlueprint/S07.lean` Patch (For N1 / Lead After Verification)

```diff
--- a/IGBlueprint/S07.lean
+++ b/IGBlueprint/S07.lean
@@ -2,6 +2,7 @@ import IGBlueprint.Updates
 import IGBlueprint.S03
 import IGBlueprint.Lib.N7_1
 import IGBlueprint.Lib.N7_1Core
+import IGBlueprint.Lib.N7_4Root
 
 set_option autoImplicit false
 noncomputable section
@@ -47,7 +48,8 @@ theorem n7_3 (k : ℝ) (s : Side) (u : Wall) (hk : ordinary k) (hu : u.valid) :
 /-- 7.4. Arbitrary interior signs with nonnegative end displacements.
 Both conditionals, even for the full records, and hence invariance. -/
 theorem n7_4 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (he : p.endsOK) :
     0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k) := by
-  sorry
+  exact IGBlueprint.Lib.N7_4.n7_4_root k p hk hp he
+    (fun q hq => n7_2 k q hk hq) (fun s u hu => n7_3 k s u hk hu)
 
 end IGBlueprint
```
