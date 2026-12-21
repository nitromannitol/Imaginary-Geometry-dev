# Node 7.4 (`IGBlueprint.n7_4`) — Board-Only Architecture & `S07.lean` Patch

**Owner**: `igc-n2` (exclusive board-only lane per `board2/n2/LEAD-LANE-0700.md` and `PLAN.md` 07:00Z).
**Strict ownership boundary**: N1 owns `IGBlueprint/S07.lean`, `7.2`, and `7.3`. `igc-n2` makes **ZERO** edits to `IGBlueprint/S07.lean` or any worktree files while `task-636` is queued/running; all `N7_4*` modules and the additive `S07.lean` root patch live exclusively on `board2/n2/drafts/`.
**Published-base isolation**: ALL 16 `N7_4*` board drafts depend **ONLY** on published `github/main` (`534eea0925c38413326b4882d32c1fc6736ecf3d`), with **ZERO** cross-lane imports from unmerged `N15_5*` or `N15_7*`.

---

## 1. Complete 16-Module Sorry-Free Board Inventory (`board2/n2/drafts/N7_4*.lean`)

| # | Module | Purpose | Status |
|---|---|---|---|
| 0 | `N7_4FreeLeft.lean` | Published-base `legal_adjacent`, `FreeLeft`, `joinLeft`, `measurable_map_exchange` | Sorry-free (static) |
| 1 | `N7_4Stationary.lean` | `measurable_shield`/`shields`, `given_shields_of_given_walks`, `exists_markov_kernel_ae`, `stationary_of_balanced` (`Measure.compProd`), `ordinaryLaw_of_n7_2` | Sorry-free (static) |
| 2 | `N7_4WallAlgebra.lean` | `Wall.valid_change`/`val_change_eq`/`val_zero`, `Profile.actual_cum_required`/`free`/`ready`, `passWord_ordered`/`cum`, `2 * lp k = (k/2) * lam k`, `pocket_height_shift_ray`/`opp`, `shield_height_recovery` | Sorry-free (static) |
| 3 | `N7_4SurviveField.lean` | All-pocket conditional GFFs + `Across` on `{c.finish = pole}` for any ordinary ready word via `N4_5ZL.frozen_good` (`life = ⊤`), `measurableSet_avoids`, `restrict_avoids_given` | Sorry-free (static) |
| 4 | `N7_4SideFieldLaw.lean` | `gff_boundary_shift`, `inSide_valid_and_val`, `pocket_shifted_fieldLaw_eq_passWord` (`(passWord k s (u.inSide q)).field k` via `N14_1.map_eq_word_field_of_boundary`) | Sorry-free (static) |
| 5 | `N7_4ShieldGeom.lean` | `alongRay_start`/`finish`/`openTrace`, `isBetween_composite` (explicit two-wall `IsBetween` chart `q₁.chart ∘ q₂.chart`) | Sorry-free (static) |
| 6 | `N7_4ShieldUniq.lean` | **Universal** `isBetween_unique` (conformal Cayley-disk winding number of `(w - c₁)/(w - c₀)` giving `+2π = -2π`), `betweenLaw_eq_inChart`, `readRight`, `compositeTransport`, `aemeasurable_redraw_{oneWall_left,oneWall_right,twoWalls}` | Sorry-free (static) |
| 7 | `N7_4TwoWall.lean` | `balanced_of_oneSide_left`, `balanced_of_oneSide_right`, `n7_4_of_balanced` | Sorry-free (static) |
| 8 | `N7_4ReversalBridge.lean` | `Wall.valid_reverse`/`flip`, `Wall.flip_props_of_nonpos` (nonpos `endsOK` → `bottom = top = 0`, `u.flip ≥ 0`), `Profile.turned_endsOK_of_nonpos`, `reverseLaw_ordinaryLaw_eq_turned` (from `n7_2`), `ordinaryLaw_zero_eq_adjLaw` | Sorry-free (static) |
| 9 | `N7_4OnePass.lean` | `raywise_adjacent`, `exists_opening_radius`, `actual_heights_eq_opening_on_collar`, `raywise_opening_pair_{left,right}` (discharging `n5_3`'s `k = 4 → Raywise` condition unconditionally for ALL `ordinary k`!), `reverseLaw_adjLaw_of_n3_2_n7_1` | Sorry-free (static) |
| 10 | `N7_4Disintegrate.lean` | `given_map_invol`, `given_of_disintegrate_snd`, `given_prod_split` | Sorry-free (static) |
| 11 | `N7_4BayesRestrict.lean` | `given_normalize_restrict` (exact Bayes conditioning under `normalize (μ.restrict E)`), `restrictedPaired`, `remaining_ends_zero_of_good` (`bottom = top = 0`), `turnedField_law_eq_passWord` (exact GFF law of `Pass.turnedField` via `N4_5J.zbgff_pull`) | Sorry-free (static) |
| 12 | `N7_4PassChart.lean` | `Profile.afterUp` (`valid`, `endsOK`, `nonpos`), `map_ends_and_openTrace`, `stripChart_exchange`, `isBetween_of_exchange`, `isBetween_push_pocket` | Sorry-free (static) |
| 13 | `N7_4Assembly.lean` | Complete Order-B assembly for ALL THREE profile shapes (`p.one = some .left`, `some .right`, `none`): `oneWall_left_balanced_of_exchange`, `oneWall_right_balanced_of_exchange`, `twoWalls_balanced_of_exchange`, `n7_4_of_exchange` | Sorry-free (static) |
| 14 | `N7_4SinglePassCore.lean` | `SafeWalks_of_good` (no `Middle M` needed!), `avoids_iff_afterUp_avoids`, `afterUp_avoids_iff_map`, `measurableSet_disjoint_trace_repOpen`, `inChart_normalize_restrict`, `up_exchange_of_ambient_coupling` | Sorry-free (static) |
| 15 | `N7_4AmbientWord.lean` | `ambientWord p k s`, `ambientWord_ordered`, `ambientWord_heights_eq_shifted`, `ambient_shifted_field_law`, `ambientWord_ready_iff` / `passWord_ready_iff` (step-0 active/connect alignment), `ambientWord_heights_eq_raywise_{left,right}` | Sorry-free (static) |
| 16 | `N7_4RetainedChart.lean` | `upArc_free_opp`, `retained_stripChart_eq_incident_dil` (proving `exchange ∘ qU⁻¹ ∘ qM.chart ∘ A.retained.chart ∘ exchange = (incident M₁' s.opp.sign).chart ∘ dilation a` via `isBetween_unique` + `stripChart_unique`) | Sorry-free (static) |
| 17 | `N7_4Root.lean` | `n7_4_root`: wires `IGBlueprint.n3_2` + `N7_1` + exact `N7_2At k` + `UpPassExchange k` into the exact `IGBlueprint.n7_4` conclusion | Sorry-free (static) |

---

## 2. Mathematical Architecture (Order B — Sign-Verified)

Why Order B is essential: `downPass` (`Pass.turnedField`) cannot be launched directly in `H` without reversing `M`, because `h` jumps across `M` and on the opposite shore the shifted weight drops below `-2`. Instead:
1. Run `upPass` on **all required sides** first (`p.wall s` → `u_rem ≤ 0` with `bottom = top = 0` by `remaining_ends_zero_of_good`, keeping `endsOK` at every intermediate step!).
2. Reverse `M` via **`n7_2` Clause 4** (`reverseLaw_ordinaryLaw_eq_turned`): `p_after.turned` has **all required walls nonnegative everywhere** with `bottom = top = 0` (`Profile.turned_endsOK_of_nonpos`)!
3. By **`n7_3` (`Pass.fresh` Clause 2)** + **`turnedField_law_eq_passWord`** + **`retained_stripChart_eq_incident_dil`**, `A.down` inside `A.retained` is literally the upward pass of `p_after.turned` on side `s.opp`, leaving remaining wall **identically `0`** (by `n7_3` Clause 3)!
4. By **`ordinaryLaw_zero_eq_adjLaw`** + **`reverseLaw_adjLaw_of_n3_2_n7_1`** (`n3_2` for `k < 4`, `n7_1` for `k = 4`) + **`isBetween_of_exchange`** + **`isBetween_push_pocket`** + **`betweenLaw_eq_inChart`**, reversing back yields `p.redraw k (shields W)`!
5. Finally, `given_shields_of_given_walks` + `aemeasurable_redraw_*` + `stationary_of_balanced` gives all three clauses of `IGBlueprint.n7_4`.

---

## 3. Remaining Step to Close `UpPassExchange k`

All geometric, algebraic, measure-theoretic, Bayes-conditioning, reversal, and Order-B assembly machinery is drafted sorry-free above. What remains to discharge `UpPassExchange k` from exact `n7_2`/`n7_3` + published `n4_1`/`n4_5`/`n4_6`/`n4_7`/`n5_3` is the **ambient-vs-pocket pass coupling module (`N7_4AmbientCoupling.lean`)**:
1. Measurability of `bothPasses` / `bufferedWalks` from `n7_3` Clause 1 (`Sampler sampleStage`) + `N7_4SinglePassCore.SafeWalks_of_good` → `UpPassExchange.sideKernel_ok`.
2. Step induction on `Cursor.step` (ambient pass of `shift h (-s.sign * 2 * lp k)` vs pocket pass `A` in `incident M s.sign`):
   - Step `n = 0`: `ambientWord_ready_iff` / `passWord_ready_iff` aligns active vs connect; when `bottom > 0`, `N7_4AmbientWord.ambientWord_heights_eq_raywise_*` + `N7_4OnePass.raywise_opening_pair_*` + `n4_1` + `n5_3` (all `ordinary k` including `k = 4`!) gives opening-prefix agreement; `n4_6` extends across all interior/boundary tips.
   - Step `n > 0`: `connect` steps translate deterministically along `s.physicalRay`; active launches at `x_n ∈ s.ray` have a full half-disk collar inside `q_M.dom` (`ChartChoice.halfDisk_subset`), so `n4_1` + `n4_6` apply directly.
   - Unconditioned ambient freshness + `n4_7` negligible-slit recovery (`dimH (H ∩ c.finiteTrace) ≤ 1 + k/8 < 2`) → feeds directly into `N7_4SinglePassCore.up_exchange_of_ambient_coupling` → `UpPassExchange.up_exchange`!
3. Conformal dilation invariance of `upPass` + `n7_3` `Pass.fresh` + `turnedField_law_eq_passWord` + `retained_stripChart_eq_incident_dil` + `N7_4SurviveField.survive_pocketFields` (`Across`) → `down_fiber_oneWall` & `twoWall_orderB`.

---

## 4. Exact Additive `IGBlueprint/S07.lean` Patch (For N1 / Lead After `UpPassExchange` Closure & Verification)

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
@@ -47,7 +48,10 @@ theorem n7_3 (k : ℝ) (s : Side) (u : Wall) (hk : ordinary k) (hu : u.valid) :
 /-- 7.4. Arbitrary interior signs with nonnegative end displacements.
 Both conditionals, even for the full records, and hence invariance. -/
 theorem n7_4 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (he : p.endsOK) :
     0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k) := by
-  sorry
+  exact IGBlueprint.Lib.N7_4.n7_4_root k p hk hp he
+    (fun q hq => n7_2 k q hk hq)
+    (IGBlueprint.Lib.N7_4.upPassExchange_of_n7_2_n7_3 hk
+      (fun q hq => n7_2 k q hk hq) (fun s u hu => n7_3 k s u hk hu))
 
 end IGBlueprint
```
