import IGBlueprint.Lib.N31_2FinDefs
import IGBlueprint.Lib.N31_1FinN5
import IGBlueprint.Lib.N28_2FinFam

/-!
# Node 31.2, step 3: the ray in a proper domain is a plane ray up to each level

`copyStep`. For every level `n` one measurable map reads the ray up to the exit from the level `n` from the field in the level
`n + 1`, in the plane and in the domain. By 25.2 the pinned field of the domain in the level `n + 1` is the pinned field of a
plane field `g` in the given set of full measure (`exists_lift`). The dyadic rays near the disc, up to their exits, are read from
the field in the disc of radius `5 s`, which is the same, up to the period, for all these plane fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N31_1Fin
open IGBlueprint.Lib.N28_2Fin hiding points_ball
open IGBlueprint.Lib.N25_1Fin (Rg)
open IGBlueprint.Lib.N25_6Fin (posAt)

/-- Equal stopped traces: equal exit times and equal positions before. -/
theorem eq_of_exitPath {V : Window} {e e' : PlaneRay} (h : e.geometricTo (e.exitTime V))
    (h' : e'.geometricTo (e'.exitTime V)) (he : e.exitPath V = e'.exitPath V) :
    e.exitTime V = e'.exitTime V ∧ ∀ s ≤ e.exitTime V, e.η s = e'.η s :=
  ⟨le_antisymm (N26_1Fin.match_time h h' he le_rfl).1 (N26_1Fin.match_time h' h he.symm le_rfl).1,
    fun _ hs => (N26_1Fin.match_time h h' he hs).2⟩

section Field

variable {U B O D : Window} {z : ℂ} {c r : ℝ}

/-- The field seen from `z` in a small window is read from the pinned field in a larger window. -/
theorem read_pin (hr : 0 < r) (hD : ∀ w ∈ points D, w + z ∈ points B) (hB : (points B).Nonempty) (hBO : B ≤ O)
    (hO : O ≤ U) (h : Fld U) : reduceField r (moveField D z c (restrictField B h)) =
      reduceField r (moveField D z c ((Gauge.turns r).pin (restrictField O h))) := by
  have hDO : ∀ w ∈ points D, w + z ∈ points O := fun w hw => hBO (hD w hw)
  rw [reduce_pin (hB.mono hBO) hr hDO, ← move_restrict (fun w hw => hO (hDO w hw)) hD le_rfl (hBO.trans hO) h,
    ← move_restrict (fun w hw => hO (hDO w hw)) hDO le_rfl hO h]

end Field

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

theorem pr_level {U : Window} (hE : Exhausts U (exhauster U)) (n : ℕ) : Pr (exhauster U n) (exhauster U (n + 1)) :=
  ⟨(hE.1 n).1.1, (hE.1 n).1.2.1, (hE.1 (n + 1)).1.2.1, (hE.1 n).2, (hE.1 (n + 1)).1.2.2.1⟩

/-- The main ray of the plane up to the exit from `V`, read from the field in `O`. -/
theorem ae_main_plane (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) {V O : Window} (h : Pr V O) :
    ∀ᵐ g ∂plaw (sd k), lg hk hG V O (reduceField (sd k).r (moveField O 0 (0 * (sd k).σ) (restrictField O g))) =
      (ray F 0 0 g).exitPath V := by
  have h1 := ae_read (good hk) hF 0 (0 * (sd k).σ) (Q := fun x => lg hk hG V O (x.2.part O) = x.1.exitPath V)
    (ae_lg hk hG h)
  filter_upwards [h1] with g hg
  rw [part_nf (N21_2.seed_r_pos (good hk)), move_restrict (maps_top 0) (fun w hw => by rwa [add_zero]) le_top le_top] at hg
  exact hg

/-- A field does not change when it is moved by zero. -/
theorem move_zero {O : Window} (h : Fld O) (r : ℝ) : moveField O 0 (0 * r) h = h := by
  have hO : ∀ w ∈ points O, w + 0 ∈ points O := fun w hw => by rwa [add_zero]
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply hO, zero_mul, zero_mul, add_zero]
  congr 1
  ext v
  rw [bk_apply, sub_zero]

/-- **Step 3 of node 31.2.** -/
theorem copyStep : CopyStep := by
  intro k hk hG F hF U m hU o s hs hos Q hQ
  have hr := N21_2.seed_r_pos (good hk)
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hU
  set V : ℕ → Window := exhauster U with hVd
  set B := ballWin o (5 * s) with hBd
  have hBne : (points B).Nonempty := by rw [points_ball]; exact nonempty_ball.2 (by linarith)
  let G : Gauge := .turns (sd k).r
  have hGp : G.plane := hr
  have h24 : ∀ {w : ℂ}, w ∈ ball o (2 * s) → w ∈ ball o (4 * s) := fun hw => ball_subset_ball (by linarith) hw
  -- the good plane fields
  let S : Set PlaneField := {g | g ∈ Q ∧ Nice (ray F 0 0 g) ∧
      (∀ n, lg hk hG (V n) (V (n + 1)) (reduceField (sd k).r (moveField (V (n + 1)) 0 (0 * (sd k).σ)
        (restrictField (V (n + 1)) g))) = (ray F 0 0 g).exitPath (V n)) ∧
      ∀ w ∈ dy, w ∈ ball o (2 * s) → Nice (ray F 0 w g) ∧
        lg hk hG (ballWin (o - w) (4 * s)) (ballWin (o - w) (5 * s)) (reduceField (sd k).r
          (moveField (ballWin (o - w) (5 * s)) w (0 * (sd k).σ) (restrictField B g))) =
            (ray F 0 w g).exitPath (ballWin (o - w) (4 * s))}
  have hQ' : ∀ᵐ g ∂plaw (sd k), g ∈ S := by
    have hdy : dy.Countable := by
      have : dy ⊆ range fun p : ℕ × ℤ × ℤ => ((p.2.1 : ℂ) + p.2.2 * Complex.I) / 2 ^ p.1 := by
        rintro z ⟨-, j, a, b, h⟩; exact ⟨(j, a, b), h.symm⟩
      exact (countable_range _).mono this
    refine hQ.and ((ae_ray hk hF 0 0).and ((ae_all_iff.2 fun n => ae_main_plane hk hG hF (pr_level E.ex n)).and
      ((ae_ball_iff hdy).2 fun w _ => ?_)))
    by_cases hw : w ∈ ball o (2 * s)
    · filter_upwards [ae_ray hk hF 0 w, ae_plane_read hk hG hF 0 hs hw] with g a1 a2 _
      exact ⟨a1, a2⟩
    · exact ae_of_all _ fun _ h => absurd h hw
  -- at each level the pinned field is the pinned field of a good plane field
  have := isProb_plaw (good hk)
  have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hlift : ∀ᵐ x ∂maximal (sd k) U m, ∀ n, ∃ g ∈ S, G.localize (V n) g = G.localize (V n) x.2 := by
    refine ae_all_iff.2 fun n => ?_
    have i2 : StandardBorelSpace (Fld (V n)) := LQGMetric.standardBorelSpace_distOn (V n)
    have hVn := (E.ex.1 n).1
    have hVU : V n ≤ U := subset_closure.trans hVn.2.2.2
    have hpin : Measurable (G.pin : Fld (V n) → Fld (V n)) := N25_2Pin.measurable_pin ⟨0, hVn.1⟩ hGp
    have hLp : Measurable (G.localize (V n) : PlaneField → Fld (V n)) :=
      hpin.comp (N2_3R.measurable_restrictField le_top)
    have hLu : Measurable (G.localize (V n) : Fld U → Fld (V n)) :=
      hpin.comp (N2_3R.measurable_restrictField hVU)
    have h5 : (gffLaw U m).map (G.localize (V n)) ≪ (plaw (sd k)).map (G.localize (V n)) := by
      have h6 := (N25_2.clause_one hGp hU.1 hU.2.2.2.2 hVn.2.2).1
      have h7 : (plaw (sd k)).map (G.localize (V n)) = G.planeLaw (V n) := by
        unfold plaw
        rw [N28_3.plane_background_law (good hk), Measure.map_map hLp (N21_2.measurable_rep hr)]
        rfl
      rw [h7]; exact h6
    have h8 := h5.ae_le (exists_loc_lift hLp hQ')
    rw [← N28_2Fin.maximal_snd E] at h8
    exact ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map hLu.aemeasurable h8)
  -- the ray in the domain is read by the same maps
  have hread : ∀ᵐ x ∂maximal (sd k) U m, ∀ n, lg hk hG (V n) (V (n + 1))
      (reduceField (sd k).r (restrictField (V (n + 1)) x.2)) = (x.1 n).exitPath (V n) := by
    refine ae_all_iff.2 fun n => ?_
    have h7 := ae_exit_local hk hG hU (pr_level E.ex n) (E.ex.1 (n + 1)).1.2.2
    rw [← (E.max.2.2 n).2] at h7
    exact ae_of_ae_map (E.max.2.2 n).1 h7
  have hrg := N25_1Fin.rg_proper (P := maximal (sd k) U m) (γ := Prod.fst) (X := Prod.snd) E
    ⟨aemeasurable_id, Measure.map_id⟩
  obtain ⟨n₀, hn₀⟩ := N25_1Fin.exists_level E.ex hos
  have hBV : ∀ n, n₀ ≤ n → B ≤ V n := fun n hn => by
    refine le_trans (b := ballWin o (6 * s)) ?_ (subset_closure.trans (hn₀.trans (N22_1Fin.exhausts_mono E.ex hn)))
    show points _ ⊆ points _
    rw [points_ball, points_ball]
    exact ball_subset_ball (by linarith)
  have hVU : ∀ n, V n ≤ U := fun n => subset_closure.trans (E.ex.1 n).1.2.2.2
  filter_upwards [hlift, hread, hrg] with x h1 h2 h3
  choose g hg hgx using h1
  have hw := walks_of_rg h3
  refine ⟨g n₀, (hg n₀).1, fun n => ?_⟩
  set N := max n n₀ with hNd
  have hN : n ≤ N := le_max_left _ _
  have hN' : n₀ ≤ N := le_max_right _ _
  obtain ⟨hgQ, hnice, hmain, hside⟩ := hg (N + 1)
  refine ⟨g (N + 1), hgQ, fun t ht => ?_, fun w hwb => ?_⟩
  · have e1 : reduceField (sd k).r (moveField (V (N + 1)) 0 (0 * (sd k).σ) (restrictField (V (N + 1)) (g (N + 1)))) =
        reduceField (sd k).r (restrictField (V (N + 1)) x.2) := by
      have hne : (points (V (N + 1))).Nonempty := ⟨0, (E.ex.1 _).1.1⟩
      have hz : ∀ v ∈ points (V (N + 1)), v + 0 ∈ points (V (N + 1)) := fun v hv => by rwa [add_zero]
      have e2 := hgx (N + 1)
      change G.pin (restrictField (V (N + 1)) (g (N + 1))) = G.pin (restrictField (V (N + 1)) x.2) at e2
      rw [← reduce_pin hne hr hz, e2, reduce_pin hne hr hz, move_zero]
    have e3 : (x.1 N).exitPath (V N) = (ray F 0 0 (g (N + 1))).exitPath (V N) := by
      rw [← h2 N, ← hmain N, e1]
    have e4 := eq_of_exitPath (h3.adm N).2.1.1 (hnice.full.can.2 _).1 e3
    have ht' : t ≤ Ray.endTime U x.1 N := ht.trans (hw.past hN).1
    rw [(hw.read ht').2, e4.2 t ht']
    exact (add_zero _).symm
  · obtain ⟨a1, a2⟩ := hside w hwb.1 hwb.2
    obtain ⟨-, -, -, hside₀⟩ := hg n₀
    obtain ⟨a3, a4⟩ := hside₀ w hwb.1 hwb.2
    have rd : ∀ n (hn : n₀ ≤ n), reduceField (sd k).r (moveField (ballWin (o - w) (5 * s)) w (0 * (sd k).σ)
        (restrictField B (g n))) = reduceField (sd k).r (moveField (ballWin (o - w) (5 * s)) w (0 * (sd k).σ)
        (restrictField B x.2)) := fun n hn => by
      rw [read_pin hr ball_maps hBne (hBV n hn) le_top, read_pin hr ball_maps hBne (hBV n hn) (hVU n)]
      exact congrArg (fun T => reduceField (sd k).r (moveField _ w (0 * (sd k).σ) T)) (hgx n)
    have e3 : (ray F 0 w (g (N + 1))).exitPath (ballWin (o - w) (4 * s)) =
        (ray F 0 w (g n₀)).exitPath (ballWin (o - w) (4 * s)) := by
      rw [← a2, ← a4, rd _ (hN'.trans N.le_succ), rd _ le_rfl]
    have e4 := eq_of_exitPath (a1.full.can.2 _).1 (a3.full.can.2 _).1 e3
    have h0 : (0 : ℂ) ∈ points (ballWin (o - w) (4 * s)) := by
      rw [points_ball]; exact mem_ball_sub.2 (by rw [zero_add]; exact h24 hwb.2)
    have hc : IsCompact (closure (points (ballWin (o - w) (4 * s)))) := by
      rw [points_ball]; exact isBounded_ball.isCompact_closure
    obtain ⟨b1, b2⟩ := exit_dist a1.cont (a1.full.lv _ h0 hc)
    exact ⟨_, b1, b2, fun t ht => congrArg (· + w) (e4.2 t ht)⟩

end IGBlueprint.Lib.N31_2Fin
