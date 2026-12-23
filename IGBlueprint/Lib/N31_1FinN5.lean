import IGBlueprint.Lib.N31_1FinN5Loc

/-!
# Node 31.1, piece N5: the exits in a proper window are the exits of the rays of a plane field

`exitTransfer`. One measurable map reads the stopped trace of a ray from the field in the disc of radius `5 s`, for the plane
and for a proper window (`ae_lg`, `ae_exit_local`). The pinned field of the window in this disc has a density with respect to
the pinned plane field (25.2), and almost every value of the latter is the value at a plane field in `Q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N28_2Fin
open IGBlueprint.Lib.N25_1Fin (Rg)

variable {k : ℝ} {F : WPField (sd k).r → PlaneRay}

/-- The exit of a lifted plane ray. -/
theorem exits_plane {e : PlaneRay} (hn : Nice e) (j : ℤ) {z o : ℂ} {R : ℝ} (h0 : z ∈ ball o R) :
    ∃ p, exitsAt ⊤ z (e.addIndex j).sequence o R p ∧ ExitOf (pos e z) o R p := by
  have h1 := exit_plane hn h0
  refine ⟨_, ?_, h1⟩
  obtain ⟨t, h2, h3, h4⟩ := h1
  have hat : ∀ s, Ray.atPoint ⊤ z (e.addIndex j).sequence s = pos e z s := fun s =>
    congrArg (· + z) (hn.posAt j z s)
  have hl : t ∈ N25_6Fin.Alive (around ⊤ z) (e.addIndex j).sequence := by rw [hn.alive]; trivial
  exact ⟨t, hl, (hat t).trans h2, h3, fun s hs => by rw [hat]; exact h4 s hs⟩

/-- The windows seen from the seed. -/
theorem windows {z o : ℂ} {s : ℝ} (hs : 0 < s) (hz : z ∈ ball o (2 * s)) :
    Pr (ballWin (o - z) (4 * s)) (ballWin (o - z) (5 * s)) := by
  have h4 : 0 < 4 * s := by linarith
  have h5 : 0 < 5 * s := by linarith
  have hc : ∀ R : ℝ, IsCompact (closure (ball (o - z) R)) := fun R => isBounded_ball.isCompact_closure
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [points_ball]
    refine mem_ball_sub.2 ?_
    rw [zero_add]
    exact ball_subset_ball (by linarith) hz
  · rw [points_ball]; exact (convex_ball _ _).isConnected (nonempty_ball.2 h4)
  · rw [points_ball]; exact (convex_ball _ _).isConnected (nonempty_ball.2 h5)
  · rw [points_ball]; exact hc _
  · rw [points_ball, points_ball]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  · rw [points_ball]; exact hc _

theorem ball_maps {z o : ℂ} {R : ℝ} : ∀ w ∈ points (ballWin (o - z) R), w + z ∈ points (ballWin o R) :=
  fun w hw => by rw [points_ball] at hw ⊢; exact mem_ball_sub.1 hw

theorem inside_around {U : Window} {z o : ℂ} {R s : ℝ} (hR : R < 6 * s) (h : insideCompactly (ballWin o (6 * s)) U) :
    insideCompactly (ballWin (o - z) R) (around U z) := by
  rw [insideCompactly, points_ball]
  refine ⟨isBounded_ball.isCompact_closure, fun w hw => N25_1Fin.mem_around.2 (h.2 (subset_closure ?_))⟩
  rw [points_ball]
  exact mem_ball_sub.1 (closedBall_subset_ball hR (closure_ball_subset_closedBall hw))

/-- The stopped trace of the plane ray is read from the field in the disc. -/
theorem ae_plane_read (hk : flowing k) (hG : PlaneGraph (sd k)) (hF : PlaneVersion (sd k) F) (θ : ℝ) {z o : ℂ}
    {s : ℝ} (hs : 0 < s) (hz : z ∈ ball o (2 * s)) :
    ∀ᵐ g ∂plaw (sd k), lg hk hG (ballWin (o - z) (4 * s)) (ballWin (o - z) (5 * s))
      (reduceField (sd k).r (moveField (ballWin (o - z) (5 * s)) z (θ * (sd k).σ)
        (restrictField (ballWin o (5 * s)) g))) = (ray F θ z g).exitPath (ballWin (o - z) (4 * s)) := by
  have h1 := ae_read (good hk) hF z (θ * (sd k).σ) (Q := fun x => lg hk hG (ballWin (o - z) (4 * s))
    (ballWin (o - z) (5 * s)) (x.2.part (ballWin (o - z) (5 * s))) = x.1.exitPath (ballWin (o - z) (4 * s)))
    (ae_lg hk hG (windows hs hz))
  filter_upwards [h1] with g hg
  rw [part_nf (N21_2.seed_r_pos (good hk)), move_restrict (maps_top z) ball_maps le_top le_top] at hg
  exact hg

/-- The stopped trace of the ray in a proper window is read from the field in the disc by the same map. -/
theorem ae_proper_read (hk : flowing k) (hG : PlaneGraph (sd k)) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {m : ℂ → ℝ} (hU : U ≠ ⊤) (h1 : Greenian U) (h2 : Harmonic (points U) m) (h3 : IsConnected (points U))
    (θ : ℝ) {z : ℂ} {h : Ω → Fld U} {γ : Ω → Ray} (hs : RaySample (.proper U m) (sd k) P z θ h γ)
    {o : ℂ} {s : ℝ} (hs0 : 0 < s) (hz : z ∈ ball o (2 * s)) (hos : insideCompactly (ballWin o (6 * s)) U) :
    ∀ᵐ x ∂P, Rg (sd k) (around U z) (γ x) ∧
      lg hk hG (ballWin (o - z) (4 * s)) (ballWin (o - z) (5 * s))
        (reduceField (sd k).r (moveField (ballWin (o - z) (5 * s)) z (θ * (sd k).σ)
          (restrictField (ballWin o (5 * s)) (h x)))) =
        (Ray.stop (around U z) (ballWin (o - z) (4 * s)) (γ x)).exitPath (ballWin (o - z) (4 * s)) := by
  obtain ⟨hzU, -, hs⟩ := hs
  have hs' : HasLawOn P (fun x => (γ x, moveField (around U z) z (θ * (sd k).σ) (h x)))
      (maximal (sd k) (around U z) fun w => m (w + z) + θ * (sd k).σ) :=
    Eq.mp (ite_eq_right (c := U = ⊤) hU) hs
  have hV := N30_2Around.properData_around (θ * (sd k).σ) h1 hU h3 h2 hzU
  have E := N25_1Fin.exitLaws_of N22_1Fin.n22_1_of (good hk) hV
  have hP := windows hs0 hz
  have h4 := inside_around (z := z) (show 4 * s < 6 * s by linarith) hos
  have h5 := inside_around (z := z) (show 5 * s < 6 * s by linarith) hos
  have h6 := N25_1Fin.law_stop E hs' ⟨hP.1, hP.2.1, h4⟩
  have h7 := ae_exit_local hk hG hV hP h5
  rw [← h6.2] at h7
  have hB : ballWin o (5 * s) ≤ U := by
    refine le_trans (b := ballWin o (6 * s)) ?_ (subset_closure.trans hos.2)
    show points _ ⊆ points _
    rw [points_ball, points_ball]
    exact ball_subset_ball (by linarith)
  filter_upwards [N25_1Fin.rg_proper E hs', ae_of_ae_map h6.1 h7] with x a1 a2
  refine ⟨a1, ?_⟩
  rw [← move_restrict around_maps ball_maps (subset_closure.trans h5.2) hB]
  exact a2

/-- **Piece N5 of node 31.1.** -/
theorem exitTransfer : ExitTransfer := by
  intro k hk hG F hF Ω _ P b θ z h γ hs o s hs0 hos Q hQ
  obtain ⟨-, hb, -, hh, hs⟩ := hs
  have hr := N21_2.seed_r_pos (good hk)
  have h24 : ∀ {w : ℂ}, w ∈ ball o (2 * s) → w ∈ ball o (4 * s) := fun hw =>
    ball_subset_ball (by linarith) hw
  rcases N25_1Fin.bg_cases hb with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨-, rfl⟩
  · set B := ballWin o (5 * s) with hBd
    have hne : (points B).Nonempty := by
      rw [points_ball]; exact nonempty_ball.2 (by linarith)
    have hBU : insideCompactly B U := by
      rw [insideCompactly, points_ball]
      refine ⟨isBounded_ball.isCompact_closure, fun w hw => hos.2 (subset_closure ?_)⟩
      rw [points_ball]
      exact closedBall_subset_ball (by linarith) (closure_ball_subset_closedBall hw)
    have hBU' : B ≤ U := subset_closure.trans hBU.2
    let G : Gauge := .turns (sd k).r
    have hGp : G.plane := hr
    have hpin : Measurable (G.pin : Fld B → Fld B) := N25_2Pin.measurable_pin hne hGp
    have hLp : Measurable (G.localize B : PlaneField → Fld B) :=
      hpin.comp (N2_3R.measurable_restrictField le_top)
    have hLu : Measurable (G.localize B : Fld U → Fld B) :=
      hpin.comp (N2_3R.measurable_restrictField hBU')
    -- the good plane fields
    have hQ' : ∀ᵐ g ∂plaw (sd k), g ∈ {g | g ∈ Q ∧ ∀ i, z i ∈ ball o (2 * s) →
        Nice (ray F θ (z i) g) ∧ lg hk hG (ballWin (o - z i) (4 * s)) (ballWin (o - z i) (5 * s))
          (reduceField (sd k).r (moveField (ballWin (o - z i) (5 * s)) (z i) (θ * (sd k).σ)
            (restrictField B g))) = (ray F θ (z i) g).exitPath (ballWin (o - z i) (4 * s))} := by
      refine hQ.and (ae_all_iff.2 fun i => ?_)
      by_cases hi : z i ∈ ball o (2 * s)
      · filter_upwards [ae_ray hk hF θ (z i), ae_plane_read hk hG hF θ hs0 hi] with g a1 a2 _
        exact ⟨a1, a2⟩
      · exact ae_of_all _ fun _ hi' => absurd hi' hi
    have := isProb_plaw (good hk)
    have i1 : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
    have i2 : StandardBorelSpace (Fld B) := LQGMetric.standardBorelSpace_distOn B
    have h4 := exists_loc_lift hLp hQ'
    have h5 : (gffLaw U m).map (G.localize B) ≪ (plaw (sd k)).map (G.localize B) := by
      have h6 := (N25_2.clause_one hGp h1 h2 hBU).1
      have h7 : (plaw (sd k)).map (G.localize B) = G.planeLaw B := by
        unfold plaw
        rw [N28_3.plane_background_law (good hk), Measure.map_map hLp (N21_2.measurable_rep hr)]
        rfl
      rw [h7]; exact h6
    have hh' : P.map h = gffLaw U m := hh.2.trans (ite_eq_right hU)
    have h8 := h5.ae_le h4
    rw [← hh'] at h8
    have h9 := ae_of_ae_map hh.1 (ae_of_ae_map hLu.aemeasurable h8)
    have h10 : ∀ᵐ x ∂P, ∀ i, z i ∈ ball o (2 * s) → _ := ae_all_iff.2 fun i => by
      by_cases hi : z i ∈ ball o (2 * s)
      · exact (ae_proper_read hk hG hU h1 h2 h3 θ (hs i) hs0 hi hos).mono fun _ a _ => a
      · exact ae_of_all _ fun _ hi' => absurd hi' hi
    filter_upwards [h9, h10] with x ⟨g, ⟨hg, hg1⟩, hg2⟩ hx
    refine ⟨g, hg, fun i hi => ?_⟩
    obtain ⟨a1, a2⟩ := hg1 i hi
    obtain ⟨a3, a4⟩ := hx i hi
    have a5 : G.pin (restrictField B g) = G.pin (restrictField B (h x)) := hg2
    refine ⟨_, exits_of_match a3 a1 (h24 hi) (inside_around (by linarith) hos) ?_, exit_plane a1 (h24 hi)⟩
    rw [← a4, ← a2, ← reduce_pin hne hr ball_maps, ← a5, reduce_pin hne hr ball_maps]
  · have hh' : P.map h = plaw (sd k) := hh.2
    have h1 : ∀ᵐ x ∂P, ∀ i, ∃ j : ℤ, γ x i = ((ray F θ (z i) (h x)).addIndex j).sequence :=
      ae_all_iff.2 fun i => sample_ray hk hF hh (hs i)
    have h2 : ∀ᵐ g ∂plaw (sd k), ∀ i, Nice (ray F θ (z i) g) := ae_all_iff.2 fun i => ae_ray hk hF θ (z i)
    rw [← hh'] at h2 hQ
    filter_upwards [h1, ae_of_ae_map hh.1 h2, ae_of_ae_map hh.1 hQ] with x a1 a2 a3
    refine ⟨h x, a3, fun i hi => ?_⟩
    obtain ⟨j, hj⟩ := a1 i
    rw [hj]
    exact exits_plane (a2 i) j (h24 hi)

end IGBlueprint.Lib.N31_1Fin
