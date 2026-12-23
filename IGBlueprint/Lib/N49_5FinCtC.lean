import IGBlueprint.Lib.N49_5FinCtB
import IGBlueprint.Lib.N49_5FinDefs
import IGBlueprint.Lib.N51_1FinTreCha
import IGBlueprint.Lib.N21_1DiskLog

/-!
# Node 49.5, `CutStep`: a cut passes through the chart of a time

`inv_low`: if the domain at the time `T` contains the ball of radius `c`, the inverse chart makes the size smaller by the factor `c` at most.
`cv_tail`: a cut in a window of the path after `T` is a cut of the whole path. `win_of`: a cut in time form is a cut of the lifted curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N23_1 (radialCoverInv_spec)
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)

variable {r r' : Radial} {δ η c : ℝ} {W : Angle} {T : ℝ≥0}

/-- **Schwarz for the chart** on a ball in the domain. -/
theorem inv_low (hW : Continuous W) (hc : 0 < c) (hb : Metric.ball (0:ℂ) c ⊆ radialDomain W T) {z : ℂ} (hz : ‖z‖ < 1) :
    c * ‖z‖ ≤ ‖radialInv W T z‖ := by
  have hW' := RadSew.contW hW T
  have hzD : z ∈ D := mem_ball_zero_iff.2 hz
  set y := radialInv W T z with hy
  rcases le_or_gt c ‖y‖ with h | h
  · exact (mul_le_of_le_one_right hc.le hz.le).trans h
  have hmap : DifferentiableOn ℂ (radialMap W T) (Metric.ball 0 c) := fun x hx =>
    (N21_1Pair.radialMap_deriv_inverse hW' (hb hx)).differentiableAt.differentiableWithinAt
  have h0 : radialMap W T 0 = 0 := RadGen.radialMap_zero hW'
  have hmaps : MapsTo (radialMap W T) (Metric.ball 0 c) (Metric.closedBall (radialMap W T 0) 1) := fun x hx => by
    rw [h0]
    obtain ⟨q, hq, e⟩ := (RadGen.bijOn_radialInv hW').surjOn (hb hx)
    rw [← e, (RadGen.invOn_radial hW').1 hq]
    exact Metric.ball_subset_closedBall hq
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hmap hmaps (mem_ball_zero_iff.2 h)
  rw [h0, dist_zero_right, dist_zero_right, hy, (RadGen.invOn_radial hW').1 hzD, div_mul_eq_mul_div, one_mul, le_div_iff₀ hc] at h2
  rwa [mul_comm] at h2

theorem inv_le (hW : Continuous W) {z : ℂ} (hz : ‖z‖ < 1) : ‖radialInv W T z‖ ≤ ‖z‖ := by
  refine (N20_1.norm_radialInv_le (RadSew.contW hW T) hz le_rfl).trans (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_))
  have h1 : 0 ≤ 1 - ‖z‖ := by linarith
  exact neg_nonpos.2 (by positivity)

/-- The size of a point under the lifted chart. -/
theorem ph_size (hA : AllGen W) {z : ℂ} (hz : 0 ≤ z.im) :
    Real.exp (-(ph W T z).im) = ‖radialInv W T (Complex.exp (Complex.I * (z + W T)))‖ := by
  rw [← (radialCoverInv_spec hA.cont (hA.gen0 T)).2.2.2.2.2.1 (z + W T) (by simpa using hz), N23_1Fin.norm_exp_I_mul]
  unfold ph; simp

theorem arg_size (z : ℂ) (x : ℝ) : ‖Complex.exp (Complex.I * (z + x))‖ = Real.exp (-z.im) := by
  rw [N23_1Fin.norm_exp_I_mul]; simp

/-- **A cut of the later path is a cut of the path.** -/
theorem cv_tail (hA : AllGen r.W) (hA' : AllGen r'.W) (hL : Later r r' T) (hc : 0 < c)
    (hb : Metric.ball (0:ℂ) c ⊆ radialDomain r.W T) (hη : η < 1) (h : Cv δ η r') : Cv (c * δ) η r := by
  obtain ⟨t, h1, h2, h3⟩ := h
  have him : ∀ u, t ≤ u → 0 < (lc r' u).im := fun u hu => by
    have h4 := (h2 u hu).trans_lt hη
    rw [Real.exp_lt_one_iff] at h4; linarith
  have hin : ∀ u, t ≤ u → wp (lc r' u) ∈ half := fun u hu => wp_half (him u hu)
  have hPh : ∀ z, Ph r.W T (wp z) = wp (ph r.W T z) := fun z => by unfold Ph; rw [ite_eq_right (wp_ne _), wc_wp]
  have hsz : ∀ u, t ≤ u → ‖Complex.exp (Complex.I * (lc r' u + r.W T))‖ < 1 := fun u hu => by
    rw [arg_size]; exact (h2 u hu).trans_lt hη
  refine ⟨T + t, fun s hs u hu e => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨u', rfl⟩ := exists_add_of_le ((self_le_add_right T t).trans hu.le)
    have hu' : t < u' := lt_of_add_lt_add_left hu
    rcases lt_or_ge s T with h4 | h4
    · refine half_free hA (T := T) (hin u' hu'.le) ?_
      rw [wc_wp, ← later hA hA' hL, ← e]
      exact ⟨s, h4.le, 0, by unfold lc; simp⟩
    · obtain ⟨s', rfl⟩ := exists_add_of_le h4
      rw [later hA hA' hL, later hA hA' hL] at e
      have h5 : wp (lc r' u') = wp (lc r' s') := Ph_inj hA (T := T) (subset_closure (hin u' hu'.le)) (wp_closure (lc_im hA' s'))
        (by rw [hPh, hPh, e]) fun _ => half_free hA (hin u' hu'.le)
      exact h1 s' (lt_of_add_lt_add_left hs) u' hu' (wp_inj h5).symm
  · obtain ⟨u', rfl⟩ := exists_add_of_le ((self_le_add_right T t).trans hu)
    have hu' : t ≤ u' := le_of_add_le_add_left hu
    rw [later hA hA' hL, ph_size hA (him u' hu').le]
    refine le_trans ?_ (h2 u' hu')
    rw [← arg_size (lc r' u') (r.W T)]
    exact inv_le hA.cont (hsz u' hu')
  · rw [later hA hA' hL, ph_size hA (him t le_rfl).le]
    refine le_trans ?_ (inv_low hA.cont hc hb (hsz t le_rfl))
    rw [arg_size]
    exact mul_le_mul_of_nonneg_left h3 hc.le

/-- **From the clock of the capacity to the curve.** -/
theorem win_of (hw : Whole r) (hA : AllGen r.W) (hη : η < 1) (h : Cv δ η r) : Win δ η (liftC r) := by
  obtain ⟨κ, k⟩ := exists_kap hw hA
  obtain ⟨t, h1, h2, h3⟩ := h
  have ht : 0 < t := by
    refine pos_iff_ne_zero.2 fun e => ?_
    have h4 := h2 t le_rfl
    rw [exp_lc hA, e] at h4
    have h5 : ‖r.tip 0‖ = 1 := by
      rw [← exp_lc hA]
      have : lc r 0 = 0 := by
        unfold lc; rw [N23_1.radialCoverTip_zero hA.cont (hA.gen0 0), sub_self]
      rw [this]; simp
    linarith
  have h0 : ∀ s, 0 ≤ κ s := fun s => by rw [← k.zero]; exact k.mono.monotone bot_le
  have hsw : ∀ z, siz (wp z) = Real.exp (-z.im) := fun z => by rw [wp_up, siz_up]; simp
  refine ⟨κ t, ⟨by rw [← k.zero]; exact k.mono ht, k.lt t⟩, ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    obtain ⟨s, rfl⟩ := k.surj x ⟨hx.1, hx.2.trans (k.lt t)⟩
    rcases hy.2.lt_or_eq with h4 | rfl
    · obtain ⟨u, rfl⟩ := k.surj y ⟨(h0 t).trans hy.1.le, h4⟩
      rw [k.run, k.run] at e
      exact h1 s (k.mono.lt_iff_lt.1 hx.2) u (k.mono.lt_iff_lt.1 hy.1) (wp_inj e).symm
    · rw [lift_end hA hw, k.run] at e; exact wp_ne _ e.symm
  · intro x hx
    rcases hx.2.lt_or_eq with h4 | rfl
    · obtain ⟨u, rfl⟩ := k.surj x ⟨(h0 t).trans hx.1, h4⟩
      rw [k.run, hsw]; exact h2 u (k.mono.le_iff_le.1 hx.1)
    · rw [lift_end hA hw, siz_zero]; exact (Real.exp_pos _).le.trans (h2 t le_rfl)
  · rw [k.run, hsw]; exact h3

end IGBlueprint.Lib.N49_5Fin
