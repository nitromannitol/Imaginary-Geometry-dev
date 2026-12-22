import IGBlueprint.Lib.N27_4LandingAngle
import IGBlueprint.Lib.N4_2Reflect
import IGBlueprint.Lib.N6_4FieldMob

/-!
# Node 27.4: the bearing seen from a tip, normalized at infinity

Outside a slit the direction from its tip `p` has a continuous argument. Far away it equals
`farBearing p z`, the principal argument of `z` plus a small correction.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-- The argument of `z - p` near infinity: the argument of `z` and that of `1 - p / z`. -/
def farBearing (p z : ℂ) : ℝ := z.arg + (1 - p / z).arg

theorem far_ratio {p z : ℂ} (h : 2 * ‖p‖ < ‖z‖) : ‖(1 - p / z) - 1‖ ≤ 1 / 2 := by
  have hz : 0 < ‖z‖ := by linarith [norm_nonneg p]
  rw [show (1 - p / z) - 1 = -(p / z) by ring, norm_neg, norm_div, div_le_iff₀ hz]
  linarith

theorem far_ne_zero {p z : ℂ} (h : 2 * ‖p‖ < ‖z‖) : z ≠ 0 := by
  rintro rfl
  rw [norm_zero] at h
  linarith [norm_nonneg p]

theorem argOf_farBearing {p z : ℂ} (h : 2 * ‖p‖ < ‖z‖) : ArgOf (farBearing p z) (z - p) := by
  have hz := far_ne_zero h
  have h1 := N6_4.argOf_arg hz
  have hre := (N27_4LandingAngle.abs_arg_le_half (far_ratio h)).1
  have h2 := N6_4.argOf_arg (z := 1 - p / z) fun h0 => by
    rw [h0, Complex.zero_re] at hre
    exact lt_irrefl _ hre
  have h3 := N29_1.argOf_product h1 h2
  have h4 : z * (1 - p / z) = z - p := by field_simp
  rw [h4] at h3
  exact h3

theorem mem_slitPlane_of_mem_H {z : ℂ} (hz : z ∈ H) : z ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt (show 0 < z.im from hz)))

theorem continuousOn_farBearing {p : ℂ} {R : ℝ} (hp : 2 * ‖p‖ < R) :
    ContinuousOn (farBearing p) {z | z ∈ H ∧ R < ‖z‖} := by
  rintro z ⟨hz, hr⟩
  have h := hp.trans hr
  have h1 : ContinuousAt Complex.arg z := Complex.continuousAt_arg (mem_slitPlane_of_mem_H hz)
  have h2 : ContinuousAt (fun z : ℂ => 1 - p / z) z :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id (far_ne_zero h))
  have h3 : ContinuousAt (fun z : ℂ => (1 - p / z).arg) z :=
    ContinuousAt.comp (f := fun z : ℂ => 1 - p / z) (g := Complex.arg) (x := z)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2
        (Or.inl (N27_4LandingAngle.abs_arg_le_half (far_ratio h)).1))) h2
  exact (h1.add h3).continuousWithinAt

theorem isPreconnected_far {R : ℝ} (hR : 0 < R) : IsPreconnected {z : ℂ | z ∈ H ∧ R < ‖z‖} := by
  have him : ∀ z : ℂ, z ∈ H → -z⁻¹ ∈ H := fun z hz => by
    have h1 : 0 < z.im := hz
    have h0 : z ≠ 0 := fun h => by rw [h] at h1; simp at h1
    show 0 < (-z⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos h1 (Complex.normSq_pos.2 h0)
  have hne : ∀ z : ℂ, z ∈ H → z ≠ 0 := fun z hz h => by
    have h1 : 0 < z.im := hz
    rw [h] at h1
    simp at h1
  have himg : (fun z : ℂ => -z⁻¹) '' (H ∩ Metric.ball 0 R⁻¹) = {z : ℂ | z ∈ H ∧ R < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨u, ⟨hu, hb⟩, rfl⟩
      refine ⟨him u hu, ?_⟩
      rw [norm_neg, norm_inv]
      exact (lt_inv_comm₀ hR (norm_pos_iff.2 (hne u hu))).2 (mem_ball_zero_iff.1 hb)
    · rintro ⟨hz, hr⟩
      refine ⟨-z⁻¹, ⟨him z hz, ?_⟩, by simp⟩
      rw [mem_ball_zero_iff, norm_neg, norm_inv]
      exact (inv_lt_inv₀ (hR.trans hr) hR).2 hr
  rw [← himg]
  have hv : Convex ℝ H := convex_halfSpace_im_gt 0
  refine (hv.inter (convex_ball 0 R⁻¹)).isPreconnected.image _ ?_
  exact (continuousOn_id.inv₀ fun z hz => hne z hz.1).neg

theorem slit_bearing {D : Set ℂ} {R : ℝ} {p : ℂ} {F G : ℂ → ℂ}
    (hR : 0 < R) (hp : 2 * ‖p‖ < R) (hpD : p ∉ D)
    (hex : {z ∈ H | R < ‖z‖} ⊆ D)
    (hc : ContinuousOn F H) (hm : MapsTo F H D)
    (hg : ContinuousOn G D) (hgm : MapsTo G D H) (hfg : ∀ z ∈ D, F (G z) = z) :
    ∃ a : ℂ → ℝ, ContinuousOn a D ∧ (∀ z ∈ D, ArgOf (a z) (z - p)) ∧
      ∀ z ∈ H, R < ‖z‖ → a z = farBearing p z := by
  have hv : Convex ℝ H := convex_halfSpace_im_gt 0
  let z₀ : ℂ := ((R + 1 : ℝ) : ℂ) * Complex.I
  have hz₀H : z₀ ∈ H := by
    show 0 < (((R + 1 : ℝ) : ℂ) * Complex.I).im
    rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
    linarith
  have hz₀R : R < ‖z₀‖ := by
    show R < ‖((R + 1 : ℝ) : ℂ) * Complex.I‖
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hz₀D : z₀ ∈ D := hex ⟨hz₀H, hz₀R⟩
  obtain ⟨ℓ, hℓc, hℓ0, hℓ⟩ := N5_3LiftBase.exists_arg_lift_convex hv (f := fun u => F u - p)
    (hc.sub continuousOn_const)
    (fun u hu h0 => by
      have h0' : F u - p = 0 := h0
      have h1 := hm hu
      rw [sub_eq_zero.1 h0'] at h1
      exact hpD h1)
    (hgm hz₀D) (a₀ := farBearing p z₀) (by
      show ArgOf (farBearing p z₀) (F (G z₀) - p)
      rw [hfg z₀ hz₀D]
      exact argOf_farBearing (hp.trans hz₀R))
  have ha : ∀ z ∈ D, ArgOf (ℓ (G z)) (z - p) := fun z hz => by
    have h : ArgOf (ℓ (G z)) (F (G z) - p) := hℓ (G z) (hgm hz)
    rw [hfg z hz] at h
    exact h
  have hac : ContinuousOn (fun z => ℓ (G z)) D := hℓc.comp hg hgm
  have hE := N5_3LiftBase.arg_lifts_eqOn (isPreconnected_far hR) (f := fun z => z - p)
    (a := fun z => ℓ (G z)) (b := farBearing p) (hac.mono hex) (continuousOn_farBearing hp)
    (fun z hz => ha z (hex hz)) (fun z hz => argOf_farBearing (hp.trans hz.2)) (z₀ := z₀)
    ⟨hz₀H, hz₀R⟩ hℓ0
  exact ⟨fun z => ℓ (G z), hac, ha, fun z hz hr => hE ⟨hz, hr⟩⟩

end IGBlueprint.Lib.N27_4
