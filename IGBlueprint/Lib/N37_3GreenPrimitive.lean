import IGBlueprint.Lib.N37_3LogIntegral
import IGBlueprint.Lib.N37_3Select

/-! The Green kernel factors in two coordinates. At a real point use the translated
coordinate and invert the displacement to the pole. At infinity invert the observation
coordinate instead. The constant factors cancel in the difference of the logarithms. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N37_3Cy

open IGBlueprint QuantumZipper IGBlueprint.Lib.N37_3A

def potential (ρ : ℂ → ℝ) (m : ℂ → ℂ) (w : ℂ) := ∫ y, ρ y * greenH w (m y)

private theorem green_factor {w b z p c d : ℂ} (hc : c ≠ 0) (hcd : ‖c‖ = ‖d‖)
    (he : w - b = c * (1 + z * p)) (he' : w - conj b = d * (1 + z * conj p))
    (hz : ‖z * p‖ < 1 / 2) :
    greenH w b = Real.log ‖1 + z * conj p‖ - Real.log ‖1 + z * p‖ := by
  have hn := norm_ne_zero_iff.2 hc
  have hp := norm_ne_zero_iff.2 (slitPlane_ne_zero
    (mem_slitPlane_of_norm_lt_one (hz.trans (by norm_num))))
  have hpc : ‖z * conj p‖ < 1 := by
    rw [norm_mul, norm_conj, ← norm_mul]
    exact hz.trans (by norm_num)
  have hq := norm_ne_zero_iff.2 (slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one hpc))
  rw [greenH, he, he', norm_mul, norm_mul c, ← hcd, Real.log_mul hn hq, Real.log_mul hn hp]
  ring

theorem at_real_center {ρ : ℂ → ℝ} {m : ℂ → ℂ} {x B : ℝ}
    (h : LogData ρ (fun y => ((x : ℂ) - m y)⁻¹) B)
    (hne : ∀ y, ρ y ≠ 0 → (x : ℂ) - m y ≠ 0) {z : ℂ} (hz : ‖z‖ * B < 1 / 2) :
    potential ρ m (z + x) = (primitive ρ (fun y => ((x : ℂ) - m y)⁻¹) z).im := by
  rw [potential, h.prim_im hz]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : ρ y = 0
  · simp [hy]
  have hcy := hne y hy
  have hdy : (x : ℂ) - conj (m y) ≠ 0 := by
    simpa only [map_sub, conj_ofReal] using ((map_ne_zero (starRingEnd ℂ)).mpr hcy)
  refine congrArg (ρ y * ·) (green_factor (d := (x : ℂ) - conj (m y)) hcy ?_ ?_ ?_ (h.small hz hy))
  · simpa only [map_sub, conj_ofReal] using (norm_conj ((x : ℂ) - m y)).symm
  · field_simp
    ring
  · rw [map_inv₀, map_sub, conj_ofReal]
    field_simp
    ring

theorem at_infinity {ρ : ℂ → ℝ} {m : ℂ → ℂ} {B : ℝ}
    (h : LogData ρ (fun y => -m y) B) {z : ℂ} (hz : 2 * B < ‖z‖) :
    potential ρ m z = (primitive ρ (fun y => -m y) z⁻¹).im := by
  have hpos : 0 < ‖z‖ := lt_trans (mul_pos two_pos h.hb) hz
  have hz' : ‖z⁻¹‖ * B < 1 / 2 := by
    rw [norm_inv, inv_mul_lt_iff₀ hpos]
    linarith
  rw [potential, h.prim_im hz']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : ρ y = 0
  · simp [hy]
  have hn := norm_pos_iff.1 hpos
  refine congrArg (ρ y * ·) (green_factor hn rfl ?_ ?_ (h.small hz' hy))
  · field_simp
    ring
  · rw [map_neg]
    field_simp
    ring

theorem LogData.prim_decay {ρ : ℂ → ℝ} {p : ℂ → ℂ} {B : ℝ}
    (h : LogData ρ p B) : Decay fun z => primitive ρ p z⁻¹ := by
  let A := ∫ y, |ρ y|
  have hA : 0 ≤ A := integral_nonneg fun y => abs_nonneg _
  have hb := h.hb
  have hinv (z : ℂ) (hz : 2 * B < ‖z‖) : ‖z⁻¹‖ * B < 1 / 2 := by
    rw [norm_inv, inv_mul_lt_iff₀ (by linarith : 0 < ‖z‖)]
    linarith
  refine ⟨2 * B, 4 * A * B, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro z hz
    have hn : z ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity : 0 < 2 * B) hz)
    exact ((h.prim_diff (hinv z hz)).comp z (differentiableAt_id.inv hn)).differentiableWithinAt
  · intro z hz
    change ‖primitive ρ p z⁻¹‖ ≤ _
    rw [primitive, norm_mul, norm_I, one_mul]
    refine (norm_sub_le _ _).trans ((add_le_add (h.conjugate.log_norm (hinv z hz))
      (h.log_norm (hinv z hz))).trans ?_)
    rw [norm_inv, div_eq_mul_inv]
    dsimp only [A]
    exact le_of_eq (by ring)
  · intro x hx
    have he := h.prim_odd (hinv (x : ℂ) (by rwa [norm_real, Real.norm_eq_abs]))
    rw [map_inv₀, conj_ofReal] at he
    linarith

theorem LogData.prim_harmonic {ρ : ℂ → ℝ} {p : ℂ → ℂ} {B : ℝ} (h : LogData ρ p B)
    {r : ℝ} (hr : r * B ≤ 1 / 2) :
    Harmonic (ball (0 : ℂ) r) (fun z => (primitive ρ p z).im) := by
  have hd : DifferentiableOn ℂ (primitive ρ p) (ball 0 r) := by
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    exact (h.prim_diff ((mul_lt_mul_of_pos_right hz h.hb).trans_le hr)).differentiableWithinAt
  exact fun z hz => (hd.analyticAt (isOpen_ball.mem_nhds hz)).harmonicAt_im

theorem reflects_of_potential {ρ : ℂ → ℝ} {m : ℂ → ℂ} {x B : ℝ}
    (h : LogData ρ (fun y => ((x : ℂ) - m y)⁻¹) B)
    (hne : ∀ y, ρ y ≠ 0 → (x : ℂ) - m y ≠ 0)
    {u : ℂ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hu : ∀ z ∈ halfDisk δ, u (z + x) = potential ρ m (z + x)) :
    ∃ r > 0, oddAcross r (fun z => u (z + x)) := by
  have hb := h.hb
  let r := min δ (1 / 2 / B)
  have hr : r * B ≤ 1 / 2 := (le_div_iff₀ hb).1 (min_le_right _ _)
  have hsmall (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : ‖z‖ * B < 1 / 2 := by
    rw [mem_ball, dist_zero_right] at hz
    exact (mul_lt_mul_of_pos_right hz hb).trans_le hr
  refine ⟨r, by unfold r; positivity, _, h.prim_harmonic hr, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ halfDisk δ := ⟨hz.1, ball_subset_ball (min_le_left _ _) hz.2⟩
    exact ((hu z hz').trans (at_real_center h hne (hsmall z hz.2))).symm
  · intro z hz
    exact h.prim_odd (hsmall z hz)

end IGBlueprint.Lib.N37_3Cy
