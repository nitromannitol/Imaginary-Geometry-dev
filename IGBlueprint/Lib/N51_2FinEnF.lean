import IGBlueprint.Lib.N51_2FinEnE

/-!
# Node 51.2, the length–area estimate: the mirrored form

`energy_neg`: the map is bounded near the negative axis and the random set rarely comes near a positive point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal Real ComplexConjugate

namespace IGBlueprint.Lib.N51_2Fin

/-- The reflection in the imaginary axis. -/
def flp (z : ℂ) : ℂ := -conj z

theorem flp_flp (z : ℂ) : flp (flp z) = z := by simp [flp]

theorem flp_im (z : ℂ) : (flp z).im = z.im := by simp [flp]

theorem flp_real (x : ℝ) : flp (x : ℂ) = ((-x : ℝ) : ℂ) := by simp [flp]

theorem flp_sub (z w : ℂ) : ‖flp z - flp w‖ = ‖z - w‖ := by
  have : flp z - flp w = -conj (z - w) := by simp only [flp, map_sub]; ring
  rw [this, norm_neg, RCLike.norm_conj]

theorem flp_norm (z : ℂ) : ‖flp z‖ = ‖z‖ := by rw [flp, norm_neg, RCLike.norm_conj]

theorem flp_cont : Continuous flp := by unfold flp; fun_prop

theorem flp_isom : Isometry flp := Isometry.of_dist_eq fun z w => by
  rw [dist_eq_norm, dist_eq_norm, flp_sub]

theorem flp_mem {z : ℂ} : flp z ∈ UH ↔ z ∈ UH := by
  show 0 < (flp z).im ↔ 0 < z.im
  rw [flp_im]

theorem flp_diff {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f UH) : DifferentiableOn ℂ (flp ∘ f ∘ flp) UH := by
  have hU : IsOpen UH := isOpen_lt continuous_const Complex.continuous_im
  intro z hz
  have h1 : DifferentiableAt ℂ f (flp z) := (hd _ (flp_mem.2 hz)).differentiableAt (hU.mem_nhds (flp_mem.2 hz))
  have h2 : DifferentiableAt ℂ (fun w => f (-w)) (conj z) := by
    have h3 : DifferentiableAt ℂ f (-conj z) := h1
    exact h3.comp (conj z) differentiableAt_id.neg
  have h4 : DifferentiableAt ℂ (conj ∘ (fun w => f (-w)) ∘ conj) z := by
    rw [differentiableAt_conj_conj_iff]
    exact h2
  exact h4.neg.differentiableWithinAt

theorem energy_neg {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f UH) (hi : InjOn f UH) (hm : MapsTo f UH UH)
    {c C r R q : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hC : 0 < C) (hr : 0 < r)
    (hrR : Real.exp (2 * (Real.log 2 + 2 * Real.exp π)) * r < R)
    (hbd : ∀ x : ℝ, x < 0 → x ≠ q → ∀ᶠ z in 𝓝[UH] (x : ℂ), ‖f z‖ < 2 * r)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] {G : Ω → Set ℂ}
    (hGm : ∀ z, Measurable fun ω => Metric.infDist z (G ω))
    (hGp : ∀ x : ℝ, 0 < x → ∀ h : ℝ, 0 < h →
      P {ω | Metric.infDist (x : ℂ) (G ω) ≤ 3 * h * |x|} ≤ ENNReal.ofReal (C * h ^ c)) :
    P {ω | ∃ ζ ∈ UH, R ≤ ‖f ζ‖ ∧ ∃ z ∈ G ω, ‖z - ζ‖ ≤ 2 * ζ.im} ≤
      ENNReal.ofReal (72 * π ^ 2 * C / c / Real.log (R / r)) := by
  have e : ∀ (z : ℂ) (S : Set ℂ), Metric.infDist z (flp '' S) = Metric.infDist (flp z) S := fun z S => by
    conv_lhs => rw [← flp_flp z]
    exact Metric.infDist_image flp_isom
  refine (measure_mono ?_).trans (energy (f := flp ∘ f ∘ flp) (flp_diff hd) ?_ ?_ (q := -q) (G := fun ω => flp '' G ω) hc0 hc1 hC hr
    hrR ?_ ?_ ?_)
  · rintro ω ⟨ζ, h1, h2, z, h3, h4⟩
    refine ⟨flp ζ, flp_mem.2 h1, ?_, flp z, mem_image_of_mem _ h3, ?_⟩
    · show R ≤ ‖flp (f (flp (flp ζ)))‖
      rwa [flp_flp, flp_norm]
    · rwa [flp_sub, flp_im]
  · intro z hz w hw h
    have h1 : f (flp z) = f (flp w) := flp_isom.injective h
    exact flp_isom.injective (hi (flp_mem.2 hz) (flp_mem.2 hw) h1)
  · intro z hz
    exact flp_mem.2 (hm (flp_mem.2 hz))
  · intro x hx hxq
    have h1 := hbd (-x) (neg_neg_of_pos hx) fun h => hxq (by rw [← h, neg_neg])
    have h2 : Tendsto flp (𝓝[UH] (x : ℂ)) (𝓝[UH] ((-x : ℝ) : ℂ)) := by
      rw [← flp_real]
      exact tendsto_nhdsWithin_iff.2 ⟨(flp_cont.tendsto _).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun z hz => flp_mem.2 hz⟩
    filter_upwards [h2.eventually h1] with z hz
    show ‖flp (f (flp z))‖ < _
    rwa [flp_norm]
  · intro z
    simp only [e]
    exact hGm _
  · intro x hx h hh
    simp only [e, flp_real]
    rw [← abs_neg]
    exact hGp (-x) (neg_pos.2 hx) h hh

end IGBlueprint.Lib.N51_2Fin
