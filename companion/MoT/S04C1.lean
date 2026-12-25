import MoT.S04C1H

/-!
# 4.C1a and 4.C1b: one bead (text 06-levels 343 to 383)

* `beadSymm` (4.C1a): the symmetries of the bead measure and of the sphere measure, and `S_b`. Type of `Anc.anc_4_text_beadSymm`.
* `tails` (4.C1b): the tails `eq:tails`, the sizes are positive and finite, moments under the law with maximum zero. Type of `S04C1.tails`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C1

/-- **4.C1a.** Reversal `z ↦ -1/z` and reflection `z ↦ -z̄` keep the bead measure; adding `b` multiplies it by `e^{cb}`. For the sphere of weight `W`:
reversal off the marks, reflection, rotations; adding `b` gives `e^{Wb/γ}`. -/
theorem beadSymm : ∀ {γ c : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < c),
    HasLawOn (beadMeasure γ c) (chg γ hWin fun z => -1 / z) (beadMeasure γ c) ∧
    HasLawOn (beadMeasure γ c) MoT.Anc.flipFld (beadMeasure γ c) ∧
    (∀ b : ℝ, (beadMeasure γ c).map (fun h => shift h b) = ENNReal.ofReal (Real.exp (c * b)) • beadMeasure γ c) ∧
    ∀ W : ℝ, 0 < W →
      HasLawOn (sphereField γ W) (fun h => chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h))
        ((sphereField γ W).map (restrictField deletedPlane)) ∧
      HasLawOn (sphereField γ W) (S03F1.conjFld ⊤) (sphereField γ W) ∧
      (∀ a : ℂ, ‖a‖ = 1 → HasLawOn (sphereField γ W) (chg γ ⊤ (mulChart a)) (sphereField γ W)) ∧
      ∀ b : ℝ, (sphereField γ W).map (fun h => shift h b) = ENNReal.ofReal (Real.exp (W / γ * b)) • sphereField γ W := fun {γ c} hγ _ =>
  ⟨(symm_bead γ c).1, (symm_bead γ c).2.1, (symm_bead γ c).2.2, fun W _ => symm_sphere hγ W⟩

/-- **4.C1b.** `D₀` is the size under the law with maximum zero, `λ = γ/2` for lengths and `λ = γ` for area and lifetime.
(a) `n(D > z) = E D₀^{c/λ} z^{-c/λ}` in `[0,∞]`, for each bank, the perimeter, the area and the lifetime. (b) All sizes are positive and finite almost everywhere.
(c) Moments of `D₀`: lengths `0 < q ≤ 1` (the same for both banks), area `0 < q < min(1, 2/k)`, lifetime all `q > 0`. -/
theorem tails {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    (∀ c : ℝ, 0 < c → ∀ z : ℝ, 0 < z →
      (∀ s : Side, beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h s} =
        (∫⁻ h, bankTotal γ h s ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h .left + bankTotal γ h .right} =
        (∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < qArea γ h univ} =
        (∫⁻ h, qArea γ h univ ^ (c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(c / γ))) ∧
      twoSided.prod (maxInt 2 c) {q | ENNReal.ofReal z < Anc.lifetime γ c q} =
        (∫⁻ b, Anc.lifetime γ c (b, 0) ^ (c / γ) ∂twoSided) * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    (∀ c : ℝ, 0 < c →
      (∀ᵐ h ∂beadMeasure γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      (∀ᵐ h ∂Anc.maxZero γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      ∀ᵐ q ∂twoSided.prod (maxInt 2 c), 0 < Anc.lifetime γ c q ∧ Anc.lifetime γ c q < ⊤) ∧
    ∀ c : ℝ, 0 < c →
      (∀ q ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ q ∂Anc.maxZero γ c = K) ∧
      (∀ q ∈ Ioc (0 : ℝ) 1, 0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c < ⊤) ∧
      (∀ q ∈ Ioo (0 : ℝ) (min 1 (2 / γ ^ 2)), 0 < ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c < ⊤) ∧
      ∀ q : ℝ, 0 < q → 0 < ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided ∧ ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided < ⊤ := by
  have h0 : 0 < γ := hγ.1
  have hl : 0 < γ / 2 := half_pos h0
  have hr : ∀ c : ℝ, c / (γ / 2) = 2 * c / γ := fun c => by field_simp
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hm : 0 < min 1 (2 / γ ^ 2) := lt_min one_pos (by positivity)
  have h2 : min 1 (2 / γ ^ 2) / 2 ∈ Ioo (0 : ℝ) (min 1 (2 / γ ^ 2)) := ⟨half_pos hm, half_lt_self hm⟩
  refine ⟨fun c hc z hz => ⟨fun s => ?_, ?_, (size_area hγ c).tail hc h0 hz, ?_⟩, fun c hc => ?_, fun c hc => ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩⟩
  · rw [← hr]; exact (size_bank hγ c s).tail hc hl hz
  · rw [← hr]; exact (size_per hγ c).tail hc hl hz
  · rw [← tail_max (P := twoSided) (measurable_life γ c).aemeasurable hc h0 hz]
    congr 1; ext q
    show ENNReal.ofReal z < Anc.lifetime γ c (q.1, q.2) ↔ ENNReal.ofReal z < ENNReal.ofReal (Real.exp (γ * q.2)) * Anc.lifetime γ c (q.1, 0)
    rw [life_split]
  · have a := (size_area hγ c).ae h2.1 (area_fin hγ hc h2)
    have b := fun s => (size_bank hγ c s).ae one_pos (bank_fin hγ hc h1 s)
    have join : ∀ μ : Measure HField, (∀ᵐ h ∂μ, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤) →
        (∀ s : Side, ∀ᵐ h ∂μ, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) →
        ∀ᵐ h ∂μ, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤ := fun μ x y => by
      filter_upwards [x, y .left, y .right] with h hx hl hr
      exact ⟨hx.1, hx.2, fun s => by cases s; exacts [hl, hr]⟩
    refine ⟨join _ a.1 fun s => (b s).1, join _ a.2 fun s => (b s).2, ?_⟩
    have hf : ∀ᵐ b ∂twoSided, Anc.lifetime γ c (b, 0) < ⊤ := by
      have := life_moment h0 hc one_pos
      simp only [ENNReal.rpow_one] at this
      exact ae_lt_top (measurable_life γ c) this.ne
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hf] with q hq
    show 0 < Anc.lifetime γ c (q.1, q.2) ∧ Anc.lifetime γ c (q.1, q.2) < ⊤
    rw [life_split]
    exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' (life_pos h0 c q.1).ne', ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq⟩
  · refine ⟨∫⁻ h, bankTotal γ h .left ^ q ∂Anc.maxZero γ c, (size_bank hγ c .left).lint_pos q hq.1, bank_fin hγ hc hq _, fun s => ?_⟩
    cases s
    · rfl
    · exact bank_symm γ c q
  · exact ⟨(size_per hγ c).lint_pos q hq.1, per_fin hγ hc hq⟩
  · exact ⟨(size_area hγ c).lint_pos q hq.1, area_fin hγ hc hq⟩
  · refine ⟨?_, life_moment h0 hc hq⟩
    rw [pos_iff_ne_zero, Ne, lintegral_eq_zero_iff ((measurable_life γ c).pow_const q)]
    intro h
    obtain ⟨b, hb⟩ := h.exists
    exact (ENNReal.rpow_pos_of_nonneg (life_pos h0 c b) hq.le).ne' hb

end MoT.S04C1
