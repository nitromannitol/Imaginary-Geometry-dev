import MoT.S06P4BA
import MoT.S06P1
import MoT.S06P3
import MoT.S06P4

/-!
# 6.P4b, the packing estimate at a legal cut (text 09-marks 104 to 149), and 6.P5r, the right end of a gap (151 to 155)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P4B

open Anc6 Sk06

/-- **The packing estimate from the uniform lower mass** `Z s¹¹` of the reflected mixed field, which fails with probability at most `1/2`. -/
theorem packing_of {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) {Z : ℝ} (hZ0 : 0 < Z)
    (hZ : mixField {G | ¬ ∀ z ∈ S06P4.cBand, ∀ s : ℝ, 0 < s → s ≤ 1 / 8 →
      ENNReal.ofReal (Z * s ^ 11) ≤ reflArea γ G (S06P4.cylBall z s)} ≤ ENNReal.ofReal (1 / 2)) : ∃ b : ℝ, 0 < b ∧
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝒢 : Filtration ℝ≥0 mΩ) (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0)
      (H : ℝ≥0 → Ω → Fld quantumStrip) (pos : ℝ≥0 → Ω → ℝ), Exploration γ w P 𝒢 D S H pos →
      ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime (plus P 𝒢) σ) (r : ℝ) (A : Set Ω), MeasurableSet[hσ.measurableSpace] A →
        P (A ∩ Legal D S σ ∩ {ω | r ≤ a0 H (tm σ ω) ω}) ≤
          2 * P (A ∩ Legal D S σ ∩ {ω | r ≤ a0 H (tm σ ω) ω} ∩
            {ω | ENNReal.ofReal (b * Real.exp (γ * r)) ≤ qArea γ (cutField H σ ω) packBand}) := by
  obtain ⟨b₀, hb0, hb⟩ := S06P4.harnack_mass γ hγ.1
  refine ⟨b₀ * Z / 2 * Real.exp (-(2 * γ * |wedgeDrift γ w|)), by positivity, ?_⟩
  intro Ω mΩ P _ 𝒢 D S H pos E σ hσ r A hA
  set Bad : Set (Fld rightStrip) := {G | ¬ ∀ z ∈ S06P4.cBand, ∀ s : ℝ, 0 < s → s ≤ 1 / 8 →
    ENNReal.ofReal (Z * s ^ 11) ≤ reflArea γ G (S06P4.cylBall z s)} with hBad
  obtain ⟨-, -, ⟨a, ha, hae⟩, -, hlaw⟩ := S06P1.future_stop E hσ
  have ha0 : Measurable[hσ.measurableSpace] fun ω => a ω 0 := (measurable_pi_apply 0).comp ha
  -- the event, up to a null set, is known at the cut
  have hA' : MeasurableSet[hσ.measurableSpace] (A ∩ {ω | r ≤ a ω 0}) := MeasurableSet.inter hA (ha0 measurableSet_Ici)
  have e1 : (A ∩ Legal D S σ ∩ {ω | r ≤ a0 H (tm σ ω) ω} : Set Ω) =ᵐ[P] (A ∩ {ω | r ≤ a ω 0} ∩ Legal D S σ : Set Ω) := by
    filter_upwards [hae] with ω h
    refine propext ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, ?_⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, ?_⟩⟩
    · show r ≤ a ω 0
      rw [← h h2 0]; exact h3
    · show r ≤ mode 0 (cutField H σ ω) 0
      rw [h h2 0]; exact h3
  set T : Set Ω := A ∩ {ω | r ≤ a ω 0} ∩ Legal D S σ with hT
  have h1 := hlaw _ hA' _ (measurableSet_toMeasurable mixField Bad)
  rw [measure_toMeasurable] at h1
  -- outside the bad event the band is large
  have h2 : (T : Set Ω) ≤ᵐ[P] (T ∩ {ω | fresh (wedgeDrift γ w) (cutField H σ ω) ∈ toMeasurable mixField Bad} ∪
      (A ∩ Legal D S σ ∩ {ω | r ≤ a0 H (tm σ ω) ω} ∩
        {ω | ENNReal.ofReal (b₀ * Z / 2 * Real.exp (-(2 * γ * |wedgeDrift γ w|)) * Real.exp (γ * r)) ≤ qArea γ (cutField H σ ω) packBand}) : Set Ω) := by
    filter_upwards [e1, E.modes, E.area] with ω e hm har hω
    have hω' : ω ∈ A ∩ Legal D S σ ∩ {ω | r ≤ a0 H (tm σ ω) ω} := e.mpr hω
    by_cases hG : fresh (wedgeDrift γ w) (cutField H σ ω) ∈ Bad
    · exact Or.inl ⟨hω, subset_toMeasurable _ _ hG⟩
    · have hL := hω'.1.2
      exact Or.inr ⟨hω', band_mass hγ.1 hb (hm _ hL.2.1 hL.2.2) (har _ hL.2.1 hL.2.2).1 (not_not.1 hG) hω'.2⟩
  rw [measure_congr e1]
  have h3 := (measure_mono_ae h2).trans (measure_union_le _ _)
  rw [h1] at h3
  set X := P (A ∩ Legal D S σ ∩ {ω | r ≤ a0 H (tm σ ω) ω} ∩
        {ω | ENNReal.ofReal (b₀ * Z / 2 * Real.exp (-(2 * γ * |wedgeDrift γ w|)) * Real.exp (γ * r)) ≤ qArea γ (cutField H σ ω) packBand}) with hX
  have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have h4 : P T ≤ P T * 2⁻¹ + X := h3.trans (by gcongr; exact hZ.trans_eq hhalf)
  have hTf : P T * 2⁻¹ ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (by simp)
  have h5 : P T * 2⁻¹ + P T * 2⁻¹ = P T := by rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  have h6 : P T * 2⁻¹ ≤ X := (ENNReal.add_le_add_iff_left hTf).1 (h5.le.trans h4)
  calc P T = 2 * (P T * 2⁻¹) := by rw [two_mul, h5]
    _ ≤ 2 * X := by gcongr

/-- **6.P4b, the packing estimate**. -/
theorem packing : ∀ {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2), ∃ b : ℝ, 0 < b ∧
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (𝒢 : Filtration ℝ≥0 mΩ) (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0)
      (H : ℝ≥0 → Ω → Fld quantumStrip) (pos : ℝ≥0 → Ω → ℝ), Exploration γ w P 𝒢 D S H pos →
      ∀ (σ : Ω → WithTop ℝ≥0) (hσ : IsStoppingTime (plus P 𝒢) σ) (r : ℝ) (A : Set Ω), MeasurableSet[hσ.measurableSpace] A →
        P (A ∩ Legal D S σ ∩ {ω | r ≤ a0 H (tm σ ω) ω}) ≤
          2 * P (A ∩ Legal D S σ ∩ {ω | r ≤ a0 H (tm σ ω) ω} ∩
            {ω | ENNReal.ofReal (b * Real.exp (γ * r)) ≤ qArea γ (cutField H σ ω) packBand}) := by
  intro γ w hγ _ _
  obtain ⟨Z, hZ0, hZ⟩ := MoT.S06P3.uniform_mass hγ (1 / 2) (by norm_num)
  exact packing_of hγ hZ0 hZ

end MoT.S06P4B
