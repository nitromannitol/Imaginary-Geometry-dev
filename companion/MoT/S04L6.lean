import MoT.S04L6E
import MoT.S04L6G

/-!
# 4.L6: logarithmic insertions (text 06-levels 171-196, `eq:radialmoment`)

Area and length near an insertion `-α log|z|`, `α < Q`: moments per unit band, finiteness, no mass of the approximations at the insertion.
The field is `Y + X(log|z|) - α log|z|` with `Y` the lateral field and `X` an independent two-sided Brownian motion (part B).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S04L6

open scoped ProbabilityTheory Real Classical in
/-- **4.L6.** Word for word `Anc.anc_4_text_insertion`: moments of the bands `-j-1 ≤ log|z| ≤ -j` for the area on `ℍ`, the
length on either bank, the area on `ℂ`; finite area and length near the insertion; the approximations of the length have no mass at the insertion,
uniformly in the scale. -/
theorem insertion : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {α : ℝ} (hα : α < Q γ),
    (∀ p : ℝ, 0 < p → p < Min.min 1 (2 / γ ^ 2) → ∃ C : ℝ, ∀ j : ℕ, ∫⁻ h, qArea γ h (MoT.Anc.band (-(j + 1))) ^ p ∂MoT.Anc.modelH α ≤
      ENNReal.ofReal (C * Real.exp ((-(p * γ * (Q γ - α)) + p ^ 2 * γ ^ 2) * j))) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 → ∃ C : ℝ, ∀ (s : Side) (j : ℕ),
      ∫⁻ h, bankLen γ h s (Icc (Real.exp (-(j + 1))) (Real.exp (-j))) ^ p ∂MoT.Anc.modelH α ≤
        ENNReal.ofReal (C * Real.exp ((-(p * (γ / 2) * (Q γ - α)) + p ^ 2 * (γ / 2) ^ 2) * j))) ∧
    (∀ p : ℝ, 0 < p → p ≤ 1 → ∃ C : ℝ, ∀ j : ℕ, ∫⁻ h, planeArea γ h (MoT.Anc.band (-(j + 1))) ^ p ∂MoT.Anc.modelC α ≤
      ENNReal.ofReal (C * Real.exp ((-(p * γ * (Q γ - α)) + p ^ 2 * γ ^ 2 / 2) * j))) ∧
    (∀ᵐ h ∂MoT.Anc.modelH α, ∀ R : ℝ, qArea γ h (Metric.ball 0 R) < ⊤ ∧ ∀ s, bankLen γ h s (Ioc 0 R) < ⊤) ∧
    (∀ᵐ h ∂MoT.Anc.modelC α, ∀ R : ℝ, planeArea γ h (Metric.ball 0 R) < ⊤) ∧
    ∀ η : ℝ, 0 < η → ∃ δ > 0, ∃ s₀ : ℝ, ∀ s ≥ s₀,
      MoT.Anc.modelH α {h | ENNReal.ofReal η ≤ ∫⁻ x in Ioo (-δ) δ, ENNReal.ofReal (lenDens γ h s x)} ≤ ENNReal.ofReal η := by
  intro γ hγ α hα
  refine ⟨fun p hp hp' => ?_, fun p hp hp' => ?_, fun p hp hp' => ?_, ?_, finite_C hγ hα, no_mass hγ hα⟩
  · obtain ⟨C, -, h⟩ := (moment_H hγ hα hp hp').1
    exact ⟨C, h⟩
  · obtain ⟨C, -, h⟩ := (moment_L hγ hα hp hp').1
    refine ⟨C, fun s j => le_trans (le_of_eq (lintegral_congr fun g => ?_)) (h s j)⟩
    rw [← bankLen_side, show -((j : ℝ) + 1) + 1 = -j by ring]
  · obtain ⟨C, -, h⟩ := (moment_C hγ hα hp hp').1
    exact ⟨C, h⟩
  · filter_upwards [finite_H hγ hα, finite_L hγ hα] with h h1 h2 R
    exact ⟨h1 R, h2 R⟩

end MoT.S04L6
