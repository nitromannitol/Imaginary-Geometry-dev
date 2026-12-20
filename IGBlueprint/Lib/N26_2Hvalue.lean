import IGBlueprint.Fields
import IGBlueprint.Lib.N25_5BankProbe

/-! Pointwise uniqueness of a harmonic distribution representative,
independently of any numbered reflection statement. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N26_2

open IGBlueprint
open IGBlueprint.Lib.N25_5BankProbe

/-- The point value `hvalue` agrees with any harmonic representative on an open set. -/
theorem hvalue_eq {U : Window} {T : Fld U} {A : Set ℂ} (hA : IsOpen A) (hAU : A ⊆ points U)
    {g : ℂ → ℝ} (hg : Harmonic A g) (hT : Represents T A g) {z : ℂ} (hz : z ∈ A) :
    hvalue T z = g z := by
  have hex : ∃ v, ∃ A' g', IsOpen A' ∧ z ∈ A' ∧ A' ⊆ points U ∧ Harmonic A' g' ∧
      Represents T A' g' ∧ g' z = v := ⟨g z, A, g, hA, hz, hAU, hg, hT, rfl⟩
  obtain ⟨A', g', hA', hz', hA'U, hg', hT', hv⟩ := Classical.epsilon_spec hex
  rw [hvalue, ← hv]
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 (hA.inter hA') z ⟨hz, hz'⟩
  have hδ : 0 < ε / 2 := half_pos hε
  have hBA : closedBall z (ε / 2) ⊆ A ∩ A' :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεA
  have hBU : closedBall z (ε / 2) ⊆ (U : Set ℂ) := hBA.trans (inter_subset_left.trans hAU)
  let V : Window := ⟨A ∩ A', hA.inter hA'⟩
  let φ := meanTest z hδ (V := V) hBA
  let ψ := meanTest z hδ (V := U) hBU
  have hφψ : (φ : ℂ → ℝ) = ψ := rfl
  have hs := tsupport_meanTest z hδ hBU
  have e1 := hT ψ (hs.trans (hBA.trans inter_subset_left))
  have e2 := hT' ψ (hs.trans (hBA.trans inter_subset_right))
  have hgV : Harmonic (points V) g := hg.mono inter_subset_left
  have hgV' : Harmonic (points V) g' := hg'.mono inter_subset_right
  have h1 := integral_meanTest hgV z hδ hBA
  have h2 := integral_meanTest hgV' z hδ hBA
  change (∫ y, g y * φ y) = g z at h1
  change (∫ y, g' y * φ y) = g' z at h2
  rw [hφψ] at h1 h2
  rw [h1] at e1
  rw [h2] at e2
  exact e2.symm.trans e1

end IGBlueprint.Lib.N26_2
