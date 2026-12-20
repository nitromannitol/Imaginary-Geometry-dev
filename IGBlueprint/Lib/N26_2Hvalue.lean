import IGBlueprint.Fields
import InteractingSLE.GFF.LocalSets.PointVariance

/-! Pointwise uniqueness of a harmonic distribution representative,
independently of any numbered reflection statement. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N26_2

open IGBlueprint
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest
  integral_mul_bumpFun_of_harmonic tsupport_bumpFun_subset)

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
  have hs : tsupport (bumpFun z (ε / 2)) ⊆ closedBall z (ε / 2) := tsupport_bumpFun_subset hδ
  have e1 := hT (bumpTest z hδ hBU) (hs.trans (hBA.trans inter_subset_left))
  have e2 := hT' (bumpTest z hδ hBU) (hs.trans (hBA.trans inter_subset_right))
  rw [coe_bumpTest, integral_mul_bumpFun_of_harmonic hA hg hδ
    (hBA.trans inter_subset_left)] at e1
  rw [coe_bumpTest, integral_mul_bumpFun_of_harmonic hA' hg' hδ
    (hBA.trans inter_subset_right)] at e2
  have hm : 0 < (ε / 2) ^ 2 * bumpMass := by have := bumpMass_pos; positivity
  exact mul_right_cancel₀ hm.ne' (e2.symm.trans e1)

end IGBlueprint.Lib.N26_2
