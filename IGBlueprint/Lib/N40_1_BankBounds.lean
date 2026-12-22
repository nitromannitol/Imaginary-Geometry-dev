import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1Sampler

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-- The bank weights coming from a change of angle inside one window. -/
theorem BankBounds {k α θ φ : ℝ} (hk : flowing k)
    (hθ : θ ∈ Ioo α (α+π)) (hφ : φ ∈ Ioo α (α+π)) :
    let δ := (φ-θ)*chi k/lam k
    avoid k < δ ∧ avoid k < -δ ∧
    (θ ≠ φ → -2 < |δ|-2 ∧ |δ|-2 < 0 ∧ -2 < -|δ| ∧ -|δ| < 0) := by
  intro δ
  have hang : |φ-θ| < π := by
    rw [abs_lt]
    exact ⟨by linarith [hθ.2, hφ.1], by linarith [hθ.1, hφ.2]⟩
  have hr := N42_1Angle.chi_lam_ratio hk.1
  have havoid : avoid k < 0 := by
    unfold avoid
    linarith [hk.2]
  have havoid2 : -2 < avoid k := by
    unfold avoid
    linarith [hk.1]
  have hpos : 0 < chi k / lam k := by
    by_contra h
    have h1 := mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (not_lt.1 h)
    linarith
  have hδ : δ = (φ-θ)*(chi k/lam k) := mul_div_assoc _ _ _
  have habs : |δ| < -avoid k := by
    rw [hδ, abs_mul, abs_of_pos hpos, ← hr]
    exact mul_lt_mul_of_pos_right hang hpos
  have h2 := abs_lt.1 habs
  refine ⟨by linarith [h2.1], by linarith [h2.2], fun hne => ?_⟩
  have h0 : 0 < |δ| := by
    rw [abs_pos, hδ]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hne)) hpos.ne'
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end IGBlueprint.Lib.N40_1
