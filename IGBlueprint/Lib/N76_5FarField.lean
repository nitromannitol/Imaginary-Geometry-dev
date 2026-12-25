import IGBlueprint.Lib.N76_5Facts
import IGBlueprint.Lib.N2_3Restrict
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Lemma 76.5, far field: the field of the sample read by a test is the field of the reference
read by the pushed test, plus the drift of the chart. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ContDiff

namespace IGBlueprint.N765

open IGBlueprint

theorem far_field_identity {γ lam : ℝ} {f : SphereMap} {V : Region} {h h' : PlaneField}
    (hA : FieldAgrees γ lam f V h h') (hO : IsOpen {z : ℂ | pt z ∈ V ∧ z ≠ 0})
    (hd : ∀ z ∈ {z : ℂ | pt z ∈ V ∧ z ≠ 0}, deriv (localCoord f) z ≠ 0)
    (φ ψ : PlaneTest) (hφ : tsupport φ ⊆ {z : ℂ | pt z ∈ V ∧ z ≠ 0})
    (hψ0 : tsupport ψ ⊆ localCoord f '' {z : ℂ | pt z ∈ V ∧ z ≠ 0})
    (hψ : ∀ z ∈ {z : ℂ | pt z ∈ V ∧ z ≠ 0},
      ψ (localCoord f z) * ‖deriv (localCoord f) z‖ ^ 2 = φ z) :
    h φ = h' ψ + ∫ z, (quantumQ γ * Real.log ‖deriv (localCoord f) z‖
      - 2 / γ * Real.log lam) * φ z := by
  set O : Set ℂ := {z : ℂ | pt z ∈ V ∧ z ≠ 0} with hOd
  set W : Window := win O with hW
  have hWp : points W = O := hO.interior_eq
  let φW : Test W := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun z hz => by
    show z ∈ points W
    rw [hWp]
    exact hφ hz⟩
  obtain ⟨ψ', h1, h2, h3⟩ := hA φW
  rw [hWp] at h1 h2
  have e : ψ' = ψ := by
    ext w
    by_cases hw : w ∈ localCoord f '' O
    · obtain ⟨z, hz, rfl⟩ := hw
      have h4 : ψ' (localCoord f z) * ‖deriv (localCoord f) z‖ ^ 2
          = ψ (localCoord f z) * ‖deriv (localCoord f) z‖ ^ 2 :=
        (h2 z hz).trans (hψ z hz).symm
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hd z hz))) h4
    · rw [image_eq_zero_of_notMem_tsupport fun c => hw (h1 c),
        image_eq_zero_of_notMem_tsupport fun c => hw (hψ0 c)]
  have hWU : W ≤ ⊤ := le_top
  have e2 : restrictField W h φW = h φ := by
    rw [IGBlueprint.Lib.N2_3R.restrictField_apply hWU]
    have hex : ∃ χ : Test (⊤ : Window), ∀ z, χ z = φW z := ⟨φ, fun _ => rfl⟩
    have h5 : asTest (⊤ : Window) φW = φ := by
      ext z
      exact Classical.epsilon_spec hex z
    rw [h5]
  rw [e2, e] at h3
  exact h3

theorem far_field_estimate {γ lam a K : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hK : 1 ≤ K)
    {F : ℂ → ℂ} (φ : PlaneTest) (hφ0 : ∀ z, 0 ≤ φ z) (hφ1 : ∫ z, φ z = 1)
    (hb : ∀ z ∈ tsupport φ, a / K ≤ ‖deriv F z‖ ∧ ‖deriv F z‖ ≤ K * a) :
    |(∫ z, (quantumQ γ * Real.log ‖deriv F z‖ - 2 / γ * Real.log lam) * φ z)
      - (quantumQ γ * Real.log a - 2 / γ * Real.log lam)| ≤ quantumQ γ * Real.log K := by
  have hQ : 0 < quantumQ γ := by
    unfold quantumQ
    positivity
  have hK0 : 0 < K := one_pos.trans_le hK
  have hφi : Integrable φ := φ.contDiff.continuous.integrable_of_hasCompactSupport
    φ.hasCompactSupport
  set u : ℂ → ℝ := fun z => (Real.log ‖deriv F z‖ - Real.log a) * φ z with hu
  have hbound : ∀ z, ‖u z‖ ≤ Real.log K * φ z := by
    intro z
    rw [hu]
    dsimp only
    rw [norm_mul, Real.norm_of_nonneg (hφ0 z)]
    by_cases hz : z ∈ tsupport φ
    · refine mul_le_mul_of_nonneg_right ?_ (hφ0 z)
      obtain ⟨h1, h2⟩ := hb z hz
      have h3 : 0 < ‖deriv F z‖ := (div_pos ha hK0).trans_le h1
      have h4 := Real.log_le_log (div_pos ha hK0) h1
      have h5 := Real.log_le_log h3 h2
      rw [Real.log_div ha.ne' hK0.ne'] at h4
      rw [Real.log_mul hK0.ne' ha.ne'] at h5
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have hum : AEStronglyMeasurable u volume :=
    (((Real.measurable_log.comp (measurable_deriv F).norm).sub_const _).mul
      φ.contDiff.continuous.measurable).aestronglyMeasurable
  have hui : Integrable u := (hφi.const_mul _).mono' hum (Eventually.of_forall hbound)
  have h1 : ‖∫ z, u z‖ ≤ Real.log K := by
    refine (norm_integral_le_of_norm_le (hφi.const_mul _) (Eventually.of_forall hbound)).trans ?_
    rw [integral_const_mul, hφ1, mul_one]
  have e : (∫ z, (quantumQ γ * Real.log ‖deriv F z‖ - 2 / γ * Real.log lam) * φ z)
      = quantumQ γ * (∫ z, u z) + (quantumQ γ * Real.log a - 2 / γ * Real.log lam) := by
    have e1 : (fun z => (quantumQ γ * Real.log ‖deriv F z‖ - 2 / γ * Real.log lam) * φ z)
        = fun z => quantumQ γ * u z
          + (quantumQ γ * Real.log a - 2 / γ * Real.log lam) * φ z := by
      funext z
      simp only [hu]
      ring
    rw [e1, integral_add (hui.const_mul _) (hφi.const_mul _), integral_const_mul,
      integral_const_mul, hφ1, mul_one]
  rw [e, add_sub_cancel_right, abs_mul, abs_of_pos hQ]
  exact mul_le_mul_of_nonneg_left h1 hQ.le

end IGBlueprint.N765
