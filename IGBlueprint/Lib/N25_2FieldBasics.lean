import IGBlueprint.Fields
import LQGMetric.Field.Measurable

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N25_2

open LQGMetric

variable {W : Window}

/-- The distribution of a locally integrable function. -/
theorem regular_apply {f : ℂ → ℝ} (hf : LocallyIntegrableOn f (points W)) (φ : Test W) :
    regular W f φ = ∫ z, f z * φ z := by
  have hex : ∃ k : Fld W, ∀ φ : Test W, k φ = ∫ z, f z * φ z :=
    ⟨Distribution.ofFun W f volume ⊤, fun φ => by
      rw [Distribution.ofFun_apply hf]
      simp only [smul_eq_mul, mul_comm]⟩
  unfold regular
  exact Classical.epsilon_spec hex φ

theorem measurable_add_fld (c : Fld W) : Measurable fun T : Fld W => T + c :=
  measurable_distOn_iff.2 fun φ => (measurable_distOn_apply φ).add_const (c φ)

end IGBlueprint.Lib.N25_2
