import IGBlueprint.Arrivals
import IGBlueprint.Lib.N42_1Angle

/-! 27.3/09: the landing bounds as bounds on the signed gap. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem force_bounds {k d : ℝ} (hk : flowing k) (e : Side)
    (h : e.sign*d / lam k - 2 ∈ Ioo (crit k) (avoid k)) :
    e.sign*d ∈ Ioo (-π*chi k) (2*lam k - π*chi k) := by
  have hL : 0 < lam k := by
    unfold lam InteractingSLE.sleLambda
    exact div_pos Real.pi_pos (Real.sqrt_pos.2 hk.1)
  have h1 := N42_1Angle.chi_lam_ratio hk.1
  rw [← mul_div_assoc, div_eq_iff hL.ne'] at h1
  unfold crit avoid at h
  unfold avoid at h1
  have h2 : (k/2 - 2) * lam k < e.sign*d :=
    (lt_div_iff₀ hL).1 (by linarith [h.1])
  have h3 : e.sign*d < k/2 * lam k :=
    (div_lt_iff₀ hL).1 (by linarith [h.2])
  constructor <;> nlinarith

end IGBlueprint.Lib.N27_3
