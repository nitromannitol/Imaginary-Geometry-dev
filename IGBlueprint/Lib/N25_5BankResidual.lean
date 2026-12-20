import IGBlueprint.Gauges
import LQGMetric.Field.StandardBorelRange
import Mathlib.Probability.Kernel.CondDistrib

/-! The frozen centered conditional character itself enforces
measurability of the residual distribution. This is needed in the
bank comparison, whose hypotheses do not separately require a
measurable initial field. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N25_5BankResidual

/-- Scaled circle characters determine a real scalar. -/
theorem injective_scaled_cis :
    Function.Injective (fun x : ℝ => fun n : ℕ => cis (((n:ℝ)+1)⁻¹*x)) := by
  intro x y h
  obtain ⟨n,hn⟩ := exists_nat_gt ((max |x| |y|)/Real.pi)
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hbound : max |x| |y| < Real.pi*((n:ℝ)+1) := by
    have h' := (div_lt_iff₀ Real.pi_pos).1 hn
    nlinarith [Real.pi_pos]
  have hx : |((n:ℝ)+1)⁻¹*x| < Real.pi := by
    rw [abs_mul,abs_of_pos (inv_pos.2 hp),mul_comm,← div_eq_mul_inv,div_lt_iff₀ hp]
    exact (le_max_left _ _).trans_lt hbound
  have hy : |((n:ℝ)+1)⁻¹*y| < Real.pi := by
    rw [abs_mul,abs_of_pos (inv_pos.2 hp),mul_comm,← div_eq_mul_inv,div_lt_iff₀ hp]
    exact (le_max_right _ _).trans_lt hbound
  have he := congrFun h n
  unfold cis at he
  have hxi : (((( (n:ℝ)+1)⁻¹*x : ℝ) : ℂ)*Complex.I).im = ((n:ℝ)+1)⁻¹*x := by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  have hyi : (((( (n:ℝ)+1)⁻¹*y : ℝ) : ℂ)*Complex.I).im = ((n:ℝ)+1)⁻¹*y := by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
  have he' := Complex.exp_inj_of_neg_pi_lt_of_le_pi
    (by rw [hxi]; exact (abs_lt.1 hx).1) (by rw [hxi]; exact (abs_lt.1 hx).2.le)
    (by rw [hyi]; exact (abs_lt.1 hy).1) (by rw [hyi]; exact (abs_lt.1 hy).2.le) he
  have hi := congrArg Complex.im he'
  rw [hxi,hyi] at hi
  exact mul_left_cancel₀ (inv_ne_zero hp.ne') hi

/-- Every centered residual coordinate is measurable modulo P directly
from the nonzero conditional character, without an extra integrability
or ambient admissibility hypothesis. -/
theorem residual_eval_aemeasurable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} {U : Window}
    {Y : Ω → Fld U} {A : Ω → Set ℂ}
    (h : letI := mΩ; GreenGiven P G Y (fun _ => 0) A) (φ : Test U) :
    AEMeasurable (fun ω => Y ω φ) P := by
  letI := mΩ
  let code (x : ℝ) (n : ℕ) := cis (((n:ℝ)+1)⁻¹*x)
  have hm : Measurable code := measurable_pi_iff.2 (fun n => by dsimp [code, cis]; fun_prop)
  let em := hm.measurableEmbedding injective_scaled_cis
  have hc (n : ℕ) : AEMeasurable (fun ω => code (Y ω φ) n) P := by
    let t : ℝ := ((n:ℝ)+1)⁻¹
    have hi : Integrable (fun ω => cis (Y ω (t • φ))) P := by
      by_contra hni
      have he := h.2.2 (t • φ)
      rw [condExp_of_not_integrable hni] at he
      obtain ⟨ω,hω⟩ := he.exists
      exact (Complex.exp_ne_zero _) hω.symm
    refine hi.aemeasurable.congr (Eventually.of_forall fun ω => ?_)
    change cis (Y ω (t • φ)) = cis (t*Y ω φ)
    rw [map_smul,smul_eq_mul]
  let g (n : ℕ) := (hc n).mk _
  have hg n := (hc n).measurable_mk
  have hge n := (hc n).ae_eq_mk
  let a (ω : Ω) (n : ℕ) := g n ω
  have ha : Measurable a := measurable_pi_iff.2 hg
  refine ⟨em.invFun ∘ a,em.measurable_invFun.comp ha,?_⟩
  filter_upwards [ae_all_iff.2 hge] with ω hω
  have he : a ω = code (Y ω φ) := funext fun n => (hω n).symm
  change Y ω φ = em.invFun (a ω)
  rw [he,em.leftInverse_invFun]

/-- A centered conditional Green field is an actual almost-everywhere
measurable distribution-valued random element. -/
theorem residual_aemeasurable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} {U : Window}
    {Y : Ω → Fld U} {A : Ω → Set ℂ}
    (h : letI := mΩ; GreenGiven P G Y (fun _ => 0) A) : AEMeasurable Y P := by
  letI := mΩ
  let code (T : Fld U) (j : ℕ × ℕ) := T (distGen U j)
  have hm : Measurable code := measurable_pi_iff.2 fun j => measurable_distOn_apply _
  let em := hm.measurableEmbedding (injective_distOn_pairings U)
  have hc (j : ℕ × ℕ) := residual_eval_aemeasurable h (distGen U j)
  let g (j : ℕ × ℕ) := (hc j).mk _
  have hg j := (hc j).measurable_mk
  have hge j := (hc j).ae_eq_mk
  let a (ω : Ω) (j : ℕ × ℕ) := g j ω
  have ha : Measurable a := measurable_pi_iff.2 hg
  refine ⟨em.invFun ∘ a,em.measurable_invFun.comp ha,?_⟩
  filter_upwards [ae_all_iff.2 hge] with ω hω
  have he : a ω = code (Y ω) := funext fun j => (hω j).symm
  change Y ω = em.invFun (a ω)
  rw [he,em.leftInverse_invFun]

end IGBlueprint.Lib.N25_5BankResidual
