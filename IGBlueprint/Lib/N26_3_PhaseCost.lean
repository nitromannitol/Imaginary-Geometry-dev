import IGBlueprint.Lib.N26_3_Types
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! 26.3: the mean error of a phase predicted by a conditional character. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem phase_cost {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y V : Ω → ℂ} {v : Ω → ℝ} {d : ℝ}
    (hY : AEMeasurable Y P) (h1 : ∀ᵐ x ∂P, ‖Y x‖ = 1)
    (h2 : ∀ᵐ x ∂P, ‖V x‖ = 1) (hd : 0 ≤ d) (hv : ∀ᵐ x ∂P, v x ≤ d^2)
    (G : MeasurableSpace Ω) (hle : G ≤ mΩ) :
    letI := mΩ
    AEStronglyMeasurable[G] V P →
    (condExp G P Y =ᵐ[P] fun x => Real.exp (-(v x)/2) • V x) →
    (∫ x, ‖Y x - V x‖ ∂P) ≤ d := by
  intro hV hc
  letI : MeasurableSpace Ω := mΩ
  have hVm : AEStronglyMeasurable V P := hV.mono hle
  have hYm : AEStronglyMeasurable Y P := hY.aestronglyMeasurable
  have hYi : Integrable Y P := Integrable.of_bound hYm 1 (h1.mono fun x h => h.le)
  have hZm : AEStronglyMeasurable (fun x => inner ℝ (V x) (Y x)) P := hVm.inner hYm
  have hZi : Integrable (fun x => inner ℝ (V x) (Y x)) P := by
    refine Integrable.of_bound hZm 1 ?_
    filter_upwards [h1, h2] with x hx1 hx2
    exact (norm_inner_le_norm _ _).trans (by rw [hx1, hx2, mul_one])
  have hpull : condExp G P (fun x => inner ℝ (V x) (Y x)) =ᵐ[P]
      fun x => inner ℝ (V x) (condExp G P Y x) :=
    condExp_bilin_of_aestronglyMeasurable_left (innerSL ℝ) hV hZi hYi
  have hlow : ∀ᵐ x ∂P, 1 - d^2 / 2 ≤ condExp G P (fun x => inner ℝ (V x) (Y x)) x := by
    filter_upwards [hpull, hc, h2, hv] with x hx hcx hx2 hxv
    rw [hx, hcx, real_inner_smul_right, real_inner_self_eq_norm_sq, hx2]
    have h3 := Real.add_one_le_exp (-(v x) / 2)
    nlinarith
  have hZlow : 1 - d^2 / 2 ≤ ∫ x, inner ℝ (V x) (Y x) ∂P := by
    rw [← integral_condExp hle (f := fun x => inner ℝ (V x) (Y x))]
    have h3 := integral_mono_ae (integrable_const (1 - d^2 / 2)) integrable_condExp hlow
    simpa using h3
  have hRm : AEStronglyMeasurable (fun x => ‖Y x - V x‖) P := (hYm.sub hVm).norm
  have hRi : Integrable (fun x => ‖Y x - V x‖) P := by
    refine Integrable.of_bound hRm 2 ?_
    filter_upwards [h1, h2] with x hx1 hx2
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by rw [hx1, hx2]; norm_num)
  have hsq : (fun x => ‖Y x - V x‖^2) =ᵐ[P] fun x => 2 - 2 * inner ℝ (V x) (Y x) := by
    filter_upwards [h1, h2] with x hx1 hx2
    rw [norm_sub_sq_real, hx1, hx2, real_inner_comm (V x) (Y x)]
    ring
  have hR2i : Integrable (fun x => ‖Y x - V x‖^2) P :=
    (integrable_congr hsq).2 ((integrable_const 2).sub (hZi.const_mul 2))
  have hR2 : ∫ x, ‖Y x - V x‖^2 ∂P ≤ d^2 := by
    rw [integral_congr_ae hsq, integral_sub (integrable_const 2) (hZi.const_mul 2),
      integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    linarith
  set m := ∫ x, ‖Y x - V x‖ ∂P with hm
  have hm0 : 0 ≤ m := integral_nonneg fun x => norm_nonneg _
  have hvar : 0 ≤ ∫ x, (‖Y x - V x‖ - m)^2 ∂P := integral_nonneg fun x => sq_nonneg _
  have hexp : ∫ x, (‖Y x - V x‖ - m)^2 ∂P = (∫ x, ‖Y x - V x‖^2 ∂P) - m^2 := by
    have e : (fun x => (‖Y x - V x‖ - m)^2) =
        fun x => (‖Y x - V x‖^2 - 2 * m * ‖Y x - V x‖) + m^2 := by
      funext x
      ring
    have i1 : Integrable (fun x => ‖Y x - V x‖^2 - 2 * m * ‖Y x - V x‖) P :=
      hR2i.sub (hRi.const_mul (2 * m))
    rw [e, integral_add i1 (integrable_const _),
      integral_sub hR2i (hRi.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul, ← hm]
    ring
  have hfin : m^2 ≤ d^2 := by
    rw [hexp] at hvar
    linarith
  exact (sq_le_sq₀ hm0 hd).1 hfin

end IGBlueprint.Lib.N26_3
