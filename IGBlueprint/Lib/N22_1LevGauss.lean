import Mathlib

/-!
# Node 22.1, uniqueness: a measure whose Gaussian smoothing is Lebesgue measure

`eq_volume_of_smooth`: a measure on the line whose convolution with a centred Gaussian law is
Lebesgue measure is Lebesgue measure. The smoothing of `exp (-y² + A β y)` is a multiple of
`exp (-x² / A + β x)`, with `A = 1 + 2 v`. So the measure weighted by `exp (-x² / A)` has the
exponential moments of the weighted Lebesgue measure, which determine it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Lev

/-- the Gaussian weight with a linear term -/
def gw (a β x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-a * x ^ 2 + β * x))

theorem measurable_gw (a β : ℝ) : Measurable (gw a β) := by unfold gw; fun_prop

theorem gw_ne_zero (a β x : ℝ) : gw a β x ≠ 0 := by
  unfold gw; exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

theorem gw_ne_top (a β x : ℝ) : gw a β x ≠ ⊤ := ENNReal.ofReal_ne_top

/-- A shifted Gaussian integral. -/
theorem lintegral_sq {b : ℝ} (hb : 0 < b) (m : ℝ) :
    ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-b * (z + m) ^ 2)) = ENNReal.ofReal √(π / b) := by
  rw [lintegral_add_right_eq_self (fun z => ENNReal.ofReal (Real.exp (-b * z ^ 2))) m,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
      (Eventually.of_forall fun z => (Real.exp_pos _).le), integral_gaussian]

theorem lintegral_gw {a : ℝ} (ha : 0 < a) (β : ℝ) : ∫⁻ x, gw a β x < ⊤ := by
  have e : ∀ x, gw a β x = ENNReal.ofReal (Real.exp (β ^ 2 / (4 * a))) *
      ENNReal.ofReal (Real.exp (-a * (x + -(β / (2 * a))) ^ 2)) := fun x => by
    unfold gw
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    field_simp
    ring
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_sq ha]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- **The Gaussian smoothing of a Gaussian weight.** -/
theorem gauss_smooth (v : ℝ≥0) (β : ℝ) : ∃ K : ℝ≥0∞, K ≠ 0 ∧ K ≠ ⊤ ∧ ∀ x : ℝ,
    ∫⁻ z, gw 1 ((1 + 2 * v) * β) (x + z) ∂gaussianReal 0 v = K * gw (1 / (1 + 2 * v)) β x := by
  by_cases hv : v = 0
  · subst hv
    refine ⟨1, one_ne_zero, ENNReal.one_ne_top, fun x => ?_⟩
    rw [gaussianReal_zero_var, lintegral_dirac]
    simp
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  set A : ℝ := 1 + 2 * v with hA
  have hA0 : 0 < A := by positivity
  have hb : 0 < A / (2 * v) := by positivity
  refine ⟨ENNReal.ofReal ((√(2 * π * v))⁻¹ * Real.exp (A * β ^ 2 * v / 2)) *
    ENNReal.ofReal √(π / (A / (2 * v))), ?_, ?_, fun x => ?_⟩
  · exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hm : Measurable fun z => gw 1 (A * β) (x + z) :=
    (measurable_gw _ _).comp (measurable_const.add measurable_id)
  rw [gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm]
  have e : ∀ z : ℝ, (gaussianPDF 0 v * fun z => gw 1 (A * β) (x + z)) z =
      (ENNReal.ofReal ((√(2 * π * v))⁻¹ * Real.exp (A * β ^ 2 * v / 2)) * gw (1 / A) β x) *
        ENNReal.ofReal (Real.exp (-(A / (2 * v)) * (z + (2 * x - A * β) * v / A) ^ 2)) := fun z => by
    simp only [Pi.mul_apply, gaussianPDF, gaussianPDFReal, gw]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have q : -(z - 0) ^ 2 / (2 * v) + (-1 * (x + z) ^ 2 + A * β * (x + z)) =
        A * β ^ 2 * v / 2 + (-(1 / A) * x ^ 2 + β * x) +
          -(A / (2 * v)) * (z + (2 * x - A * β) * v / A) ^ 2 := by
      have hAv : (v : ℝ) = (A - 1) / 2 := by rw [hA]; ring
      have hA1 : A - 1 ≠ 0 := by rw [hA]; simpa using hv0.ne'
      rw [hAv]
      field_simp
      ring
    rw [mul_assoc (√(2 * π * v))⁻¹ (Real.exp _) (Real.exp _), ← Real.exp_add, q, Real.exp_add,
      Real.exp_add]
    ring
  simp only [e]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_sq hb]
  ring

/-- **A measure with Lebesgue Gaussian smoothing is Lebesgue measure.** -/
theorem eq_volume_of_smooth {ν : Measure ℝ} (v : ℝ≥0)
    (h : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ x, ∫⁻ z, g (x + z) ∂gaussianReal 0 v ∂ν = ∫⁻ x, g x) : ν = volume := by
  set a : ℝ := 1 / (1 + 2 * v) with ha
  have ha0 : 0 < a := by positivity
  have hvol : ∀ g : ℝ → ℝ≥0∞, Measurable g →
      ∫⁻ x, ∫⁻ z, g (x + z) ∂gaussianReal 0 v = ∫⁻ x, g x := fun g hg => by
    rw [lintegral_lintegral_swap (f := fun x z => g (x + z)) (hg.comp measurable_add).aemeasurable]
    simp only [lintegral_add_right_eq_self, lintegral_const, measure_univ, mul_one]
  have h1 : ∀ β, ∫⁻ x, gw a β x ∂ν = ∫⁻ x, gw a β x := fun β => by
    obtain ⟨K, hK0, hKt, hK⟩ := gauss_smooth v β
    have e1 := h _ (measurable_gw 1 ((1 + 2 * v) * β))
    rw [← hvol _ (measurable_gw 1 ((1 + 2 * v) * β))] at e1
    simp only [hK] at e1
    rw [lintegral_const_mul _ (measurable_gw _ _), lintegral_const_mul _ (measurable_gw _ _)] at e1
    exact (ENNReal.mul_right_inj hK0 hKt).1 e1
  have hexp : ∀ (μ : Measure ℝ) (t : ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (t * x))
      ∂μ.withDensity (gw a 0) = ∫⁻ x, gw a t x ∂μ := fun μ t => by
    rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gw _ _) (by fun_prop)]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, gw]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have hint : ∀ μ : Measure ℝ, (∀ β, ∫⁻ x, gw a β x ∂μ = ∫⁻ x, gw a β x) → ∀ t,
      Integrable (fun x => Real.exp (t * id x)) (μ.withDensity (gw a 0)) := fun μ hμ t => by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.exp_pos _).le)]
    simp only [id]
    rw [hexp, hμ]
    exact lintegral_gw ha0 t
  have hfin : ∀ μ : Measure ℝ, (∀ β, ∫⁻ x, gw a β x ∂μ = ∫⁻ x, gw a β x) →
      IsFiniteMeasure (μ.withDensity (gw a 0)) := fun μ hμ =>
    isFiniteMeasure_withDensity (by rw [hμ]; exact (lintegral_gw ha0 0).ne)
  have f1 := hfin ν h1
  have f2 := hfin volume fun _ => rfl
  have hmgf : mgf id (ν.withDensity (gw a 0)) = mgf id ((volume : Measure ℝ).withDensity (gw a 0)) := by
    funext t
    unfold mgf
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (Real.exp_pos _).le)
        (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (Real.exp_pos _).le)
        (by fun_prop)]
    simp only [id]
    rw [hexp, hexp, h1]
  have hset : integrableExpSet id (ν.withDensity (gw a 0)) = univ :=
    eq_univ_of_forall fun t => hint ν h1 t
  have hz : ν.withDensity (gw a 0) = 0 ↔ (volume : Measure ℝ).withDensity (gw a 0) = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero,
      withDensity_apply _ MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, Measure.restrict_univ, h1]
  have hc := eqOn_complexMGF_of_mgf' hmgf hz
  rw [hset, interior_univ] at hc
  have heq : ν.withDensity (gw a 0) = (volume : Measure ℝ).withDensity (gw a 0) :=
    Measure.ext_of_complexMGF_id_eq (funext fun z => hc (mem_univ z.re))
  rw [← withDensity_inv_same (μ := ν) (measurable_gw a 0)
      (Eventually.of_forall fun x => gw_ne_zero _ _ x)
      (Eventually.of_forall fun x => gw_ne_top _ _ x), heq,
    withDensity_inv_same (measurable_gw a 0) (Eventually.of_forall fun x => gw_ne_zero _ _ x)
      (Eventually.of_forall fun x => gw_ne_top _ _ x)]

end IGBlueprint.Lib.N22_1Lev
