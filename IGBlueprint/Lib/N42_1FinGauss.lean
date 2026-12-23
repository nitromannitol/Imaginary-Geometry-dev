import IGBlueprint.Lib.N42_1FinCov
import IGBlueprint.Lib.N42_1FinCond

/-!
# Node 42.1: fields with Gaussian characters

* `law_of_char`, `memLp_of_char`, `var_of_char`: a real variable whose characters are Gaussian.
* `GaussOn κ V h`: every test of `h` has the Gaussian character with the Green variance of `V`.
* `GaussOn.eLp`: the `L²` distance of two centred tests is the Green form of the difference.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N4_5L

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ]

theorem law_of_char {X : Ω → ℝ} (hX : AEMeasurable X κ) {m v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t : ℝ, ∫ ω, cis (t * X ω) ∂κ = charGaussian (t * m) (t ^ 2 * v)) :
    κ.map X = gaussianReal m v.toNNReal := by
  have : IsProbabilityMeasure (κ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_gaussianReal,
    integral_map hX (by fun_prop)]
  have h1 := h t
  simp only [cis] at h1
  have h2 : ∀ ω, Complex.exp ((t : ℂ) * (X ω : ℂ) * Complex.I) =
      Complex.exp (((t * X ω : ℝ) : ℂ) * Complex.I) := fun ω => by push_cast; rfl
  simp_rw [h2, h1, charGaussian]
  congr 1
  rw [Real.coe_toNNReal v hv]
  push_cast
  ring

theorem memLp_of_char {X : Ω → ℝ} (hX : AEMeasurable X κ) {m v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t : ℝ, ∫ ω, cis (t * X ω) ∂κ = charGaussian (t * m) (t ^ 2 * v)) : MemLp X 2 κ := by
  have h1 : MemLp id 2 (κ.map X) := by
    rw [law_of_char hX hv h]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff aestronglyMeasurable_id hX).1 h1

theorem mean_of_char' {X : Ω → ℝ} (hX : AEMeasurable X κ) {m v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t : ℝ, ∫ ω, cis (t * X ω) ∂κ = charGaussian (t * m) (t ^ 2 * v)) : ∫ ω, X ω ∂κ = m := by
  have h1 : ∫ x, id x ∂(κ.map X) = m := by
    rw [law_of_char hX hv h]
    exact integral_id_gaussianReal
  rwa [integral_map hX aestronglyMeasurable_id] at h1

theorem var_of_char {X : Ω → ℝ} (hX : AEMeasurable X κ) {m v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t : ℝ, ∫ ω, cis (t * X ω) ∂κ = charGaussian (t * m) (t ^ 2 * v)) :
    eLpNorm (fun ω => X ω - m) 2 κ = ENNReal.ofReal (Real.sqrt v) := by
  have h1 : eLpNorm (fun x : ℝ => x - m) 2 (κ.map X) = ENNReal.ofReal (Real.sqrt v) := by
    rw [law_of_char hX hv h]
    have hmem : MemLp (fun x : ℝ => x - m) 2 (gaussianReal m v.toNNReal) :=
      (memLp_id_gaussianReal 2).sub (memLp_const m)
    have hvar : ∫ x, (x - m) ^ 2 ∂(gaussianReal m v.toNNReal) = v := by
      have := variance_id_gaussianReal (μ := m) (v := v.toNNReal)
      rw [variance_eq_integral measurable_id.aemeasurable] at this
      simpa [integral_id_gaussianReal, Real.coe_toNNReal v hv] using this
    rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    have h2 : ∫ x : ℝ, ‖x - m‖ ^ (2 : ℝ≥0∞).toReal ∂(gaussianReal m v.toNNReal) = v := by
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) hvar
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [h2, Real.sqrt_eq_rpow]
    simp
  rwa [eLpNorm_map_measure (by fun_prop) hX] at h1

/-- Every test has a Gaussian character with the Green variance of `V`. -/
def GaussOn (κ : Measure Ω) (V : Set ℂ) (h : Ω → HField) : Prop :=
  ∀ φ : HTest, ∫ ω, cis (h ω φ) ∂κ = charGaussian (∫ ω, h ω φ ∂κ) (gc V φ φ)

namespace GaussOn

variable {V : Set ℂ} {h : Ω → HField}

theorem gc_smul (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (t : ℝ) (φ : HTest) :
    gc V (t • φ) (t • φ) = t ^ 2 * gc V φ φ := by
  rw [cov_sq hV hVH, cov_sq hV hVH, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

omit [IsProbabilityMeasure κ] in
theorem char_smul (hG : GaussOn κ V h) (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H) (φ : HTest) (t : ℝ) :
    ∫ ω, cis (t * h ω φ) ∂κ = charGaussian (t * ∫ ω, h ω φ ∂κ) (t ^ 2 * gc V φ φ) := by
  have h1 := hG (t • φ)
  rw [gc_smul hV hVH] at h1
  simpa [map_smul, smul_eq_mul, integral_const_mul] using h1

theorem memLp (hG : GaussOn κ V h) (hh : Measurable h) (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H)
    (φ : HTest) : MemLp (fun ω => h ω φ) 2 κ :=
  memLp_of_char ((LQGMetric.measurable_distOn_apply φ).comp hh).aemeasurable (cov_nonneg hV hVH φ)
    (hG.char_smul hV hVH φ)

theorem eLp (hG : GaussOn κ V h) (hh : Measurable h) (hV : IsOpen V) (hVH : V ⊆ IGBlueprint.H)
    (φ : HTest) :
    eLpNorm (fun ω => h ω φ - ∫ ω, h ω φ ∂κ) 2 κ = ENNReal.ofReal (Real.sqrt (gc V φ φ)) :=
  var_of_char ((LQGMetric.measurable_distOn_apply φ).comp hh).aemeasurable (cov_nonneg hV hVH φ)
    (hG.char_smul hV hVH φ)

end GaussOn

end IGBlueprint.Lib.N42_1Fin
