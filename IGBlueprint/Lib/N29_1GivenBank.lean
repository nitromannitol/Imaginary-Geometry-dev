import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N29_2TestEvaluation
import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.N25_2Pin
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N29_1
open IGBlueprint LQGMetric

/-- A bounded jointly measurable test of observed history and fresh output can
be integrated using its specified conditional kernel. -/
theorem integral_given_bounded {Ω X Y : Type} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {f : X × Y → ℝ} (hf : Measurable f)
    (hb : ∀ z, ‖f z‖ ≤ 1) {v : X → ℝ}
    (hv : ∀ᵐ x ∂P.map F, (∫ y, f (x,y) ∂K x) = v x) :
    AEMeasurable (v ∘ F) P ∧
      (∫ ω, f (F ω,G ω) ∂P) = ∫ ω, v (F ω) ∂P := by
  obtain ⟨κ,hκ,hκK,hFG⟩ := N1_1.map_pair_eq_compProd hG
  letI := hκ
  haveI : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff hG.1).2 inferInstance
  let g := fun x => ∫ y, f (x,y) ∂κ x
  have hgm : Measurable g := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  have hgv : g =ᵐ[P.map F] v := by
    filter_upwards [hκK,hv] with x hx hy
    change (∫ y, f (x,y) ∂κ x) = v x
    rwa [hx]
  have he : g ∘ F =ᵐ[P] v ∘ F := ae_of_ae_map hG.1 (p := fun x => g x = v x) hgv
  refine ⟨(hgm.comp_aemeasurable hG.1).congr he,?_⟩
  rw [← integral_map (hG.1.prodMk hG.2.1) hf.aestronglyMeasurable,hFG,
    Measure.integral_compProd (Integrable.of_bound hf.aestronglyMeasurable (C := 1)
      (Eventually.of_forall hb)),integral_map hG.1 hgm.aestronglyMeasurable]
  exact integral_congr_ae he

/-- The real representative evaluation of a mass-zero test is independent of
the removed multiple of the quotient period. -/
theorem rep_reduce_apply_mass_zero {U : Window} (hU : (points U).Nonempty)
    {r : ℝ} (hr : 0 < r) (H : Fld U) {φ : Test U} (hφ : mass φ = 0) :
    (reduceField r H).rep φ = H φ := by
  rw [N25_2Pin.rep_reduce hU hr,N25_2Pin.canon,N25_2Pin.shift_apply,hφ,mul_zero,add_zero]

theorem measurable_rep_window {U : Window} (hU : (points U).Nonempty)
    {r : ℝ} (hr : 0 < r) : Measurable (fun y : ModField U r => y.rep) := by
  intro B hB
  change MeasurableSet (reduceField r ⁻¹' ((fun y : ModField U r => y.rep) ⁻¹' B))
  convert N25_2Pin.measurable_canon (V := U) r hB using 1
  ext H
  simp only [mem_preimage,N25_2Pin.rep_reduce hU hr]

/-- Centered real Gaussian cosines at arbitrary real frequencies. -/
theorem gff_integral_centered_cos {U : Window} {P : Measure (Fld U)} {m : ℂ → ℝ}
    (hG : GFF P id m) (φ : Test U) (a : ℝ) :
    (∫ g, Real.cos (a*(g φ-∫ z, m z*φ z)) ∂P) =
      Real.exp (-a^2*greenCov (points U) φ φ/2) := by
  haveI := hG.1
  let X := fun g : Fld U => g φ-∫ z, m z*φ z
  have hX := hG.2.2.gaussian.hasGaussianLaw_eval φ
  have h0 : ∫ g, X g ∂P = 0 := hG.2.2.centered φ
  have hXm : AEMeasurable X P := (hG.2.2.measurable φ).aemeasurable
  have hcov : Var[X; P] = greenCov (points U) φ φ := by
    rw [← covariance_self hXm]
    exact hG.2.2.covariance_eq φ φ
  have hscale : ∫ g, a*X g ∂P = 0 := by rw [integral_const_mul,h0,mul_zero]
  have hc := InteractingSLE.GFF.integral_exp_I_mul_of_hasGaussianLaw
    (show HasGaussianLaw (fun g => a*X g) P from hX.fun_smul a) hscale
  rw [variance_const_mul,hcov] at hc
  have hi : Integrable (fun g => Complex.exp (Complex.I * (a*X g : ℝ))) P := by
    apply Integrable.of_bound
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp ((hG.2.2.measurable φ).const_mul a)).const_mul Complex.I)).aestronglyMeasurable (C := 1)
    exact Eventually.of_forall fun g => by
      change ‖Complex.exp (Complex.I * ((a*X g : ℝ) : ℂ))‖ ≤ 1
      rw [mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I]
  have hh := congrArg Complex.reCLM hc
  rw [← Complex.reCLM.integral_comp_comm hi] at hh
  change (∫ g, (Complex.exp (Complex.I * (a*X g : ℝ))).re ∂P) = _ at hh
  simp only [Complex.ofReal_re,mul_comm Complex.I,Complex.exp_ofReal_mul_I_re] at hh
  change (∫ g, Real.cos (a*X g) ∂P) = _
  rw [hh]
  change Real.exp (-(1/2)*(a^2*greenCov (points U) φ φ)) = _
  congr 1
  ring

/-- The truncated absolute centered evaluation is bounded by one and by its
Gaussian standard deviation. -/
theorem gff_centered_truncated_bound {U : Window} {P : Measure (Fld U)} {m : ℂ → ℝ}
    (hG : GFF P id m) (φ : Test U) :
    0 ≤ (∫ g, min 1 |g φ-∫ z, m z*φ z| ∂P) ∧
      (∫ g, min 1 |g φ-∫ z, m z*φ z| ∂P) ≤
        min 1 (Real.sqrt (greenCov (points U) φ φ)) := by
  haveI := hG.1
  let X := fun g : Fld U => g φ-∫ z, m z*φ z
  have hX := hG.2.2.gaussian.hasGaussianLaw_eval φ
  have h0 : ∫ g, X g ∂P = 0 := hG.2.2.centered φ
  have hXm : AEMeasurable X P := (hG.2.2.measurable φ).aemeasurable
  have hcov : Var[X; P] = greenCov (points U) φ φ := by
    rw [← covariance_self hXm]
    exact hG.2.2.covariance_eq φ φ
  have hI : Integrable (fun g => min 1 |X g|) P := by
    refine Integrable.of_bound (measurable_const.min (hG.2.2.measurable φ).abs).aestronglyMeasurable
      (C := 1) (Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min (by norm_num) (abs_nonneg _))]
    exact min_le_left _ _
  refine ⟨integral_nonneg fun _ => le_min (by norm_num) (abs_nonneg _), le_min ?_ ?_⟩
  · have hh := integral_mono hI (integrable_const (1 : ℝ)) (fun _ => min_le_left _ _)
    simpa using hh
  · have hL : MemLp X 2 P := hX.memLp_two
    have hA : MemLp (fun g => |X g|) 2 P := hL.abs
    have hVar := variance_nonneg (fun g => |X g|) P
    rw [variance_eq_sub hA] at hVar
    have hVX := variance_eq_sub hL
    rw [h0,zero_pow (by norm_num : (2 : ℕ) ≠ 0),sub_zero,hcov] at hVX
    have he : (fun g => |X g|) ^ 2 = X ^ 2 := funext fun g => sq_abs _
    rw [he,← hVX] at hVar
    have hsq : (∫ g, |X g| ∂P)^2 ≤ greenCov (points U) φ φ := sub_nonneg.mp hVar
    have hbound : (∫ g, |X g| ∂P) ≤ Real.sqrt (greenCov (points U) φ φ) := Real.le_sqrt_of_sq_le hsq
    exact (integral_mono hI (show Integrable (fun g => |X g|) P from hX.integrable.abs)
      (fun _ => min_le_right _ _)).trans hbound

end IGBlueprint.Lib.N29_1
