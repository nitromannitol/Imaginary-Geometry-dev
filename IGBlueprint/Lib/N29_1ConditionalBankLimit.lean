import IGBlueprint.Lib.N29_1BankLimitLaw
import IGBlueprint.Lib.N21_3Incr
import IGBlueprint.Lib.N21_2

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- Center a Gaussian conditional character at a history-measurable conditional
mean before taking its unconditional real part. -/
theorem integral_centered_cos {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) {Y m V : Ω → ℝ} (a : ℝ)
    (hY : AEMeasurable Y P) (hm : AEStronglyMeasurable[G] m P)
    (hchar : P[fun ω => cis (a*Y ω) | G] =ᵐ[P]
      fun ω => charGaussian (a*m ω) (a^2*V ω)) :
    (∫ ω, Real.cos (a*(Y ω-m ω)) ∂P) =
      ∫ ω, Real.exp (-(a^2)*V ω/2) ∂P := by
  have hnorm (r : ℝ) : ‖cis r‖ = 1 := Complex.norm_exp_ofReal_mul_I r
  let f := fun ω => cis (a*Y ω)
  let g := fun ω => cis (-a*m ω)
  have hcis : Continuous cis := (Complex.continuous_ofReal.mul continuous_const).cexp
  have hf : Integrable f P := Integrable.of_bound
    (hcis.measurable.comp_aemeasurable (hY.const_mul _)).aestronglyMeasurable
    (C := 1) (Eventually.of_forall fun ω => by simp [f,hnorm])
  have hg : AEStronglyMeasurable[G] g P := hcis.comp_aestronglyMeasurable
    ((continuous_const.mul continuous_id).comp_aestronglyMeasurable hm)
  have hg0 : AEStronglyMeasurable[mΩ] g P := hg.mono hG
  have hfg : Integrable (fun ω => g ω*f ω) P := by
    refine Integrable.of_bound (hg0.mul hf.aestronglyMeasurable) (C := 1) ?_
    exact Eventually.of_forall fun ω => by simp [g,f,norm_mul,hnorm]
  have hpull := condExp_bilin_of_aestronglyMeasurable_left (m := G) (μ := P)
    (ContinuousLinearMap.mul ℝ ℂ) hg (g := f) (by simpa using hfg) hf
  have hpull' : P[fun ω => g ω*f ω | G] =ᵐ[P] fun ω => g ω*P[f | G] ω := by
    simpa using hpull
  have hce : P[fun ω => g ω*f ω | G] =ᵐ[P] fun ω => (Real.exp (-(a^2)*V ω/2) : ℂ) := by
    filter_upwards [hpull',hchar] with ω h1 h2
    rw [h1,h2]
    dsimp [g,cis,charGaussian]
    rw [← Complex.exp_add,Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have hI : ∫ ω, g ω*f ω ∂P = ∫ ω, (Real.exp (-(a^2)*V ω/2) : ℂ) ∂P := by
    exact (integral_condExp (f := fun ω => g ω*f ω) (μ := P) hG).symm.trans (integral_congr_ae hce)
  have hre := congrArg Complex.reCLM hI
  have hreal (ω : Ω) : (g ω*f ω).re = Real.cos (a*(Y ω-m ω)) := by
    dsimp [g,f]
    rw [← N21_2.cis_add,show -a*m ω+a*Y ω = a*(Y ω-m ω) by ring]
    exact Complex.exp_ofReal_mul_I_re _
  have hright : Integrable (fun ω => (Real.exp (-(a^2)*V ω/2) : ℂ)) P :=
    integrable_condExp.congr hce
  rw [← Complex.reCLM.integral_comp_comm hfg,← Complex.reCLM.integral_comp_comm hright] at hre
  change (∫ ω, (g ω*f ω).re ∂P) = ∫ ω, (Real.exp (-(a^2)*V ω/2) : ℂ).re ∂P at hre
  simpa only [hreal,Complex.ofReal_re] using hre

/-- If real bank-reading differences have convergent centered evaluations, and
their conditional Gaussian variances tend to zero, their limiting calibrated
difference vanishes almost surely. -/
theorem ae_conditional_bank_limit {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {Y M V : ℕ → Ω → ℝ} {x : Ω → ℝ}
    (hY : ∀ n, AEMeasurable (Y n) P) (hM : ∀ n, AEStronglyMeasurable[G] (M n) P)
    (hVm : ∀ n, AEMeasurable (V n) P) (hxm : AEMeasurable x P)
    (hV : ∀ n, ∀ᵐ ω ∂P, 0 ≤ V n ω)
    (hXlim : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω-M n ω) atTop (𝓝 (x ω)))
    (hVlim : ∀ᵐ ω ∂P, Tendsto (fun n => V n ω) atTop (𝓝 0))
    (hchar : ∀ k n : ℕ, let a := ((k : ℝ)+1)⁻¹
      P[fun ω => cis (a*Y n ω) | G] =ᵐ[P] fun ω => charGaussian (a*M n ω) (a^2*V n ω)) :
    ∀ᵐ ω ∂P, x ω = 0 := by
  have hM0 (n : ℕ) : AEStronglyMeasurable[mΩ] (M n) P := (hM n).mono hG
  refine ae_zero_of_gaussian_cos_limits (fun n => (hY n).sub (hM0 n).aemeasurable)
    hVm hxm hV hXlim hVlim ?_
  intro k n
  exact integral_centered_cos hG _ (hY n) (hM n) (hchar k n)

end IGBlueprint.Lib.N29_1
