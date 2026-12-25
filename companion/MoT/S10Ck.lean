import MoT.S10Ci
import MoT.S10Cj

/-!
# S10, comparison, part k: almost sure convergence of `lenSeq` for a free field

For each continuous compactly supported `f`: a.s. `∫ f d(lenSeq γ G j) → cL γ · ∫ f d(qBoundaryMeasure γ (smp G))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open QuantumZipper (IsAdmissibleH Hbar neumannH kernelCov foldedCircle radius bdryApprox qBoundaryMeasure IsVagueLimitR)
open QuantumZipper.BdryExist (bU bDens zField)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

namespace MoT.S10

theorem continuous_lenDens (γ : ℝ) (h : HField) : Continuous fun p : ℝ × ℝ => lenDens γ h p.1 p.2 := by
  have h1 := continuous_ed h
  have h2 : Continuous fun p : ℝ × ℝ => Real.exp (-(γ ^ 2 / 4) * (p.1 + logEnergy (evenPart edgeBump))) *
    Real.exp (γ / 2 * h (edT p.1 p.2)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_fst.add continuous_const))).mul
      (Real.continuous_exp.comp (continuous_const.mul h1))
  exact h2

theorem lenDens_pos (γ : ℝ) (h : HField) (s x : ℝ) : 0 < lenDens γ h s x :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

/-- `lenApp` integrates like its density. -/
theorem integral_lenApp (γ : ℝ) (h : HField) {n : ℕ} (f : ℝ → ℝ) :
    ∫ x, f x ∂lenApp γ h n = ∫ x, f x * ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x) := by
  have hc : Continuous fun x => (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x := by
    refine continuous_const.mul ?_
    have h1 : Continuous (Function.uncurry fun (x s : ℝ) => lenDens γ h s x) :=
      (continuous_lenDens γ h).comp continuous_swap
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 _ _
  have h0 : ∀ x, 0 ≤ (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x := fun x =>
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      fun s _ => (lenDens_pos γ h s x).le)
  have hme : Measurable fun x => ENNReal.ofReal ((n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), lenDens γ h s x) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  unfold lenApp
  rw [integral_withDensity_eq_integral_toReal_smul hme (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (ENNReal.ofReal _).toReal • f x = _
  rw [ENNReal.toReal_ofReal (h0 x), smul_eq_mul, mul_comm]

/-- Exchange of the average in scale. -/
theorem integral_lenApp_swap (γ : ℝ) (h : HField) {n : ℕ} {f : ℝ → ℝ} (hf : Continuous f) {S : Set ℝ}
    (hS : IsCompact S) (hfS : ∀ t ∉ S, f t = 0) :
    ∫ x, f x ∂lenApp γ h n = (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), ∫ t in S, f t * lenDens γ h s t := by
  have hle : (n : ℝ) ≤ 2 * n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hc : Continuous fun p : ℝ × ℝ => f p.1 * lenDens γ h p.2 p.1 :=
    (hf.comp continuous_fst).mul ((continuous_lenDens γ h).comp continuous_swap)
  have hi : Integrable (Function.uncurry fun (x s : ℝ) => f x * lenDens γ h s x)
      ((volume.restrict S).prod (volume.restrict (Ioc (n : ℝ) (2 * n)))) := by
    rw [Measure.prod_restrict]
    have h1 : IntegrableOn (Function.uncurry fun (x s : ℝ) => f x * lenDens γ h s x) (S ×ˢ Icc (n : ℝ) (2 * n))
        (volume.prod volume) := by
      have h2 : Continuous (Function.uncurry fun (x s : ℝ) => f x * lenDens γ h s x) := hc
      exact h2.continuousOn.integrableOn_compact (hS.prod isCompact_Icc)
    exact h1.mono_set (prod_mono le_rfl Ioc_subset_Icc_self)
  rw [integral_lenApp, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
    (fun t ht => by rw [hfS t ht, zero_mul]), intervalIntegral.integral_of_le hle,
    ← integral_integral_swap hi, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show f x * _ = (n : ℝ)⁻¹ * ∫ s in Ioc (n : ℝ) (2 * n), f x * lenDens γ h s x
  rw [integral_const_mul, intervalIntegral.integral_of_le hle]; ring

/-- The constant between the two normalizations. -/
def cL (γ : ℝ) : ℝ := Real.exp (γ ^ 2 / 4 * (K0 / 2 - logEnergy (evenPart edgeBump)))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

omit [MeasurableSpace Ω] in
theorem lenDens_edD (γ R s t : ℝ) (ω : Ω) : lenDens γ (G ω) s t =
    cL γ * Real.exp (γ / 2 * smp (G ω) (pn R)) * edD γ G R s t ω := by
  have h : lenDens γ (G ω) s t = Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart edgeBump))) *
    Real.exp (γ / 2 * G ω (edT s t)) := rfl
  rw [h, cL, edD, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

omit [MeasurableSpace Ω] in
theorem continuous_edD (γ R : ℝ) (ω : Ω) : Continuous fun p : ℝ × ℝ => edD γ G R p.1 p.2 ω := by
  have h1 := continuous_ed (G ω)
  unfold edD
  exact Real.continuous_exp.comp ((continuous_const.mul (continuous_fst.add continuous_const)).add
    (continuous_const.mul (h1.sub continuous_const)))

theorem meas_edD (hm : Measurable G) (γ R : ℝ) :
    Measurable fun q : (ℝ × Ω) × ℝ => edD γ G R q.1.1 q.2 q.1.2 := by
  have h1 : Measurable fun q : (ℝ × Ω) × ℝ => (((q.1.1, q.2) : ℝ × ℝ), G q.1.2) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      (hm.comp (measurable_snd.comp measurable_fst))
  have h2 : Measurable fun q : (ℝ × Ω) × ℝ => G q.1.2 (edT q.1.1 q.2) := measurable_ed.comp h1
  have h3 : Measurable fun q : (ℝ × Ω) × ℝ => smp (G q.1.2) (pn R) :=
    ((measurable_smp _).comp hm).comp (measurable_snd.comp measurable_fst)
  unfold edD
  exact ((((measurable_fst.comp measurable_fst).add_const _).const_mul _).add ((h2.sub h3).const_mul _)).exp

/-- **Almost sure convergence for one test function.** -/
theorem ae_len_one (hG : IsFree hWin kerH P G) (hm : Measurable G) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2)
    {f : ℝ → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    ∀ᵐ ω ∂P, Tendsto (fun j => ∫ x, f x ∂lenSeq γ (G ω) j) atTop
      (𝓝 (cL γ * ∫ x, f x ∂qBoundaryMeasure γ (smp (G ω)))) := by
  have := hG.prob
  have hX := smp_free hG hm
  obtain ⟨N, hN⟩ := hcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set S := closedBall (0 : ℝ) N with hSd
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hfS : ∀ t ∉ S, f t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (hN h)
  set R := |N| + 1 with hR
  have hSR : ∀ t ∈ S, |t| + 1 ≤ R := fun t ht => by
    have h := mem_closedBall_zero_iff.1 ht
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self N]
  have hR1 : 1 ≤ R := by rw [hR]; linarith [abs_nonneg N]
  obtain ⟨C, c, -, hc, H⟩ := rate hG hm hγ hγ2 hSc.isClosed.measurableSet hSc.measure_lt_top hSR hR1 hf hcs hfS
  set J : ℝ × Ω → ℝ := fun p => ∫ t in S, f t * edD γ G R p.1 t p.2 with hJ
  set I : Ω → ℝ := fun ω => ∫ t, f t ∂qBoundaryMeasure γ (zField (fun ω => smp (G ω)) R ω) with hI
  have hJm : Measurable J := by
    have h1 : Measurable fun q : (ℝ × Ω) × ℝ => f q.2 * edD γ G R q.1.1 q.2 q.1.2 :=
      (hf.measurable.comp measurable_snd).mul (meas_edD hm γ R)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  have hIm : AEMeasurable I P := by
    have h1 := (H 0 le_rfl).1.aemeasurable
    have h2 : Measurable fun ω => J (0, ω) := hJm.comp (measurable_const.prodMk measurable_id)
    refine (h2.aemeasurable.sub h1).congr (ae_of_all _ fun ω => ?_)
    show J (0, ω) - (J (0, ω) - I ω) = I ω
    ring
  have hae := hIm.ae_eq_mk
  have hF : Measurable fun p : ℝ × Ω => J p - hIm.mk I p.2 := hJm.sub (hIm.measurable_mk.comp measurable_snd)
  have havg := ae_avg (P := P) (C := C) hF hc fun s hs => by
    obtain ⟨h1, h2⟩ := H s hs
    have h3 : ∫⁻ ω, ‖J (s, ω) - hIm.mk I ω‖ₑ ∂P = ∫⁻ ω, ‖J (s, ω) - I ω‖ₑ ∂P :=
      lintegral_congr_ae (hae.mono fun ω h => by simp only; rw [h])
    simp only
    rw [h3, ← ofReal_integral_norm_eq_lintegral_enorm h1]
    exact ENNReal.ofReal_le_ofReal h2
  filter_upwards [havg, hae, QuantumZipper.BdryExist.ae_bdryApprox_eq_smul hX γ R,
    QuantumZipper.BdryExist.ae_isVagueLimitR_qBoundaryMeasure_zField hX hγ hγ2 R] with ω h1 h2 h3 h4
  set p := smp (G ω) (pn R) with hp
  have hEm : Real.exp (γ / 2 * p) ≠ 0 := (Real.exp_pos _).ne'
  -- the measure of the sample
  have hq : qBoundaryMeasure γ (smp (G ω)) = ENNReal.ofReal (Real.exp (γ / 2 * p)) •
      qBoundaryMeasure γ (zField (fun ω => smp (G ω)) R ω) := by
    refine QuantumZipper.qBoundaryMeasure_eq ?_
    have h5 := QuantumZipper.BdryVague.IsVagueLimitR.const_smul h4
      (c := ENNReal.ofReal (Real.exp (γ / 2 * p))) ENNReal.ofReal_ne_top
    have e : (fun k => ENNReal.ofReal (Real.exp (γ / 2 * p)) • bdryApprox γ (zField (fun ω => smp (G ω)) R ω) k) =
        bdryApprox γ (smp (G ω)) := by
      funext k; rw [h3 k, hp, pn, Complex.ofReal_zero]
    rwa [e] at h5
  have hcJ : Continuous fun s => J (s, ω) := by
    have h5 : Continuous (Function.uncurry fun (s t : ℝ) => f t * edD γ G R s t ω) :=
      (hf.comp continuous_snd).mul (continuous_edD γ R ω)
    exact continuous_parametric_integral_of_continuous h5 hSc
  have key : ∀ j : ℕ, ∫ x, f x ∂lenSeq γ (G ω) j = cL γ * Real.exp (γ / 2 * p) *
      (((2 ^ j : ℕ) : ℝ)⁻¹ * (∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), (J (s, ω) - hIm.mk I ω)) + I ω) := by
    intro j
    have hn : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    rw [lenSeq, integral_lenApp_swap γ (G ω) hf hSc hfS, intervalIntegral.integral_sub
      (hcJ.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const, h2, smul_eq_mul]
    have e1 : ∀ s, ∫ t in S, f t * lenDens γ (G ω) s t = cL γ * Real.exp (γ / 2 * p) * J (s, ω) := by
      intro s
      rw [hJ, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      show f t * lenDens γ (G ω) s t = _
      rw [lenDens_edD γ R s t ω]; ring
    simp_rw [e1]
    rw [intervalIntegral.integral_const_mul]
    field_simp
    ring
  have h5 := ((h1.add_const (I ω)).const_mul (cL γ * Real.exp (γ / 2 * p)))
  rw [zero_add] at h5
  have h6 : cL γ * ∫ x, f x ∂qBoundaryMeasure γ (smp (G ω)) = cL γ * Real.exp (γ / 2 * p) * I ω := by
    rw [hq, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]; ring
  rw [h6]
  refine h5.congr fun j => ?_
  exact (key j).symm

end MoT.S10
