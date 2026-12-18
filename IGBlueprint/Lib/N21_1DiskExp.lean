import IGBlueprint.Lib.N21_1DiskIto

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open InteractingSLE.Sec2.Assembly (enc)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The coded tested integrand is jointly measurable in the entire
radial sample and real time. -/
theorem measurable_diskIntegrand_uncurry (hX : Measurable X) (N : ℕ) (φ : DiskTest) :
    Measurable fun p : Ω × ℝ => diskIntegrand N X φ p.1 p.2 := by
  have hW : Measurable fun ω => (X ω).W :=
    Measurable.of_eval fun t => (IGBlueprint.Lib.RadTransfer.measurable_W t).comp hX
  have hG : MeasurableSet {p : Ω × ℝ | radialValidityEvent N (X p.1)} :=
    measurableSet_setOfPred.2 ((measurable_radialValidityEvent N).comp (hX.comp measurable_fst))
  unfold diskIntegrand
  exact Measurable.ite (hG.inter (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      (IGBlueprint.Lib.OneUnique.measurable_life.comp (hX.comp measurable_fst))))
    ((measurable_diskTestPoissonRead φ).comp (((IGBlueprint.Lib.OneStrong.measurable_enc.comp hW).comp measurable_fst).prodMk
      (continuous_real_toNNReal.measurable.comp measurable_snd))) measurable_const

/-- The remaining covariance is read through a time integral, including
at infinite stops, without a measurable parametrization of the trace. -/
def diskVCov (N : ℕ) (X : Ω → Radial) (τ : Ω → ℝ≥0∞) (φ ψ : DiskTest) (ω : Ω) : ℝ :=
  greenCov D φ ψ-∫ u in below τ ω ∩ Ioi 0,diskIntegrand N X φ ω u*diskIntegrand N X ψ ω u

theorem measurable_diskVCov (hX : Measurable X) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) (N : ℕ) (φ ψ : DiskTest) :
    Measurable (diskVCov N X τ φ ψ) := by
  let E : Set (Ω × ℝ) := {p | ENNReal.ofReal p.2<τ p.1 ∧ 0<p.2}
  have hEm : MeasurableSet E := (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
    (hτ.comp measurable_fst)).inter (measurableSet_lt measurable_const measurable_snd)
  let K (p : Ω × ℝ) := diskIntegrand N X φ p.1 p.2*diskIntegrand N X ψ p.1 p.2
  have hK : Measurable K := (measurable_diskIntegrand_uncurry hX N φ).mul (measurable_diskIntegrand_uncurry hX N ψ)
  have he : diskVCov N X τ φ ψ=fun ω => greenCov D φ ψ-∫ u,E.indicator K (ω,u) := by
    funext ω
    unfold diskVCov
    rw [← integral_indicator ((measurableSet_below τ ω).inter measurableSet_Ioi)]
    rfl
  rw [he]
  exact measurable_const.sub ((hK.indicator hEm).stronglyMeasurable.integral_prod_right'.measurable)

/-- At finite live times, the Borel time-integral reading agrees with the
full Green form of the actual residual. -/
theorem diskVCov_eq_greenCov {N : ℕ} {ω : Ω} (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hg : radialValidityEvent N (X ω)) (τ : Ω → ℝ≥0∞) (ht : τ ω<(X ω).life) (φ ψ : DiskTest) :
    diskVCov N X τ φ ψ ω=greenCov ((X ω).residual (τ ω).toNNReal) φ ψ := by
  have hne := ne_top_of_lt ht
  have he : below τ ω ∩ Ioi 0=Ioo 0 (τ ω).toReal := by
    ext u
    simp only [below,mem_inter_iff,mem_ofPred_eq,mem_Ioi,mem_Ioo]
    constructor
    · rintro ⟨h1,h2⟩
      exact ⟨h2,(ENNReal.ofReal_lt_iff_lt_toReal h2.le hne).1 h1⟩
    · rintro ⟨h1,h2⟩
      exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le hne).2 h2,h1⟩
  have hG := radial_tested_green_of_certificate hc hg (τ ω).toNNReal (by rwa [ENNReal.coe_toNNReal hne]) φ ψ
  have hcoe : ((τ ω).toNNReal:ℝ)=(τ ω).toReal := rfl
  unfold diskVCov
  rw [he,← integral_Ioc_eq_integral_Ioo]
  have hEq : (∫ u in Ioc 0 (τ ω).toReal,diskIntegrand N X φ ω u*diskIntegrand N X ψ ω u)=
      ∫ u in Ioc 0 (τ ω).toReal,against ((X ω).poisson u.toNNReal) φ*against ((X ω).poisson u.toNNReal) ψ := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    have hle : ENNReal.ofReal u≤τ ω := by
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal hu.2
    change diskIntegrand N X φ ω u*diskIntegrand N X ψ ω u=against ((X ω).poisson u.toNNReal) φ*against ((X ω).poisson u.toNNReal) ψ
    rw [diskIntegrand_eq hc.1 hg (hle.trans_lt ht) φ,diskIntegrand_eq hc.1 hg (hle.trans_lt ht) ψ]
  rw [hEq,← intervalIntegral.integral_of_le ENNReal.toReal_nonneg,← hcoe,hG.2]
  ring

/-- The exponential of the radial stochastic integral with half its
quadratic variation is a martingale at arbitrary ordered stopping times. -/
theorem setIntegral_radial_expLim_eq (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ τ' : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (hτ' : IsStoppingTime (filt F P) τ') (hle : τ≤τ')
    (φ : DiskTest) {I I' : Ω → ℝ}
    (hI : TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop I)
    (hI' : TendstoInMeasure P (predSum (stoppedProcess B τ') (diskIntegrand a.data.length X φ)) atTop I')
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) :
    ∫ ω in E,expLim (diskIntegrand a.data.length X φ) τ' I' ω ∂P =
      ∫ ω in E,expLim (diskIntegrand a.data.length X φ) τ I ω ∂P := by
  letI : IsProbabilityMeasure P := hs.1
  have hB := Ito.isFilteredBrownianReal_usualAugmentation hs.2.2.1
  exact setIntegral_expLim_eq (hasFreeze_of_isFilteredBrownianReal hB)
    (fun t => (hB.2.1 t).stronglyMeasurable) hBc (isIntegrand_radial hq ha hs hLaw hc φ)
    hτ hτ' hle hI hI' hE

end IGBlueprint.Lib.N21_1Pair
