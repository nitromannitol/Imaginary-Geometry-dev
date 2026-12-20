import IGBlueprint.Lib.N21_1DiskIlim

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The Gaussian characteristic function with the remaining covariance
is the stochastic exponential times a fixed initial-energy constant. -/
theorem disk_char_eq_expLim (N : ℕ) (X : Ω → Radial) (τ : Ω → ℝ≥0∞) (J : Ω → ℝ) (φ : DiskTest) (ω : Ω) :
    charGaussian (-J ω) (diskVCov N X τ φ φ ω)=
      cexp (-((greenCov D φ φ:ℝ):ℂ)/2)*expLim (diskIntegrand N X φ) τ J ω := by
  unfold charGaussian diskVCov expLim Qf
  simp_rw [pow_two]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The Gaussian characteristic function of the radial stochastic mean
with independent remaining Gaussian noise has constant conditional
expectation along ordered stops. -/
theorem setIntegral_disk_char_eq (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ τ' : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (hτ' : IsStoppingTime (filt F P) τ') (hle : τ≤τ')
    (φ : DiskTest) {J J' : Ω → ℝ}
    (hJ : TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop J)
    (hJ' : TendstoInMeasure P (predSum (stoppedProcess B τ') (diskIntegrand a.data.length X φ)) atTop J')
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) :
    ∫ ω in E,charGaussian (-J' ω) (diskVCov a.data.length X τ' φ φ ω) ∂P=
      ∫ ω in E,charGaussian (-J ω) (diskVCov a.data.length X τ φ φ ω) ∂P := by
  simp_rw [disk_char_eq_expLim]
  rw [integral_const_mul,integral_const_mul]
  congr 1
  exact setIntegral_radial_expLim_eq hq ha hs hLaw hc hBc hτ hτ' hle φ hJ hJ' hE

/-- The initial characteristic function is recovered at every later
stop, finite or infinite. -/
theorem integral_disk_char_eq (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    (φ : DiskTest) {J : Ω → ℝ}
    (hJ : TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop J) :
    ∫ ω,charGaussian (-J ω) (diskVCov a.data.length X τ φ φ ω) ∂P=charGaussian 0 (greenCov D φ φ) := by
  letI : IsProbabilityMeasure P := hs.1
  let z : Ω → WithTop ℝ≥0 := fun _ => 0
  have hz : IsStoppingTime (filt F P) z := by
    intro t
    change MeasurableSet[filt F P t] {ω | (0:ℝ≥0∞)≤(t:ℝ≥0∞)}
    simp
  have hzero (n : ℕ) : predSum (stoppedProcess B z) (diskIntegrand a.data.length X φ) n=0 := by
    funext ω
    have he (j : ℕ) : min (gridT n j : WithTop ℝ≥0) (0:WithTop ℝ≥0)=0 :=
      min_eq_right (WithTop.coe_le_coe.2 (show (0:ℝ≥0)≤gridT n j from bot_le))
    simp only [predSum,elemSum,stoppedProcess,z,he,sub_self,mul_zero,Finset.sum_const_zero,Pi.zero_apply]
  have hzlim : TendstoInMeasure P (predSum (stoppedProcess B z) (diskIntegrand a.data.length X φ)) atTop 0 := by
    rw [show predSum (stoppedProcess B z) (diskIntegrand a.data.length X φ)=fun _ => 0 from funext hzero]
    exact tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_zero) (ae_of_all _ fun _ => tendsto_const_nhds)
  have h := setIntegral_disk_char_eq hq ha hs hLaw hc hBc hz hτ (fun ω => bot_le) φ hzlim hJ
    (E := univ) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  rw [h]
  have hV (ω : Ω) : diskVCov a.data.length X z φ φ ω=greenCov D φ φ := by
    have he : below z ω=∅ := by
      ext u
      change ENNReal.ofReal u<(0:ℝ≥0∞) ↔ u∈(∅:Set ℝ)
      simp
    simp [diskVCov,he]
  simp [hV]

end IGBlueprint.Lib.N21_1Pair
