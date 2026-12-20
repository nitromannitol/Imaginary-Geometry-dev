import IGBlueprint.Lib.N21_1DiskGauss

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N2_2Noise (gam)
open LQGMetric

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The initial disk GFF has its prescribed one-dimensional
characteristic functions on every signed smooth test. -/
theorem disk_initial_char (φ : DiskTest) :
    ∫ h,cexp (I*((h φ:ℝ):ℂ)) ∂(gffLaw dWin fun _ => 0)=charGaussian 0 (greenCov D φ φ) := by
  let ν := gffLaw dWin fun _ => (0:ℝ)
  haveI : IsProbabilityMeasure ν := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw diskWin_admissible locallyIntegrableOn_zero
  have hg : IsZeroBoundaryGFF dWin (fun h : DiskField => h) ν := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero diskWin_admissible
  have hG : HasGaussianLaw (fun h : DiskField => h φ) ν := hg.process.gaussian.hasGaussianLaw_eval φ
  have hvar : Var[fun h : DiskField => h φ; ν]=greenCov D φ φ := by
    rw [← covariance_self hG.aemeasurable,← points_diskWin]
    exact hg.process.covariance_eq φ φ
  have hmap := hG.map_eq_gaussianReal
  change ν.map (fun h : DiskField => h φ)=_ at hmap
  rw [show ∫ h : DiskField,h φ ∂ν=0 from hg.process.centered φ,hvar] at hmap
  have him : (∫ h : DiskField,cexp (I*((h φ:ℝ):ℂ)) ∂ν)=
      ∫ x : ℝ,cexp (I*(x:ℂ)) ∂(ν.map (fun h : DiskField => h φ)) :=
    (integral_map (measurable_distOn_apply φ).aemeasurable
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)).symm
  change (∫ h : DiskField,cexp (I*((h φ:ℝ):ℂ)) ∂ν)=_
  rw [him,hmap]
  have e (x : ℝ) : cexp (I*(x:ℂ))=cexp (((-(-1:ℝ)*x:ℝ):ℂ)*I) := by congr 1;push_cast;ring
  simp_rw [e,integral_gaussianReal_cexp]
  rw [Real.coe_toNNReal _ (disk_greenCov_self_nonneg RadGen.isOpen_D subset_rfl φ)]
  unfold charGaussian
  congr 1
  push_cast
  ring

/-- The sequence of actual evaluations of the disk generating tests. -/
def diskGenValues (h : DiskField) (n : ℕ) : ℝ := h (diskGen n)

theorem measurable_diskGenValues : Measurable diskGenValues :=
  measurable_pi_iff.2 fun n => measurable_distOn_apply (diskGen n)

/-- The mixture on the generating tests has exactly the evaluation law
of a true disk zero-boundary distribution. -/
theorem map_diskGaussValues_eq (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop (J φ)) :
    (P.prod gam).map (diskGaussValues a.data.length X τ J)=(gffLaw dWin fun _ => 0).map diskGenValues := by
  letI : IsProbabilityMeasure P := hs.1
  letI : IsProbabilityMeasure (gffLaw dWin fun _ => 0) := IGBlueprint.Lib.N25_2.isProbabilityMeasure_gffLaw diskWin_admissible locallyIntegrableOn_zero
  apply IGBlueprint.Lib.N2_2Law.map_eq_of_cf (measurable_diskGaussValues hs.2.1 hτ.measurable' _ hJm) measurable_diskGenValues
  intro S c
  let k := S.sup id
  let v (n : ℕ) := if n∈S then c n else 0
  have hS : S⊆range (k+1) := fun n hn => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have he (f : ℕ → ℝ) : ∑ i∈range (k+1),v i*f i=∑ i∈S,c i*f i := by
    rw [← Finset.sum_subset hS (fun i _ hi => by simp [v,hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [v,hi]
  have ht : ∑ i∈range (k+1),v i • diskGen i=∑ i∈S,c i • diskGen i := by
    rw [← Finset.sum_subset hS (fun i _ hi => by simp [v,hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [v,hi]
  have h := integral_diskGauss_range hq ha hs hLaw hc hBc hτ hJm hJ v k
  simp_rw [he] at h
  rw [ht] at h
  rw [h,← disk_initial_char (∑ i∈S,c i • diskGen i)]
  apply integral_congr_ae
  exact ae_of_all _ fun h => by
    simp only [diskGenValues,map_sum,map_smul,smul_eq_mul]

end IGBlueprint.Lib.N21_1Pair
