import IGBlueprint.Lib.N21_1DiskChar
import IGBlueprint.Lib.N21_1DiskGaussCov
import IGBlueprint.Lib.N2_2Law
import IGBlueprint.Lib.N21_1DiskMarginal

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Mix (zfield)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The centered Gaussian mixture on the existing generating tests. -/
def diskGaussCov (N : ℕ) (X : Ω → Radial) (τ : Ω → ℝ≥0∞) (ω : Ω) (n m : ℕ) : ℝ :=
  diskVCov N X τ (diskGen n) (diskGen m) ω

def diskGaussValues (N : ℕ) (X : Ω → Radial) (τ : Ω → ℝ≥0∞) (J : DiskTest → Ω → ℝ)
    (p : Ω × (ℕ → ℝ)) (n : ℕ) : ℝ := -J (diskGen n) p.1+zfield (diskGaussCov N X τ) p n

theorem measurable_diskGaussValues (hX : Measurable X) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ)
    (N : ℕ) {J : DiskTest → Ω → ℝ} (hJ : ∀ φ,Measurable (J φ)) : Measurable (diskGaussValues N X τ J) := by
  apply measurable_pi_iff.2
  intro n
  exact ((hJ (diskGen n)).comp measurable_fst).neg.add
    (IGBlueprint.Lib.N2_2Mix.measurable_zfield (fun i j => measurable_diskVCov hX hτ N (diskGen i) (diskGen j)) n)

/-- The Gaussian mixture has the desired finite conditional characteristic
function after integrating over the independent Gaussian coordinates. -/
theorem setIntegral_diskGauss_range [IsProbabilityMeasure P]
    (hX : Measurable X) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) (N : ℕ)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ ω φ,MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    {J : DiskTest → Ω → ℝ} (hJ : ∀ φ,Measurable (J φ)) {E : Set Ω} (hE : MeasurableSet E)
    (c : ℕ → ℝ) (k : ℕ) :
    ∫ p in E ×ˢ univ,cexp (I*((∑ i∈range (k+1),c i*diskGaussValues N X τ J p i:ℝ):ℂ)) ∂(P.prod gam)=
      ∫ ω in E,charGaussian (-(∑ i∈range (k+1),c i*J (diskGen i) ω))
        (diskVCov N X τ (∑ i∈range (k+1),c i • diskGen i) (∑ i∈range (k+1),c i • diskGen i) ω) ∂P := by
  let Q := diskGaussCov N X τ
  let A (ω : Ω) := ∑ i∈range (k+1),c i*J (diskGen i) ω
  have hQm (i j : ℕ) : Measurable fun ω => Q ω i j := measurable_diskVCov hX hτ N (diskGen i) (diskGen j)
  have hQ (ω : Ω) (s : Finset ℕ) : LQGDimension.PSDOn s (Q ω) := diskVCov_psd (hc ω) (hInt ω) τ diskGen s
  have hAm : Measurable A := Finset.measurable_sum _ fun i _ => measurable_const.mul (hJ (diskGen i))
  have hF : Integrable (fun ω => cexp (I*((-A ω:ℝ):ℂ))) P := by
    refine Integrable.of_bound (C := 1) (Complex.measurable_exp.comp (measurable_const.mul
      (Complex.measurable_ofReal.comp hAm.neg))).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    exact (IGBlueprint.Lib.N2_2Mix.norm_cexp_I_mul _).le
  have he (p : Ω × (ℕ → ℝ)) : ∑ i∈range (k+1),c i*diskGaussValues N X τ J p i=
      -A p.1+∑ i∈range (k+1),c i*zfield Q p i := by
    simp only [diskGaussValues,Q,A,mul_add,mul_neg,Finset.sum_add_distrib,Finset.sum_neg_distrib]
  simp_rw [he,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [IGBlueprint.Lib.N2_2Mix.setIntegral_mix hQm hQ hE hF c k]
  apply setIntegral_congr_fun hE
  intro ω _
  dsimp only
  rw [diskVCov_sum_sum (hc ω) (hInt ω),charGaussian,← Complex.exp_add]
  unfold Q diskGaussCov A
  congr 1
  ring

/-- At every stopping time, the centered mixture on the countable tests
has exactly the finite characteristic functions of the initial disk GFF. -/
theorem integral_diskGauss_range (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (filt F P) τ)
    {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop (J φ))
    (c : ℕ → ℝ) (k : ℕ) :
    ∫ p,cexp (I*((∑ i∈range (k+1),c i*diskGaussValues a.data.length X τ J p i:ℝ):ℂ)) ∂(P.prod gam)=
      charGaussian 0 (greenCov D (∑ i∈range (k+1),c i • diskGen i : DiskTest) (∑ i∈range (k+1),c i • diskGen i : DiskTest)) := by
  letI : IsProbabilityMeasure P := hs.1
  have hInt (ω : Ω) (φ : DiskTest) := (isIntegrand_radial hq ha hs hLaw hc φ).memLp ω
  have h := setIntegral_diskGauss_range (P := P) hs.2.1 hτ.measurable' a.data.length hc hInt hJm MeasurableSet.univ c k
  rw [univ_prod_univ,Measure.restrict_univ,Measure.restrict_univ] at h
  rw [h]
  let ψ := ∑ i∈range (k+1),c i • diskGen i
  have hlin := ae_diskIlim_sum hc hInt hJ (range (k+1)) c diskGen
  have he : (fun ω => charGaussian (-(∑ i∈range (k+1),c i*J (diskGen i) ω)) (diskVCov a.data.length X τ ψ ψ ω))
      =ᵐ[P] fun ω => charGaussian (-J ψ ω) (diskVCov a.data.length X τ ψ ψ ω) := by
    filter_upwards [hlin] with ω hω
    rw [show J ψ ω=∑ i∈range (k+1),c i*J (diskGen i) ω from hω]
  rw [integral_congr_ae he]
  exact integral_disk_char_eq hq ha hs hLaw hc hBc hτ ψ (hJ ψ)

end IGBlueprint.Lib.N21_1Pair
