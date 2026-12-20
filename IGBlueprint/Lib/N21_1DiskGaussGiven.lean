import IGBlueprint.Lib.N21_1DiskGaussField
import IGBlueprint.Lib.N21_1DiskIlimBound
import IGBlueprint.Lib.N21_1DiskTestCont

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The law of the reconstructed field at a later stop, conditionally
on an event at an earlier stop, on every generating-test combination. -/
theorem setIntegral_diskGauss_gen_at (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ τ' : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (hτ' : IsStoppingTime (filt F P) τ') (hle : τ≤τ')
    {J J' : DiskTest → Ω → ℝ} (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop (J φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B τ') (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X τ' J' p (diskGen n)=diskGaussValues a.data.length X τ' J' p n)
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) (c : ℕ → ℝ) (S : Finset ℕ) :
    let φ : DiskTest := ∑ i∈S,c i • diskGen i
    ∫ p in E ×ˢ univ,cexp (I*((diskGaussField a.data.length X τ' J' p φ:ℝ):ℂ)) ∂(P.prod gam)=
      ∫ ω in E,charGaussian (-J φ ω) (diskVCov a.data.length X τ φ φ ω) ∂P := by
  letI : IsProbabilityMeasure P := hs.1
  let φ : DiskTest := ∑ i∈S,c i • diskGen i
  change (∫ p in E ×ˢ univ,cexp (I*((diskGaussField a.data.length X τ' J' p φ:ℝ):ℂ)) ∂(P.prod gam))=_
  have hEm : MeasurableSet E := (iSup_le fun t => (filt F P).le t) E ((hτ.measurableSet E).1 hE).1
  have hInt (ω : Ω) (ψ : DiskTest) := (isIntegrand_radial hq ha hs hLaw hc ψ).memLp ω
  let k := S.sup id
  let v (n : ℕ) := if n∈S then c n else 0
  have hS : S⊆range (k+1) := fun n hn => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have he (f : ℕ → ℝ) : ∑ i∈range (k+1),v i*f i=∑ i∈S,c i*f i := by
    rw [← Finset.sum_subset hS (fun i _ hi => by simp [v,hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [v,hi]
  have ht : ∑ i∈range (k+1),v i • diskGen i=φ := by
    rw [← Finset.sum_subset hS (fun i _ hi => by simp [v,hi])]
    exact Finset.sum_congr rfl fun i hi => by simp [v,hi]
  have hA : (fun p => cexp (I*((diskGaussField a.data.length X τ' J' p φ:ℝ):ℂ)))=ᵐ[P.prod gam]
      fun p => cexp (I*((∑ i∈range (k+1),v i*diskGaussValues a.data.length X τ' J' p i:ℝ):ℂ)) := by
    filter_upwards [hEval] with p hp
    rw [← ht,map_sum]
    simp only [map_smul,smul_eq_mul,hp]
  rw [integral_congr_ae (ae_restrict_of_ae hA)]
  rw [setIntegral_diskGauss_range hs.2.1 hτ'.measurable' a.data.length hc hInt hJ'm hEm v k,ht]
  simp_rw [he]
  have hlin := ae_diskIlim_sum hc hInt hJ' S c diskGen
  have hE' : (fun ω => charGaussian (-(∑ i∈S,c i*J' (diskGen i) ω)) (diskVCov a.data.length X τ' φ φ ω))=ᵐ[P]
      fun ω => charGaussian (-J' φ ω) (diskVCov a.data.length X τ' φ φ ω) := by
    filter_upwards [hlin] with ω hω
    rw [show J' φ ω=∑ i∈S,c i*J' (diskGen i) ω from hω]
  rw [integral_congr_ae (ae_restrict_of_ae hE')]
  exact setIntegral_disk_char_eq hq ha hs hLaw hc hBc hτ hτ' hle φ (hJ φ) (hJ' φ) hE

/-- The integer combinations used for density are real combinations
of the enumerated generating tests. -/
theorem exists_disk_comb_gen (c : CoordJ) : ∃ S : Finset ℕ, ∃ a : ℕ → ℝ,
    comb dWin c=∑ i∈S,a i • diskGen i := by
  let p (j : ℕ × ℕ) := Nat.pair j.1 j.2
  let S := c.support.image p
  let a (i : ℕ) : ℝ := c (Nat.unpair i)
  have hinj : InjOn p c.support := fun j _ k _ hj => by
    have h := congrArg Nat.unpair hj
    simpa [p] using h
  refine ⟨S,a,?_⟩
  rw [show S=c.support.image p from rfl,Finset.sum_image hinj,comb,Finsupp.liftAddHom_apply,Finsupp.sum]
  exact Finset.sum_congr rfl fun j _ => by simp [a,p,diskGen,zmultiplesHom_apply,Int.cast_smul_eq_zsmul]

end IGBlueprint.Lib.N21_1Pair
