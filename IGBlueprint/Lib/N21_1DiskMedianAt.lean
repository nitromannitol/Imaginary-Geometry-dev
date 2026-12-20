import IGBlueprint.Lib.N21_1DiskMedianChar
import IGBlueprint.Lib.N21_1DiskUniformRead

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex LQGMetric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q b : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- At a deterministic live time the terminal field controls its tested
conditional mean by the median inequality, on every observed event. -/
theorem diskGauss_median_at (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q (b/Real.sqrt q) a P F X B) (hLaw : P.map X=radial q (b/Real.sqrt q) a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i)) (hBc : ∀ ω,Continuous (B · ω))
    (t : ℝ≥0) {J J' : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ)) (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => min (t:ℝ≥0∞) (X ω).life))
      (diskIntegrand a.data.length X φ)) atTop (J φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B (fun ω => (X ω).life)) (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X (fun ω => (X ω).life) J' p (diskGen n)=
      diskGaussValues a.data.length X (fun ω => (X ω).life) J' p n)
    (φ : DiskTest) {M : Ω → ℝ} (hM : Measurable[filt F P t] M) (hMe : M=ᵐ[P] -J φ) :
    let H := diskGaussField a.data.length X (fun ω => (X ω).life) J'
    let G := MeasurableSpace.comap (Prod.fst : Ω × (ℕ → ℝ) → Ω) (filt F P t)
    ∀ A : Set (Ω × (ℕ → ℝ)),MeasurableSet[G] A → A ⊆ {p | (t:ℝ≥0∞)<(X p.1).life} →
      (P.prod gam) A ≤ 2*(P.prod gam) (A∩{p | |M p.1|≤|H p φ|}) := by
  letI : IsProbabilityMeasure P := hs.1
  let L : Set Ω := {ω | (t:ℝ≥0∞)<(X ω).life}
  let τ (ω : Ω) := min (t:ℝ≥0∞) (X ω).life
  let τ' (ω : Ω) := (X ω).life
  let H := diskGaussField a.data.length X τ' J'
  let V := diskVCov a.data.length X τ φ φ
  have hτ' : IsStoppingTime (filt F P) τ' := fun s => Ito.le_usualAugmentation F P s _ (isStoppingTime_radial_life hs.2.2.2.1 s)
  have hτ : IsStoppingTime (filt F P) τ := (isStoppingTime_const _ t).min hτ'
  have hL : MeasurableSet[filt F P t] L := hτ'.measurableSet_gt t
  have hHm : Measurable (fun p => H p φ) := (measurable_distOn_apply φ).comp (measurable_diskGaussField hs.2.1 hτ'.measurable' _ hJ'm)
  have hVm : Measurable[filt F P t] V := adapted_diskVCov hq ha hs hLaw (fun ω => (hc ω).1) t φ φ
  have hInt (ω : Ω) (ψ : DiskTest) := (isIntegrand_radial hq ha hs hLaw hc ψ).memLp ω
  have hpos (ω : Ω) : 0≤V ω := diskVCov_self_nonneg (hc ω) (hInt ω) τ φ
  have hChar (s : ℝ) (A : Set Ω) (hA : MeasurableSet[filt F P t] A) :
      ∫ p in (A∩L) ×ˢ univ,cexp (I*((s*H p φ:ℝ):ℂ)) ∂(P.prod gam)=
        ∫ ω in A∩L,charGaussian (s*M ω) (s^2*V ω) ∂P := by
    let E := A∩L
    have hE0 : MeasurableSet[(isStoppingTime_const (filt F P) t).measurableSpace] E := by
      rw [IsStoppingTime.measurableSpace_const]
      exact hA.inter hL
    have hEE : E∩{ω | (t:WithTop ℝ≥0)≤τ' ω}=E := inter_eq_left.2 fun ω hw => (show (t:WithTop ℝ≥0)<τ' ω from hw.2).le
    have hE : MeasurableSet[hτ.measurableSpace] E := by
      have h := ((isStoppingTime_const (filt F P) t).measurableSet_inter_le_iff hτ' E).1 (hEE.symm ▸ hE0)
      rwa [hEE] at h
    have hchar := setIntegral_diskGauss_at hq ha hs hLaw hc hBc hτ hτ' (fun ω => min_le_right _ _)
      hJm hJ'm hJ hJ' hEval hE (s • φ)
    change (∫ p in E ×ˢ univ,cexp (I*((s*H p φ:ℝ):ℂ)) ∂(P.prod gam))=_
    have hEq : (fun p : Ω × (ℕ → ℝ) => cexp (I*((H p (s • φ):ℝ):ℂ)))=fun p => cexp (I*((s*H p φ:ℝ):ℂ)) := by
      funext p
      simp [smul_eq_mul]
    rw [← hEq,hchar]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (s := E) (ae_diskIlim_smul hc hInt hJ s φ),ae_restrict_of_ae (s := E) hMe] with ω hlin hm
    have hv : diskVCov a.data.length X τ (s • φ) (s • φ) ω=s^2*V ω := by
      rw [diskVCov_smul_left (hc ω) (hInt ω),diskVCov_comm τ φ (s • φ),diskVCov_smul_left (hc ω) (hInt ω)]
      unfold V
      ring
    rw [hv]
    congr 1
    change -J (s • φ) ω = s*M ω
    rw [hlin,hm]
    simp [smul_eq_mul,mul_neg]
  have hh := disk_median_of_rectangles ((filt F P).le t) hL (fun p => H p φ) hHm M V hM hVm hpos hChar
  dsimp only
  intro A hA hAL
  exact hh A hA (fun p hp => ⟨hAL hp,mem_univ _⟩)

end IGBlueprint.Lib.N21_1Pair
