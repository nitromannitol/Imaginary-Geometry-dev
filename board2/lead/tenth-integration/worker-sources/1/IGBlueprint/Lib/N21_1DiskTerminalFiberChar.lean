import IGBlueprint.Lib.N21_1DiskMeanVersion

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Complex Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Mix (zfield)

/-- Fiber characteristic from the countable Gaussian coordinates and mean coordinates. -/
theorem diskGauss_fiberChar_of_gen {Ω : Type} [mΩ : MeasurableSpace Ω]
    {X : Ω → Radial} (hX : Measurable X) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) (N : ℕ)
    {ω : Ω} (hc : Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ φ,MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hm : ∀ n,diskMeanFromTests J ω (diskGen n)=-J (diskGen n) ω)
    (he : ∀ᵐ ξ ∂gam,∀ n,diskGaussField N X τ J (ω,ξ) (diskGen n)=diskGaussValues N X τ J (ω,ξ) n)
    (φ : DiskTest) :
      ∫ ξ,cexp (I*((diskGaussField N X τ J (ω,ξ) φ:ℝ):ℂ)) ∂gam=
        charGaussian (diskMeanFromTests J ω φ) (diskVCov N X τ φ φ ω) := by
  let M := diskMeanFromTests J ω
  let H (ξ : ℕ → ℝ) := diskGaussField N X τ J (ω,ξ)
  let Q := diskGaussCov N X τ ω
  have hH : Measurable H := (measurable_diskGaussField hX hτ N hJm).comp measurable_prodMk_left
  have hQ (s : Finset ℕ) : LQGDimension.PSDOn s Q := diskVCov_psd hc hInt τ diskGen s
  have hGen (c : ℕ → ℝ) (k : ℕ) :
      ∫ ξ,cexp (I*((H ξ (∑ i∈range (k+1),c i • diskGen i):ℝ):ℂ)) ∂gam=
        charGaussian (M (∑ i∈range (k+1),c i • diskGen i))
          (diskVCov N X τ (∑ i∈range (k+1),c i • diskGen i) (∑ i∈range (k+1),c i • diskGen i) ω) := by
    let v := ∑ i∈range (k+1),c i • diskGen i
    have hsum : ∀ᵐ ξ ∂gam,H ξ v=M v+∑ i∈range (k+1),c i*zfield (diskGaussCov N X τ) (ω,ξ) i := by
      filter_upwards [he] with ξ hξ
      simp only [v,H,M,map_sum,map_smul,smul_eq_mul,hm,hξ,diskGaussValues,mul_add,Finset.sum_add_distrib]
    have hfun : (fun ξ => cexp (I*((H ξ v:ℝ):ℂ)))=ᵐ[gam] fun ξ => cexp (I*((M v:ℝ):ℂ))*
        cexp (I*((∑ i∈range (k+1),c i*zfield (diskGaussCov N X τ) (ω,ξ) i:ℝ):ℂ)) := by
      filter_upwards [hsum] with ξ hξ
      rw [hξ,Complex.ofReal_add,mul_add,Complex.exp_add]
    change (∫ ξ,cexp (I*((H ξ v:ℝ):ℂ)) ∂gam)=_
    rw [integral_congr_ae hfun,integral_const_mul]
    have he' := IGBlueprint.Lib.N2_2Noise.integral_cexp_noise hQ c k
    change (∫ ξ,cexp (I*((∑ i∈range (k+1),c i*zfield (diskGaussCov N X τ) (ω,ξ) i:ℝ):ℂ)) ∂gam)=_ at he'
    rw [he',diskVCov_sum_sum hc hInt,charGaussian,← Complex.exp_add]
    unfold Q diskGaussCov
    congr 1
    ring
  have hcomb (c : CoordJ) : ∫ ξ,cexp (I*((H ξ (comb dWin c):ℝ):ℂ)) ∂gam=
      charGaussian (M (comb dWin c)) (diskVCov N X τ (comb dWin c) (comb dWin c) ω) := by
    obtain ⟨S,u,hu⟩ := exists_disk_comb_gen c
    let k := S.sup id
    let v (n : ℕ) := if n∈S then u n else 0
    have hS : S⊆range (k+1) := fun n hn => mem_range.2 (Nat.lt_succ_of_le (le_sup (f := id) hn))
    have he' : (∑ i∈range (k+1),v i • diskGen i)=∑ i∈S,u i • diskGen i := by
      rw [← Finset.sum_subset hS (fun i _ hi => by simp [v,hi])]
      exact Finset.sum_congr rfl fun i hi => by simp [v,hi]
    rw [hu,← he']
    exact hGen v k
  obtain ⟨cs,hcs⟩ := exists_disk_comb_tendsto φ
  let ψ (n : ℕ) := comb dWin (cs n)
  have hL : Tendsto (fun n => ∫ ξ,cexp (I*((H ξ (ψ n):ℝ):ℂ)) ∂gam) atTop
      (𝓝 (∫ ξ,cexp (I*((H ξ φ:ℝ):ℂ)) ∂gam)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    · intro n
      exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp ((measurable_distOn_apply _).comp hH)))).aestronglyMeasurable
    · exact integrable_const _
    · exact fun _ => ae_of_all _ fun _ => (IGBlueprint.Lib.N2_2Mix.norm_cexp_I_mul _).le
    · exact ae_of_all _ fun ξ => ((tendsto_const_nhds (x := I)).mul ((Complex.continuous_ofReal.tendsto _).comp (((H ξ).continuous.tendsto φ).comp hcs))).cexp
  have h0 : greenCov D (0:DiskTest) (0:DiskTest)=0 := by
    simpa using disk_greenCov_smul_left RadGen.isOpen_D subset_rfl 0 (0:DiskTest) (0:DiskTest)
  have hd : Tendsto (fun n => greenCov D (ψ n-φ : DiskTest) (ψ n-φ : DiskTest)) atTop (𝓝 0) := by
    have ht := hcs.sub_const φ
    rw [sub_self] at ht
    simpa only [h0] using tendsto_disk_greenCov ht
  have hplus := tendsto_disk_greenCov (hcs.add_const φ)
  have hV : Tendsto (fun n => diskVCov N X τ (ψ n) (ψ n) ω) atTop (𝓝 (diskVCov N X τ φ φ ω)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb := hd.sqrt.mul hplus.sqrt
    simp only [Real.sqrt_zero,zero_mul] at hb
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs];exact diskVCov_abs_sub_le hc hInt τ _ _) hb
  have hZ : Continuous (fun p : ℝ×ℝ => charGaussian p.1 p.2) := by unfold charGaussian;fun_prop
  have hR := (hZ.tendsto (M φ,diskVCov N X τ φ φ ω)).comp (((M.continuous.tendsto φ).comp hcs).prodMk_nhds hV)
  have hEq (n : ℕ) := hcomb (cs n)
  exact tendsto_nhds_unique hL (hR.congr (fun n => (hEq n).symm))

/-- On a single full set of original sample paths, the conditional
Gaussian field characteristic is correct simultaneously for every smooth
signed test. This permits testing with a path-dependent rechart test. -/
theorem ae_diskGauss_fiberChar {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → Radial} (hX : Measurable X) {τ : Ω → ℝ≥0∞} (hτ : Measurable τ) (N : ℕ)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hInt : ∀ ω φ,MemLp (diskIntegrand N X φ ω) 2 (volume.restrict (Ioi 0)))
    {J : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField N X τ J p (diskGen n)=diskGaussValues N X τ J p n) :
    ∀ᵐ ω ∂P,∀ φ : DiskTest,
      ∫ ξ,cexp (I*((diskGaussField N X τ J (ω,ξ) φ:ℝ):ℂ)) ∂gam=
        charGaussian (diskMeanFromTests J ω φ) (diskVCov N X τ φ φ ω) := by
  have hMean := ae_diskMeanFromTests_gen N hJm hEval
  have hA := Measure.ae_ae_of_ae_prod hEval
  filter_upwards [hMean,hA] with ω hm he φ
  exact diskGauss_fiberChar_of_gen hX hτ N (hc ω) (hInt ω) hJm hm he φ

end IGBlueprint.Lib.N21_1Pair
