import IGBlueprint.Lib.N28_2WallVariation

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N28_2
open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3 QuantumZipper.CameronMartin MarkovZB MarkovHarm N4_1

/-- The half-plane zero-trace cutoff approximants converge with the
actual Dirichlet energy of the reflected boundary correction. -/
theorem halfCut_energy_limit {W : Window} {G : ℂ→ℝ} (hG : HalfCut W G) (hWH : points W⊆QuantumZipper.H) :
    Tendsto (fun n=>dirichletEnergyOn (points W) (cutC G n)) atTop (𝓝 (dirichletEnergyOn (points W) G)) := by
  obtain ⟨K,hK,hKW,hGK⟩ := hG.supp
  obtain ⟨C,hC⟩ := exists_fderiv_cutH_half hG
  have hzero (n : ℕ) (z : ℂ) (hz : z∉K) : fderiv ℝ (cutC G n) z=0 := by
    by_contra h
    exact hz (tsupport_cutH_subset hK hGK n (support_fderiv_subset ℝ h)).1
  unfold dirichletEnergyOn
  apply Tendsto.const_mul
  refine tendsto_integral_of_dominated_convergence (K.indicator fun _=>C^2) (fun n=>?_) ?_ (fun n=>?_) ?_
  · exact ((((contDiff_cutH_half hG.smooth n).continuous_fderiv one_ne_zero).norm).pow 2).aestronglyMeasurable
  · exact ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet).restrict
  · refine ae_of_all _ fun z=>?_ 
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    by_cases hz : z∈K
    · rw [indicator_of_mem hz]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC n z) 2
    · rw [indicator_of_notMem hz,hzero n z hz,norm_zero]
      norm_num
  · refine ae_restrict_of_forall_mem W.isOpen.measurableSet fun z hz=>?_
    obtain ⟨N,hN⟩ := eventually_cutC_eq G (z:=z) (hWH hz)
    refine tendsto_const_nhds.congr' ?_
    exact eventually_atTop.2 ⟨N,fun n hn=>by rw [(hN n hn).fderiv_eq]⟩

/-- The variation cost of the wall shift is controlled by its actual
energy, with no artificial positive distance from the real boundary. -/
theorem tv_shift_halfCut {W : Window} (hWH : points W⊆QuantumZipper.H)
    (hne : (points W).Nonempty) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω→Fld W} (hh : IsZeroBoundaryGFF W h P) {G : ℂ→ℝ} (hG : HalfCut W G) :
    tv ((P.map h).map (·+regular W G)) (P.map h)≤Real.sqrt (Real.exp (dirichletEnergyOn (points W) G)-1) := by
  obtain ⟨v,hv⟩ := exists_tendsto_gradFeat_cutH_half hG hWH
  have hV := isDNSpace_zeroSpace (points W)
  have he (n : ℕ) : ‖gradFeat (points W) (cutC G n)‖^2=dirichletEnergyOn (points W) (cutC G n) :=
    norm_gradFeat_sq (hV.smooth _ (mem_zeroSpace_cutH_half hG n)) (hV.energy _ (mem_zeroSpace_cutH_half hG n))
  have hn : ‖v‖^2=dirichletEnergyOn (points W) G := tendsto_nhds_unique
    (by simpa only [he] using hv.norm.pow 2) (halfCut_energy_limit hG hWH)
  rw [←hn]
  exact tv_shift_limW (zbAdmissible_of_subset_H hWH) hne hh (locallyIntegrableOn_half hG hWH)
    (fun n=>⟨cutC G n,mem_zeroSpace_cutH_half hG n⟩) v hv (tendsto_integral_cutH_half hG hWH)

/-- An explicit compact support and uniform gradient bound control
energy by the support's finite area. This is valid for cutoffs
reaching the zero-trace real boundary. -/
theorem halfCut_energy_bound {W : Window} {G : ℂ→ℝ} (hG : HalfCut W G)
    (hWH : points W⊆QuantumZipper.H) {K : Set ℂ} (hK : IsCompact K)
    (hGK : ∀ z∈QuantumZipper.H,G z≠0 → z∈K)
    {M : ℝ} (hM : 0≤M) (hGrad : ∀ z∈QuantumZipper.H,‖fderiv ℝ G z‖≤M) :
    dirichletEnergyOn (points W) G≤(2*Real.pi)⁻¹*((volume K).toReal*M^2) := by
  let D := points W
  have hGzero (z : ℂ) (hz : z∈D) (hnot : z∉K) : fderiv ℝ G z=0 := by
    have hEq : G=ᶠ[𝓝 z] fun _=>0 := by
      filter_upwards [(QuantumZipper.isOpen_H.inter hK.isClosed.isOpen_compl).mem_nhds ⟨hWH hz,hnot⟩] with w hw
      by_contra hn
      exact hw.2 (hGK w hw.1 hn)
    rw [hEq.fderiv_eq,fderiv_const_apply]
  have hd (z : ℂ) (hz : z∈D) : ‖fderiv ℝ G z‖^2≤K.indicator (fun _=>M^2) z := by
    by_cases h : z∈K
    · rw [indicator_of_mem h]; exact pow_le_pow_left₀ (norm_nonneg _) (hGrad z (hWH hz)) 2
    · rw [indicator_of_notMem h,hGzero z hz h,norm_zero]; norm_num
  have hInt : Integrable (K.indicator (fun _=>M^2)) := (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.isClosed.measurableSet
  unfold dirichletEnergyOn
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    ∫ z in D,‖fderiv ℝ G z‖^2 ≤ ∫ z in D,K.indicator (fun _=>M^2) z :=
      integral_mono_of_nonneg (ae_of_all _ fun _=>sq_nonneg _) hInt.restrict (ae_restrict_of_forall_mem W.isOpen.measurableSet hd)
    _ ≤ ∫ z,K.indicator (fun _=>M^2) z := setIntegral_le_integral hInt (ae_of_all _ (indicator_nonneg (fun _ _=>sq_nonneg _)))
    _ = (volume K).toReal*M^2 := by rw [integral_indicator hK.isClosed.measurableSet,setIntegral_const]; rfl

end IGBlueprint.Lib.N28_2
