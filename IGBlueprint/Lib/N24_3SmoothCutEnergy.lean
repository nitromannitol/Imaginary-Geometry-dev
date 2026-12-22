import IGBlueprint.Lib.N24_3SmoothCut

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N30_2EnergyTesting N30_2MultiplierRiesz
variable {W : Window}

theorem exists_tendsto_gradFeat_heightCut {H G : ℂ → ℝ} (hG : SmoothCut W H G)
 :
    ∃ v : GradSpace (points W),
      Tendsto (fun n => gradFeat (points W) (heightCut H G n)) atTop (𝓝 v) := by
  set D : Set ℂ := points W with hD
  obtain ⟨K, hK, hKW, hGK⟩ := hG.supp
  have hDm : MeasurableSet D := W.isOpen.measurableSet
  have hV := isDNSpace_zeroSpace D
  have hmem : ∀ n, heightCut H G n ∈ zeroSpace D := heightCut_zeroSpace hG
  have hmemsub : ∀ n k, heightCut H G n - heightCut H G k ∈ zeroSpace D := fun n k =>
    (zsSub D).sub_mem (hmem n) (hmem k)
  have hsub : ∀ n k, gradFeat D (heightCut H G n) - gradFeat D (heightCut H G k) =
      gradFeat D (heightCut H G n - heightCut H G k) := by
    intro n k
    rw [sub_eq_add_neg, ← neg_one_smul ℝ (gradFeat D (heightCut H G k)),
      ← gradFeat_smul hV (-1) (hmem k), ← gradFeat_add hV (hmem n) (hV.smul_mem _ _ (hmem k))]
    congr 1
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  obtain ⟨C, hC⟩ := heightCut_gradient_bound hG
  have hdiff : ∀ n, Differentiable ℝ (heightCut H G n) := fun n =>
    (hV.smooth _ (hmem n)).differentiable one_ne_zero
  have hfd : ∀ n k z, fderiv ℝ (heightCut H G n - heightCut H G k) z =
      fderiv ℝ (heightCut H G n) z - fderiv ℝ (heightCut H G k) z := fun n k z =>
    fderiv_sub (hdiff n z) (hdiff k z)
  have hzero : ∀ n z, z ∉ K → fderiv ℝ (heightCut H G n) z = 0 := by
    intro n z hz
    by_contra h
    exact hz (heightCut_support hG.heightSmooth.continuous hK hGK n (support_fderiv_subset ℝ h)).1
  have henergy : Tendsto (fun p : ℕ × ℕ => dirichletEnergyOn D (heightCut H G p.1 - heightCut H G p.2))
      atTop (𝓝 0) := by
    unfold dirichletEnergyOn
    have hlim : Tendsto (fun p : ℕ × ℕ => ∫ z in D, ‖fderiv ℝ (heightCut H G p.1 - heightCut H G p.2) z‖ ^ 2)
        atTop (𝓝 (∫ z in D, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (K.indicator fun _ => (2 * C) ^ 2) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun p =>
          ((((hV.smooth _ (hmemsub p.1 p.2)).continuous_fderiv one_ne_zero).norm).pow
            2).aestronglyMeasurable
      · refine Eventually.of_forall fun p => Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hfd]
        by_cases hz : z ∈ K
        · rw [indicator_of_mem hz]
          have h2 : ‖fderiv ℝ (heightCut H G p.1) z - fderiv ℝ (heightCut H G p.2) z‖ ≤ 2 * C := by
            refine (norm_sub_le _ _).trans ?_
            linarith [hC p.1 z, hC p.2 z]
          exact pow_le_pow_left₀ (norm_nonneg _) h2 2
        · rw [indicator_of_notMem hz, hzero _ _ hz, hzero _ _ hz, sub_zero, norm_zero]
          norm_num
      · exact ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator
          hK.isClosed.measurableSet).restrict
      · refine ae_restrict_of_forall_mem hDm fun z hz => ?_
        obtain ⟨N, hN⟩ := heightCut_eventually_eq H G hG.heightSmooth.continuous (z := z) (hG.window z hz)
        refine tendsto_const_nhds.congr' ?_
        rw [EventuallyEq, eventually_atTop]
        refine ⟨(N, N), fun p hp => ?_⟩
        rw [hfd, (hN p.1 hp.1).fderiv_eq, (hN p.2 hp.2).fderiv_eq, sub_self, norm_zero]
        norm_num
    simpa using hlim.const_mul (2 * Real.pi)⁻¹
  have hcauchy : CauchySeq fun n => gradFeat D (heightCut H G n) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have h3 := (Real.continuous_sqrt.tendsto 0).comp henergy
    simp only [Real.sqrt_zero] at h3
    refine h3.congr fun p => ?_
    simp only [Function.comp_apply]
    rw [← norm_gradFeat_sq (hV.smooth _ (hmemsub p.1 p.2)) (hV.energy _ (hmemsub p.1 p.2)),
      ← hsub, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  exact cauchySeq_tendsto_of_complete hcauchy

theorem locallyIntegrableOn_heightCut {H G : ℂ → ℝ} (hG : SmoothCut W H G) :
    LocallyIntegrableOn G (points W) :=
  (hG.smooth.continuousOn.mono hG.window).locallyIntegrableOn W.isOpen.measurableSet

/-- **The approximants converge as distributions on `W`.** -/
theorem tendsto_integral_heightCut {H G : ℂ → ℝ} (hG : SmoothCut W H G)
    (φ : Test W) :
    Tendsto (fun n => ∫ z, heightCut H G n z * φ z) atTop (𝓝 (∫ z, G z * φ z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖G z * φ z‖) (fun n => ?_)
    (N4_1.integrable_mul_test_locW (locallyIntegrableOn_heightCut hG) φ).norm
    (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · exact ((heightCut_smooth hG n).continuous.mul φ.continuous).aestronglyMeasurable
  · rw [heightCut, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs (heightLift H n z)]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (heightLift_abs_le H n z)
  · by_cases hz : z ∈ points W
    · obtain ⟨N, hN⟩ := heightCut_eventually_eq H G hG.heightSmooth.continuous (hG.window z hz)
      refine tendsto_const_nhds.congr' ?_
      rw [EventuallyEq, eventually_atTop]
      exact ⟨N, fun n hn => by rw [(hN n hn).eq_of_nhds]⟩
    · have hφz : φ z = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))
      simp [hφz]

theorem heightCut_energyRep {W : Window} {H G : ℂ→ℝ} (hW : ZBAdmissible W)
    (hne : (points W).Nonempty) (hG : SmoothCut W H G) :
    ∃ v : gradClosure W (zeroSpace W),EnergyRep v G := by
  obtain ⟨v,hv⟩ := exists_tendsto_gradFeat_heightCut hG
  let f : ℕ→zsSub W := fun n=>⟨heightCut H G n,heightCut_zeroSpace hG n⟩
  have hm : v∈gradClosure W (zeroSpace W) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hv
      (Eventually.of_forall fun n=>(gradLin W (f n)).2)
  let v' : gradClosure W (zeroSpace W) := ⟨v,hm⟩
  have hlim : Tendsto (fun n=>gradLin W (f n)) atTop (𝓝 v') :=
    tendsto_subtype_rng.2 hv
  refine ⟨v',fun φ=>?_⟩
  have hPairLim := Filter.Tendsto.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=testVector φ)) hlim
  change Tendsto (fun n=>⟪testVector φ,gradLin W (f n)⟫) atTop
    (𝓝 ⟪testVector φ,v'⟫) at hPairLim
  have he (n : ℕ) : ⟪testVector φ,gradLin W (f n)⟫=
      ∫ z,heightCut H G n z*φ z :=
    inner_zbRiesz_gradFeat hW (exists_pos_energy_zeroSpace_m7d W.isOpen hne) φ (f n).2
  simp_rw [he] at hPairLim
  exact tendsto_nhds_unique hPairLim (tendsto_integral_heightCut hG φ)

end IGBlueprint.Lib.N24_3
