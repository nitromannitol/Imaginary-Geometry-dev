import IGBlueprint.Lib.N11_1FinTr
import LQGMetric.Field.HeatKernelSquareGreen6

/-! # Node 11.1: the trace bound

The harmonic function which represents a vector of `Perp D V` is a limit in weighted square mean of
functions of the energy space. Together with a cutoff this bounds the trace of the covariance which
`D` adds to `V`, along tests on the set where the cutoff is one. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Function
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open QuantumZipper.Thm11Asm (covVec covVec_mem inner_covVec_gradFeat)
open InteractingSLE.LocalSets
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

variable {D V : Set ℂ}

theorem zs_sub {f g : ℂ → ℝ} (hf : f ∈ zeroSpace D) (hg : g ∈ zeroSpace D) :
    (fun z => f z - g z) ∈ zeroSpace D := (zsSub D).sub_mem hf hg

/-- A vector of the energy space is a limit of functions. -/
theorem exists_seq (hD : IsOpen D) {e : GradSpace D} (he : e ∈ gradClosure D (zeroSpace D)) :
    ∃ f : ℕ → ℂ → ℝ, (∀ n, f n ∈ zeroSpace D) ∧
      Tendsto (fun n => gradFeat D (f n)) atTop (𝓝 e) := by
  have hmem : (⟨e, he⟩ : gradClosure D (zeroSpace D)) ∈
      closure (range (gradLin (⟨D, hD⟩ : Opens ℂ))) := denseRange_gradLin _ _
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose f hf using hv
  refine ⟨fun n => (f n).1, fun n => (f n).2, ?_⟩
  have := (continuous_subtype_val.tendsto _).comp hlim
  refine this.congr fun n => ?_
  simp only [Function.comp_apply, ← hf n]
  rfl

/-- A function without energy is zero. -/
theorem eq_zero_of_energy {f : ℂ → ℝ} (hf : f ∈ zeroSpace H) (h0 : energyC f = 0) (z : ℂ) :
    f z = 0 := by
  obtain ⟨C, -, hC⟩ := N4_1Field.poincare (‖z‖ + 1)
  have h1 := hC f hf
  rw [h0, mul_zero] at h1
  have hi : Integrable fun z => f z ^ 2 := N4_1Field.integrable_sq hf.1.continuous hf.2.1
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae (μ := volume) (Eventually.of_forall
    fun z => sq_nonneg (f z)) hi.integrableOn).1 (le_antisymm h1 (integral_nonneg fun _ => sq_nonneg _))
  have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by simp
  have h3 := Measure.eqOn_of_ae_eq (μ := volume) h2 (hf.1.continuous.pow 2).continuousOn
    continuousOn_const (by rw [Metric.isOpen_ball.interior_eq]; exact subset_closure)
  simpa using h3 hz

/-- The pairing of a function with a test. -/
theorem inner_pair (hD : IsOpen D) (hDH : D ⊆ H) {f : ℂ → ℝ} (hf : f ∈ zeroSpace D)
    (φ : TestOn upperHalfPlaneOpens) : ⟪gradFeat D f, covVec D φ⟫ = ∫ z, f z * φ z := by
  have e0 : ∫ z in D, φ z * f z = ∫ z, f z * φ z := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hf.2.2 h'), mul_zero]]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [← e0]
  by_cases hpos : ∃ g ∈ zeroSpace D, 0 < dirichletEnergyOn D g
  · rw [real_inner_comm]
    exact inner_covVec_gradFeat hD hDH (toTestFunH φ) hpos hf
  · rw [gradFeat_eq_zero_of_nopos subset_rfl hpos hf, inner_zero_left]
    have h0 : dirichletEnergyOn D f = 0 :=
      le_antisymm (not_lt.1 fun hlt => hpos ⟨f, hf, hlt⟩) (energy_nonneg _ _)
    simp [eq_zero_of_energy (zeroSpace_mono hDH hf)
      (by rw [← h0]; exact (energy_eq_of_tsupport_subset hf.2.2).symm)]

theorem norm_sub_sq {f g : ℂ → ℝ} (hf : f ∈ zeroSpace D) (hg : g ∈ zeroSpace D) :
    energyC (fun z => f z - g z) = ‖gradFeat D f - gradFeat D g‖ ^ 2 := by
  rw [← gradFeat_sub_of_mem hf hg]
  exact (norm_gradFeat_sq_eq_energyC (zs_sub hf hg)).symm

/-! ### Convergence to the representative -/

theorem local_limit (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D)
    {e : GradSpace D} {g : ℂ → ℝ} (hg : Rep D V e g) {f : ℕ → ℂ → ℝ}
    (hf : ∀ n, f n ∈ zeroSpace D) (hfe : Tendsto (fun n => gradFeat D (f n)) atTop (𝓝 e)) (r : ℝ) :
    Tendsto (fun n => ∫⁻ z in V ∩ Metric.ball 0 r, ENNReal.ofReal ((f n z - g z) ^ 2)) atTop
      (𝓝 0) := by
  set B := V ∩ Metric.ball (0 : ℂ) r with hB
  have hBo : IsOpen B := hV.inter Metric.isOpen_ball
  have hL : ∀ n, MemLp (f n) 2 (volume.restrict B) := fun n =>
    (((hf n).1.continuous.memLp_of_hasCompactSupport (hf n).2.1).restrict B)
  obtain ⟨C, hC0, hC⟩ := N4_1Field.poincare r
  have hsq : ∀ n m, ‖(hL n).toLp _ - (hL m).toLp _‖ ^ 2 ≤
      C * ‖gradFeat D (f n) - gradFeat D (f m)‖ ^ 2 := fun n m => by
    rw [← MemLp.toLp_sub, ← norm_sub_sq (hf n) (hf m), ← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : ∫ z in B, ⟪((hL n).sub (hL m)).toLp _ z, ((hL n).sub (hL m)).toLp _ z⟫ =
        ∫ z in B, (f n z - f m z) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [((hL n).sub (hL m)).coeFn_toLp] with z hz
      rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      rfl
    rw [h1]
    refine le_trans ?_ (hC _ (zeroSpace_mono hDH (zs_sub (hf n) (hf m))))
    have hi : Integrable fun z => (f n z - f m z) ^ 2 :=
      N4_1Field.integrable_sq ((hf n).1.continuous.sub (hf m).1.continuous)
        (zs_sub (hf n) (hf m)).2.1
    exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      inter_subset_right.eventuallyLE
  have hcau : CauchySeq fun n => (hL n).toLp _ := by
    have h1 := hfe.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 (ε / √(C + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h2 := hN m hm n hn
    rw [dist_eq_norm] at h2 ⊢
    have h3 := hsq m n
    have h4 : ‖gradFeat D (f m) - gradFeat D (f n)‖ ^ 2 < ε ^ 2 / (C + 1) := by
      rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ C + 1), ← div_pow]
      exact pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero
    refine lt_of_pow_lt_pow_left₀ 2 hε.le (h3.trans_lt ?_)
    have h5 : (C + 1) * ‖gradFeat D (f m) - gradFeat D (f n)‖ ^ 2 < ε ^ 2 := by
      rwa [lt_div_iff₀' (by positivity)] at h4
    nlinarith [sq_nonneg ‖gradFeat D (f m) - gradFeat D (f n)‖]
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcau
  have hFm : MemLp F 2 (volume.restrict B) := Lp.memLp F
  have hfin : volume B < ⊤ := (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict B) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hFg : F =ᵐ[volume.restrict B] g := by
    have hgc : ContinuousOn g B := fun z hz =>
      (hg.1 z hz.1).1.continuousAt.continuousWithinAt
    have hFi : IntegrableOn F B := hFm.integrable one_le_two
    have h1 := hBo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
      (f := fun z => F z - g z)
      (hFi.locallyIntegrableOn.sub (hgc.locallyIntegrableOn hBo.measurableSet)) ?_
    · rw [Filter.EventuallyEq, ae_restrict_iff' hBo.measurableSet]
      filter_upwards [h1] with z hz hzB
      exact sub_eq_zero.1 (hz hzB)
    intro ψ hψ hψc hψB
    set φ : TestOn upperHalfPlaneOpens :=
      ⟨ψ, hψ, hψc, hψB.trans (inter_subset_left.trans (hVD.trans hDH))⟩ with hφ
    have hψL : MemLp ψ 2 (volume.restrict B) :=
      (hψ.continuous.memLp_of_hasCompactSupport hψc).restrict B
    have a1 : Tendsto (fun n => ∫ z in B, f n z * ψ z) atTop (𝓝 (∫ z in B, F z * ψ z)) := by
      have h2 := hF.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hψL.toLp _))
      have h3 : ∀ G : Lp ℝ 2 (volume.restrict B), ⟪G, hψL.toLp _⟫ = ∫ z in B, G z * ψ z := by
        intro G
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hψL.coeFn_toLp] with z hz
        rw [hz, real_inner_eq_re_inner]
        simp [mul_comm]
      simp_rw [h3] at h2
      refine h2.congr fun n => integral_congr_ae ?_
      filter_upwards [(hL n).coeFn_toLp] with z hz
      rw [hz]
    have hBi : ∀ u : ℂ → ℝ, ∫ z in B, u z * ψ z = ∫ z, u z * ψ z := fun u =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hψB h'), mul_zero]
    have a2 : Tendsto (fun n => ∫ z in B, f n z * ψ z) atTop (𝓝 (∫ z in B, g z * ψ z)) := by
      have h2 := hfe.inner (𝕜 := ℝ) (tendsto_const_nhds (x := covVec D φ))
      rw [hg.2 φ (hψB.trans inter_subset_left)] at h2
      rw [hBi g]
      refine h2.congr fun n => ?_
      rw [inner_pair hD hDH (hf n), hBi]
      rfl
    have a3 := tendsto_nhds_unique a1 a2
    have iF : Integrable (fun z => F z * ψ z) (volume.restrict B) := hFm.integrable_mul hψL
    have ig : Integrable (fun z => g z * ψ z) := by
      have hc : Continuous fun z => g z * ψ z := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hz : z ∈ tsupport ψ
        · exact (hgc.continuousAt (hBo.mem_nhds (hψB hz))).mul hψ.continuous.continuousAt
        · have h0 : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
          refine (continuousAt_const (y := (0 : ℝ))).congr ?_
          filter_upwards [h0] with w hw
          simp [hw]
      exact hc.integrable_of_hasCompactSupport hψc.mul_left
    have hs : ∀ z ∉ B, ψ z • (F z - g z) = 0 := fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun h' => hz (hψB h'), zero_smul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
    have : ∀ z, ψ z • (F z - g z) = F z * ψ z - g z * ψ z := fun z => by
      rw [smul_eq_mul]; ring
    simp_rw [this]
    rw [integral_sub iF ig.integrableOn, a3, sub_self]
  have h5 : Tendsto (fun n => ENNReal.ofReal (‖(hL n).toLp _ - F‖ ^ 2)) atTop (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 hF).pow 2)
    rw [zero_pow two_ne_zero] at this
    have h8 := (ENNReal.continuous_ofReal.tendsto 0).comp this
    rw [ENNReal.ofReal_zero] at h8
    exact h8
  refine h5.congr fun n => ?_
  have h6 : ((hL n).toLp _ - F : Lp ℝ 2 (volume.restrict B)) = ((hL n).sub hFm).toLp _ := by
    rw [MemLp.toLp_sub (hL n) hFm, Lp.toLp_coeFn F hFm]
  have h7 : ‖(hL n).toLp _ - F‖ ^ 2 = ∫ z in B, (f n z - F z) ^ 2 := by
    rw [h6, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((hL n).sub hFm).coeFn_toLp] with z hz
    rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rfl
  have h9 : Integrable (fun z => (f n z - F z) ^ 2) (volume.restrict B) :=
    ((hL n).sub hFm).integrable_sq
  rw [h7, ofReal_integral_eq_lintegral_ofReal h9 (Eventually.of_forall fun _ => sq_nonneg _)]
  refine lintegral_congr_ae ?_
  filter_upwards [hFg] with z hz
  rw [hz]

/-- The same limit with a weight which the energy controls. -/
theorem weight_limit (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D)
    {e : GradSpace D} {g : ℂ → ℝ} (hg : Rep D V e g) {f : ℕ → ℂ → ℝ}
    (hf : ∀ n, f n ∈ zeroSpace D) (hfe : Tendsto (fun n => gradFeat D (f n)) atTop (𝓝 e))
    {w : ℂ → ℝ} (hw0 : ∀ z, 0 ≤ w z) (hwm : Measurable w) {C : ℝ} (hC0 : 0 ≤ C)
    (hW : ∀ f ∈ zeroSpace D, ∫⁻ z in V, ENNReal.ofReal (w z * f z ^ 2) ≤
      ENNReal.ofReal (C * energyC f)) :
    Tendsto (fun n => ∫⁻ z in V, ENNReal.ofReal (w z * (f n z - g z) ^ 2)) atTop (𝓝 0) := by
  have hgm : AEMeasurable g (volume.restrict V) :=
    ContinuousOn.aemeasurable (fun z hz => (hg.1 z hz).1.continuousAt.continuousWithinAt)
      hV.measurableSet
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * ENNReal.ofReal δ ≤ ε := by
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    refine ⟨δ, by exact_mod_cast hδ, ?_⟩
    rw [ENNReal.ofReal_coe_nnreal, mul_comm]
    exact (ENNReal.le_div_iff_mul_le (by simp) (by simp)).1 hδε.le
  have h1 := hfe.cauchySeq
  rw [Metric.cauchySeq_iff] at h1
  obtain ⟨N, hN⟩ := h1 (√(δ / (C + 1))) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h2 : ∀ m ≥ N, ∫⁻ z in V, ENNReal.ofReal (w z * (f n z - f m z) ^ 2) ≤ ENNReal.ofReal δ :=
    fun m hm => by
      refine (hW _ (zs_sub (hf n) (hf m))).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [norm_sub_sq (hf n) (hf m)]
      have h3 := hN n hn m hm
      rw [dist_eq_norm] at h3
      have h4 : ‖gradFeat D (f n) - gradFeat D (f m)‖ ^ 2 ≤ δ / (C + 1) := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ δ / (C + 1))]
        exact pow_le_pow_left₀ (norm_nonneg _) h3.le 2
      calc C * ‖gradFeat D (f n) - gradFeat D (f m)‖ ^ 2 ≤ (C + 1) * (δ / (C + 1)) :=
            mul_le_mul (by linarith) h4 (sq_nonneg _) (by positivity)
        _ = δ := by field_simp
  set A : ℕ → Set ℂ := fun k => V ∩ Metric.ball 0 k ∩ {z | w z ≤ k} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    (hV.measurableSet.inter Metric.isOpen_ball.measurableSet).inter (measurableSet_le hwm measurable_const)
  have hAmono : Monotone A := fun k l hkl z hz =>
    ⟨⟨hz.1.1, Metric.ball_subset_ball (by exact_mod_cast hkl) hz.1.2⟩,
      le_trans (show w z ≤ k from hz.2) (by exact_mod_cast hkl)⟩
  have hAU : ⋃ k, A k = V := by
    refine subset_antisymm (iUnion_subset fun k z hz => hz.1.1) fun z hz => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt (max ‖z‖ (w z))
    exact mem_iUnion.2 ⟨k, ⟨hz, by simpa using (le_max_left _ _).trans_lt hk⟩,
      ((le_max_right _ _).trans_lt hk).le⟩
  refine le_trans ?_ hδ
  rw [← hAU, setLIntegral_iUnion_of_directed _ hAmono.directed_le]
  refine iSup_le fun k => ?_
  have h3 : ∀ m ≥ N, ∫⁻ z in A k, ENNReal.ofReal (w z * (f n z - g z) ^ 2) ≤
      2 * ENNReal.ofReal δ + 2 * (ENNReal.ofReal k *
        ∫⁻ z in V ∩ Metric.ball 0 (k : ℝ), ENNReal.ofReal ((f m z - g z) ^ 2)) := by
    intro m hm
    have a1 : ∫⁻ z in A k, ENNReal.ofReal (w z * (f n z - f m z) ^ 2) ≤ ENNReal.ofReal δ :=
      (lintegral_mono_set fun z hz => hz.1.1).trans (h2 m hm)
    have a2 : ∫⁻ z in A k, ENNReal.ofReal (w z * (f m z - g z) ^ 2) ≤ ENNReal.ofReal k *
        ∫⁻ z in V ∩ Metric.ball 0 (k : ℝ), ENNReal.ofReal ((f m z - g z) ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' (hAm k) fun z hz => ?_).trans
        (lintegral_mono_set fun z hz => hz.1)
      rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hz.2 (sq_nonneg _))
    have hfm : ∀ m, Measurable (f m) := fun m => (hf m).1.continuous.measurable
    have a3 : ∫⁻ z in A k, ENNReal.ofReal (w z * (f n z - g z) ^ 2) ≤
        ∫⁻ z in A k, (2 * ENNReal.ofReal (w z * (f n z - f m z) ^ 2) +
          2 * ENNReal.ofReal (w z * (f m z - g z) ^ 2)) := by
      refine lintegral_mono fun z => ?_
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add
          (mul_nonneg zero_le_two (mul_nonneg (hw0 z) (sq_nonneg _)))
          (mul_nonneg zero_le_two (mul_nonneg (hw0 z) (sq_nonneg _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have := mul_nonneg (hw0 z) (sq_nonneg ((f n z - f m z) - (f m z - g z)))
      nlinarith [this]
    refine a3.trans ?_
    rw [lintegral_add_left (by
      exact ((hwm.mul (((hfm n).sub (hfm m)).pow_const 2)).ennreal_ofReal).const_mul 2),
      lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    gcongr
  have h4 := local_limit hD hDH hV hVD hg hf hfe k
  have h5 : Tendsto (fun m => 2 * ENNReal.ofReal δ + 2 * (ENNReal.ofReal k *
      ∫⁻ z in V ∩ Metric.ball 0 (k : ℝ), ENNReal.ofReal ((f m z - g z) ^ 2))) atTop
      (𝓝 (2 * ENNReal.ofReal δ + 2 * (ENNReal.ofReal k * 0))) :=
    tendsto_const_nhds.add (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h4
      (Or.inr ENNReal.ofReal_ne_top)) (Or.inr (by simp)))
  rw [mul_zero, mul_zero, add_zero] at h5
  exact ge_of_tendsto h5 (eventually_ge_atTop N |>.mono h3)

end IGBlueprint.Lib.N11_1FinCov
