import IGBlueprint.Lib.N25_1FinPolar
import IGBlueprint.Lib.N25_1FinGridB
import IGBlueprint.Lib.N25_1FinLoc

/-!
# Node 25.1: cutting out finitely many points

`exists_cutK`: a test function may be replaced, at arbitrarily small cost in energy and in one
pairing, by one supported off a grid neighbourhood of a finite set. `exists_blow`: a density of
nonzero mass has arbitrarily large pairings with such functions, relative to the energy.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped Real ENNReal ContDiff

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm InteractingSLE.Sec6

theorem norm_gd_up_sub {U : Opens ℂ} (f g : zsSub (U : Set ℂ)) :
    ‖gd (up f) - gd (up g)‖ ^ 2 = gradEnergy (f.1 - g.1) := by
  rw [← map_sub]; exact norm_gd_sq (up f - up g)

/-- One point. -/
theorem cut_one {U : Opens ℂ} (f : zsSub (U : Set ℂ)) (χ : TestC) (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ f' : zsSub (U : Set ℂ), tsupport f'.1 ⊆ tsupport f.1 ∧ p ∉ tsupport f'.1 ∧
      ‖gd (up f) - gd (up f')‖ ≤ ε ∧ |(∫ z, χ z * f.1 z) - ∫ z, χ z * f'.1 z| ≤ ε := by
  have hf : ContDiff ℝ ∞ f.1 := f.2.1
  have hfc : HasCompactSupport f.1 := f.2.2.1
  -- the pairing
  have h1 : Tendsto (fun r => ∫ z, χ z * (f.1 z * logCutoff p r z)) (𝓝[>] 0) (𝓝 0) := by
    have hb : Integrable fun z => ‖χ z * f.1 z‖ :=
      ((χ.continuous.mul hf.continuous).integrable_of_hasCompactSupport
        (hfc.mul_left (f := (χ : ℂ → ℝ)))).norm
    have h2 : Tendsto (fun r => ∫ z, χ z * (f.1 z * logCutoff p r z)) (𝓝[>] 0)
        (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hb ?_
      · filter_upwards [small_radii] with r hr
        exact (χ.continuous.mul (hf.continuous.mul
          (contDiff_logCutoff hr.1 hr.2).continuous)).aestronglyMeasurable
      · refine Eventually.of_forall fun r => ae_of_all _ fun z => ?_
        rw [← mul_assoc, norm_mul, Real.norm_of_nonneg (logCutoff_nonneg z)]
        exact mul_le_of_le_one_right (norm_nonneg _) (logCutoff_le_one z)
      · have h0 : ∀ᵐ z : ℂ, z ≠ p := by simp [ae_iff, measure_singleton]
        filter_upwards [h0] with z hz
        simpa using ((tendsto_logCutoff_zero hz).const_mul (f.1 z)).const_mul (χ z)
    simpa using h2
  have h3 := (tendsto_prod hf hfc p).const_mul (2 * π)⁻¹
  rw [mul_zero] at h3
  have h4 := h1.abs
  rw [abs_zero] at h4
  obtain ⟨r, hr, h5, h6⟩ := (small_radii.and ((h3.eventually (ge_mem_nhds (pow_pos hε 2))).and
    (h4.eventually (ge_mem_nhds hε)))).exists
  have hl := contDiff_logCutoff (p := p) hr.1 hr.2
  have hsub : tsupport (fun z => f.1 z * (1 - logCutoff p r z)) ⊆ tsupport f.1 :=
    tsupport_mul_subset_left
  let f' : zsSub (U : Set ℂ) := ⟨fun z => f.1 z * (1 - logCutoff p r z),
    hf.mul (contDiff_const.sub hl), hfc.mul_right, hsub.trans f.2.2.2⟩
  have e : f.1 - f'.1 = fun w => f.1 w * logCutoff p r w := by
    funext w; show f.1 w - f.1 w * (1 - logCutoff p r w) = _; ring
  refine ⟨f', hsub, ?_, ?_, ?_⟩
  · refine notMem_tsupport_iff_eventuallyEq.2 ?_
    filter_upwards [Metric.ball_mem_nhds p hr.1] with w hw
    show f.1 w * (1 - logCutoff p r w) = 0
    rw [logCutoff_eq_one hr.1 hr.2 (by rw [← dist_eq_norm]; exact (mem_ball.1 hw).le), sub_self,
      mul_zero]
  · refine le_of_sq_le_sq ?_ hε.le
    rw [norm_gd_up_sub, e]
    exact h5
  · have i1 : Integrable fun z => χ z * f.1 z :=
      (χ.continuous.mul hf.continuous).integrable_of_hasCompactSupport
        (hfc.mul_left (f := (χ : ℂ → ℝ)))
    have i2 : Integrable fun z => χ z * f'.1 z :=
      (χ.continuous.mul f'.2.1.continuous).integrable_of_hasCompactSupport
        (f'.2.2.1.mul_left (f := (χ : ℂ → ℝ)))
    rw [← integral_sub i1 i2]
    have e2 : (fun z => χ z * f.1 z - χ z * f'.1 z) = fun z => χ z * (f.1 z * logCutoff p r z) := by
      funext z; show χ z * f.1 z - χ z * (f.1 z * (1 - logCutoff p r z)) = _; ring
    rw [e2]; exact h6

/-- Finitely many points. -/
theorem cut_finite {U : Opens ℂ} (χ : TestC) {K : Set ℂ} (hK : K.Finite) :
    ∀ (f : zsSub (U : Set ℂ)) {ε : ℝ}, 0 < ε → ∃ f' : zsSub (U : Set ℂ),
      tsupport f'.1 ⊆ tsupport f.1 ∧ Disjoint K (tsupport f'.1) ∧
      ‖gd (up f) - gd (up f')‖ ≤ ε ∧ |(∫ z, χ z * f.1 z) - ∫ z, χ z * f'.1 z| ≤ ε := by
  induction K, hK using Set.Finite.induction_on with
  | empty =>
    intro f ε hε
    exact ⟨f, Subset.rfl, disjoint_bot_left, by rw [sub_self, norm_zero]; exact hε.le, by
      rw [sub_self, abs_zero]; exact hε.le⟩
  | @insert p K _ _ ih =>
    intro f ε hε
    obtain ⟨f₁, a1, a2, a3, a4⟩ := ih f (half_pos hε)
    obtain ⟨f₂, b1, b2, b3, b4⟩ := cut_one f₁ χ p (half_pos hε)
    refine ⟨f₂, b1.trans a1, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro z (rfl | hz) hz'
      · exact b2 hz'
      · exact Set.disjoint_left.1 a2 hz (b1 hz')
    · have h1 := norm_sub_le_norm_sub_add_norm_sub (gd (up f)) (gd (up f₁)) (gd (up f₂))
      linarith
    · have h1 := abs_sub_le (∫ z, χ z * f.1 z) (∫ z, χ z * f₁.1 z) (∫ z, χ z * f₂.1 z)
      linarith

theorem isClosed_gset (K : Set ℂ) (n : ℕ) : IsClosed (gset K n) := isClosed_cells n (picks K n)

/-- A compact set off a closed set misses a grid neighbourhood. -/
theorem exists_disjoint_gset {K C : Set ℂ} (hK : IsClosed K) (hC : IsCompact C)
    (h : Disjoint K C) : ∃ n, C ⊆ (gset K n)ᶜ := by
  refine hC.elim_directed_cover (fun n => (gset K n)ᶜ) (fun n => (isClosed_gset K n).isOpen_compl)
    (fun z hz => ?_) fun n m => ⟨max n m, compl_subset_compl.2 (gset_anti K (le_max_left n m)),
      compl_subset_compl.2 (gset_anti K (le_max_right n m))⟩
  obtain ⟨n, hn⟩ := exists_notMem_gset (K := K) (z := z) (by
    rw [hK.closure_eq]; exact fun hz' => Set.disjoint_left.1 h hz' hz)
  exact mem_iUnion.2 ⟨n, hn⟩

/-- **Cutting out a finite set.** -/
theorem exists_cutK {U : Opens ℂ} (χ : TestC) {K : Set ℂ} (hK : K.Finite) (f : zsSub (U : Set ℂ))
    {ε : ℝ} (hε : 0 < ε) : ∃ n, ∃ f' : zsSub (off U (gset K n) (isClosed_gset K n) : Set ℂ),
      ‖gd (up f) - gd (up f')‖ ≤ ε ∧ |(∫ z, χ z * f.1 z) - ∫ z, χ z * f'.1 z| ≤ ε := by
  obtain ⟨f', -, h2, h3, h4⟩ := cut_finite χ hK f hε
  obtain ⟨n, hn⟩ := exists_disjoint_gset hK.isClosed f'.2.2.1.isCompact h2
  exact ⟨n, ⟨f'.1, f'.2.1, f'.2.2.1, fun z hz => ⟨f'.2.2.2 hz, hn hz⟩⟩, h3, h4⟩

/-- Functions of small energy equal to one on a disk. -/
theorem exists_plateau (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : zsSub ((⊤ : Opens ℂ) : Set ℂ), (∀ z, ‖z‖ ≤ R → g.1 z = 1) ∧ ‖gd g‖ ≤ ε := by
  have h3 := (tendsto_energy 0).const_mul (2 * π)⁻¹
  rw [mul_zero] at h3
  obtain ⟨r, hr, h5⟩ := (small_radii.and (h3.eventually (ge_mem_nhds (pow_pos hε 2)))).exists
  have hl := contDiff_logCutoff (p := 0) hr.1 hr.2
  have hlc := compact_logCutoff (p := 0) hr.1 hr.2
  set c : ℝ := r / (|R| + 1) with hc
  have hc0 : 0 < c := by have := hr.1; positivity
  let g₀ : ℂ → ℝ := fun z => logCutoff 0 r (c • z)
  have hg : ContDiff ℝ ∞ g₀ := hl.comp (contDiff_const_smul c)
  have hgc : HasCompactSupport g₀ :=
    hlc.comp_homeomorph (Homeomorph.smulOfNeZero c hc0.ne')
  refine ⟨⟨g₀, hg, hgc, subset_univ _⟩, fun z hz => ?_, ?_⟩
  · refine logCutoff_eq_one hr.1 hr.2 ?_
    rw [sub_zero, norm_smul, Real.norm_of_nonneg hc0.le, hc, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by have := le_abs_self R; linarith) hr.1.le
  · refine le_of_sq_le_sq ?_ hε.le
    rw [norm_gd_sq]
    refine le_trans (le_of_eq ?_) h5
    show (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ g₀ z‖ ^ 2 = _
    have e : (fun z => ‖fderiv ℝ g₀ z‖ ^ 2) =
        fun z => c ^ 2 * (fun w => ‖fderiv ℝ (logCutoff 0 r) w‖ ^ 2) (c • z) := funext fun z => by
      show ‖fderiv ℝ (fun z => logCutoff 0 r (c • z)) z‖ ^ 2 = _
      rw [fderiv_comp_smul, norm_smul, Real.norm_of_nonneg hc0.le, mul_pow]
    have e2 := Measure.integral_comp_smul volume (fun w => ‖fderiv ℝ (logCutoff 0 r) w‖ ^ 2) c
    rw [Complex.finrank_real_complex, abs_of_pos (inv_pos.2 (pow_pos hc0 2)), smul_eq_mul] at e2
    rw [e, integral_const_mul, e2, ← mul_assoc (c ^ 2), mul_inv_cancel₀ (pow_pos hc0 2).ne',
      one_mul]

/-- **Blow-up for nonzero mass.** -/
theorem exists_blow (χ : TestC) (h0 : ∫ z, χ z ≠ 0) {K : Set ℂ} (hK : K.Finite) {ε : ℝ}
    (hε : 0 < ε) : ∃ n, ∃ f : zsSub (off (⊤ : Opens ℂ) (gset K n) (isClosed_gset K n) : Set ℂ),
      ‖gd (up f)‖ ≤ ε ∧ |∫ z, χ z| / 2 ≤ |∫ z, χ z * f.1 z| := by
  obtain ⟨R, hR⟩ := χ.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨g, hg1, hg2⟩ := exists_plateau R (half_pos hε)
  have e : ∫ z, χ z * g.1 z = ∫ z, χ z := integral_congr_ae (ae_of_all _ fun z => by
    show χ z * g.1 z = χ z
    by_cases hz : z ∈ tsupport (χ : ℂ → ℝ)
    · rw [hg1 z (mem_closedBall_zero_iff.1 (hR hz)), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul])
  have hm : 0 < |∫ z, χ z| := abs_pos.2 h0
  obtain ⟨n, f, h1, h2⟩ := exists_cutK χ hK g (lt_min (half_pos hε) (half_pos hm))
  refine ⟨n, f, ?_, ?_⟩
  · have h3 := norm_sub_norm_le (gd (up f)) (gd (up g))
    rw [norm_sub_rev] at h3
    have h4 := h1.trans (min_le_left _ _)
    have h5 : ‖gd (up g)‖ ≤ ε / 2 := hg2
    linarith
  · rw [e] at h2
    have h3 := abs_sub_abs_le_abs_sub (∫ z, χ z) (∫ z, χ z * f.1 z)
    have h4 := h2.trans (min_le_right _ _)
    linarith

end IGBlueprint.Lib.N25_1Fin
