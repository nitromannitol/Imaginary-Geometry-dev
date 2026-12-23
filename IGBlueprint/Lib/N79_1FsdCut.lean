import IGBlueprint.Lib.N21_3Punct
import IGBlueprint.Lib.WeakReflect
import IGBlueprint.Lib.N24_2FinProj
import IGBlueprint.Lib.N21_1DiskKilled

/-!
# Node 79.1, `DiskStep`: cutting a hole at the centre of the disc

`Hole ψ`: a sequence of tests `u n` which vanish near 0 and are dominated by `ψ`, with `u n = ψ` off a ball which shrinks to 0. The variance of `ψ - u n` goes to 0 (Poincaré),
and so does the energy of `ψ - u n`, since a point has no capacity (`exists_hole`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Fsd

open IGBlueprint IGBlueprint.Lib.N21_1Pair IGBlueprint.Lib.N24_2Fin
open QuantumZipper QuantumZipper.K3 InteractingSLE.LocalSets

/-- The variance of a test of the disc is at most a multiple of its square integral. -/
theorem cov_le_sq (e : DiskTest) : greenCov (points dWin) e e ≤ 8 * π * ∫ z, e z ^ 2 := by
  have h0 : 0 ≤ ∫ z, e z ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hpi := Real.pi_pos
  refine InteractingSLE.Sobolev.zeroGFFTestCov_le_of_forall diskWin_admissible (by positivity) fun f hf => ?_
  have hfc := hf.1.continuous
  have i1 : Integrable fun z => f z ^ 2 := (hfc.pow 2).integrable_of_hasCompactSupport (by
    have := hf.2.1.mul_left (f := f)
    simpa only [pow_two] using this)
  have i2 : Integrable fun z => e z ^ 2 := (e.continuous.pow 2).integrable_of_hasCompactSupport (by
    have := e.hasCompactSupport.mul_left (f := e)
    simpa only [pow_two] using this)
  have i3 : Integrable fun z => f z * e z := (hfc.mul e.continuous).integrable_of_hasCompactSupport e.hasCompactSupport.mul_left
  -- Cauchy-Schwarz
  have h1 : (∫ z, f z * e z) ^ 2 ≤ (∫ z, f z ^ 2) * ∫ z, e z ^ 2 := by
    have key : ∀ t : ℝ, 0 ≤ (∫ z, e z ^ 2) * (t * t) + (2 * ∫ z, f z * e z) * t + ∫ z, f z ^ 2 := fun t => by
      have : ∫ z, (f z + t * e z) ^ 2 = (∫ z, e z ^ 2) * (t * t) + (2 * ∫ z, f z * e z) * t + ∫ z, f z ^ 2 := by
        have e1 : ∀ z, (f z + t * e z) ^ 2 = (t * t) * e z ^ 2 + (2 * t) * (f z * e z) + f z ^ 2 := fun z => by ring
        simp only [e1]
        have j1 : Integrable fun z => t * t * e z ^ 2 + 2 * t * (f z * e z) := (i2.const_mul _).add (i3.const_mul _)
        rw [integral_add j1 i1, integral_add (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
        ring
      rw [← this]; exact integral_nonneg fun z => sq_nonneg _
    have := discrim_le_zero key
    unfold discrim at this
    nlinarith
  -- Poincaré
  have h2 : ∫ z, f z ^ 2 ≤ 4 * 1 ^ 2 * ∫ z, (fderiv ℝ f z Complex.I) ^ 2 := by
    refine WeakReflect.poincare (hf.1.of_le (by simp)) hf.2.1 (b := 0) fun z hz => ?_
    have h3 : z ∈ points dWin := hf.2.2 hz
    rw [points_diskWin] at h3
    rw [sub_zero]
    exact (Complex.abs_im_le_norm z).trans (mem_ball_zero_iff.1 h3).le
  have hsupp : ∀ z ∉ tsupport f, fderiv ℝ f z = 0 := fun z hz => fderiv_of_notMem_tsupport ℝ hz
  have hdc : Continuous (fderiv ℝ f) := hf.1.continuous_fderiv (by simp)
  have i4 : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := (hdc.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hf.2.1 fun z hz => by
      show ‖fderiv ℝ f z‖ ^ 2 = 0
      rw [hsupp z hz]; simp)
  have h3 : ∫ z, (fderiv ℝ f z Complex.I) ^ 2 ≤ ∫ z, ‖fderiv ℝ f z‖ ^ 2 := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _) i4 (ae_of_all _ fun z => ?_)
    show (fderiv ℝ f z Complex.I) ^ 2 ≤ _
    rw [← sq_abs, ← Real.norm_eq_abs]
    refine pow_le_pow_left₀ (norm_nonneg _) (((fderiv ℝ f z).le_opNorm _).trans_eq ?_) 2
    rw [Complex.norm_I, mul_one]
  have h4 : dirichletEnergyOn (dWin : Set ℂ) f = (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 := energy_eq_of_tsupport_subset hf.2.2
  rw [h4]
  calc (∫ z, f z * e z) ^ 2 ≤ _ := h1
    _ ≤ (4 * ∫ z, ‖fderiv ℝ f z‖ ^ 2) * ∫ z, e z ^ 2 := by gcongr; linarith
    _ = _ := by field_simp; ring

/-- A sequence of tests with a hole at 0 which approximates `ψ`. -/
structure Hole (ψ : DiskTest) (u : ℕ → DiskTest) : Prop where
  off : ∀ n, (0 : ℂ) ∉ tsupport (u n)
  supp : ∀ n, tsupport (u n) ⊆ tsupport ψ
  dom : ∀ n z, |u n z| ≤ |ψ z|
  lim : ∀ z ≠ 0, Tendsto (fun n => u n z) atTop (𝓝 (ψ z))
  cov : Tendsto (fun n => greenCov (points dWin) (ψ - u n : DiskTest) (ψ - u n : DiskTest)) atTop (𝓝 0)
  energy : Tendsto (fun n => ∫ z, (ψ - u n : DiskTest) z * dirTest (ψ - u n) z) atTop (𝓝 0)

/-- Dominated convergence for tests with a hole. -/
theorem lim_of_dom {ψ : DiskTest} {u : ℕ → DiskTest} (hd : ∀ n z, |u n z| ≤ |ψ z|) (hl : ∀ z ≠ 0, Tendsto (fun n => u n z) atTop (𝓝 (ψ z)))
    {g : ℂ → ℝ} (hg : IntegrableOn g (tsupport ψ)) : Tendsto (fun n => ∫ z, g z * u n z) atTop (𝓝 (∫ z, g z * ψ z)) := by
  have e : ∀ χ : DiskTest, (∀ z, |χ z| ≤ |ψ z|) → ∫ z, g z * χ z = ∫ z in tsupport ψ, g z * χ z := fun χ hχ =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      have h1 := hχ z
      rw [image_eq_zero_of_notMem_tsupport hz, abs_zero] at h1
      rw [abs_nonpos_iff.1 h1, mul_zero]).symm
  simp only [e _ (hd _), e ψ fun _ => le_rfl]
  obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖ * C) (fun n => hg.1.mul (u n).continuous.aestronglyMeasurable) (hg.norm.mul_const _)
    (fun n => ae_of_all _ fun z => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hd n z).trans (hC z)) (norm_nonneg _)
  · have h0 : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by rw [ae_iff]; simp
    exact (ae_restrict_of_ae h0).mono fun z hz => (hl z hz).const_mul _

theorem energy_norm (f : DiskTest) : ∫ z, f z * dirTest f z = energyC f := by
  rw [int_dir, real_inner_self_eq_norm_sq, ← N26_1Fin.energy_eq_norm (test_zs' f)]
  exact energy_eq_of_tsupport_subset f.tsupport_subset

/-- **A point has no capacity.** -/
theorem exists_hole (ψ : DiskTest) : ∃ u, Hole ψ u := by
  obtain ⟨B, hB⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  have hB' : ∀ x, |ψ x| ≤ B := hB
  let R : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let r : ℕ → ℝ := fun n => R n * Real.exp (-((n : ℝ) + 1)) / 2
  have hR0 : ∀ n, 0 < R n := fun n => by positivity
  have hr0 : ∀ n, 0 < r n := fun n => by have := hR0 n; positivity
  have h2r : ∀ n, 2 * r n < R n := fun n => by
    have h1 : Real.exp (-((n : ℝ) + 1)) < 1 := (Real.exp_lt_exp.2 (show -((n : ℝ) + 1) < 0 by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])).trans_eq Real.exp_zero
    have := hR0 n
    show 2 * (R n * Real.exp (-((n : ℝ) + 1)) / 2) < R n
    nlinarith
  have hlog : ∀ n, Real.log (R n / (2 * r n)) = (n : ℝ) + 1 := fun n => by
    have h1 : R n / (2 * r n) = Real.exp ((n : ℝ) + 1) := by
      have := (hR0 n).ne'
      show R n / (2 * (R n * Real.exp (-((n : ℝ) + 1)) / 2)) = _
      rw [show 2 * (R n * Real.exp (-((n : ℝ) + 1)) / 2) = R n * Real.exp (-((n : ℝ) + 1)) by ring, Real.exp_neg]
      field_simp
    rw [h1, Real.log_exp]
  let u : ℕ → DiskTest := fun n => ⟨fun z => logCutoff 0 (r n) (R n) z * ψ z, (IGBlueprint.Lib.N21_3.contDiff_logCutoff 0 (hr0 n) (h2r n)).mul ψ.contDiff,
    ψ.hasCompactSupport.mul_left, tsupport_mul_subset_right.trans ψ.tsupport_subset⟩
  have hu : ∀ n z, u n z = logCutoff 0 (r n) (R n) z * ψ z := fun n z => rfl
  have hdom : ∀ n z, |u n z| ≤ |ψ z| := fun n z => by
    have h1 := bubbleCutoff_logCutoff_mem_Icc 0 (r n) (R n) z
    rw [hu, abs_mul, abs_of_nonneg h1.1]
    exact mul_le_of_le_one_left (abs_nonneg _) h1.2
  have hRl : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ∀ z ≠ 0, Tendsto (fun n => u n z) atTop (𝓝 (ψ z)) := fun z hz => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hRl.eventually (Iio_mem_nhds (norm_pos_iff.2 hz))] with n hn
    rw [hu, bubbleCutoff_logCutoff_eq_one 0 (hr0 n) (h2r n) (by rw [sub_zero]; exact (le_of_lt hn)), one_mul]
  refine ⟨u, fun n => ?_, fun n => tsupport_mul_subset_right, hdom, hlim, ?_, ?_⟩
  · refine notMem_tsupport_iff_eventuallyEq.2 ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (by have := hr0 n; positivity : 0 < 2 * r n)] with y hy
    rw [mem_ball, dist_eq_norm] at hy
    show logCutoff 0 (r n) (R n) y * ψ y = 0
    rw [bubbleCutoff_logCutoff_eq_zero 0 (hr0 n) (h2r n) hy.le, zero_mul]
  · have h1 : Tendsto (fun n => ∫ z, (ψ - u n : DiskTest) z ^ 2) atTop (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
      have i1 : Integrable fun z => (2 * |ψ z|) ^ 2 := by
        refine ((continuous_const.mul ψ.continuous.abs).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.intro ψ.hasCompactSupport fun z hz => ?_)
        show (2 * |ψ z|) ^ 2 = 0
        rw [image_eq_zero_of_notMem_tsupport hz]; simp
      refine tendsto_integral_of_dominated_convergence _ (fun n => ((ψ - u n : DiskTest).continuous.pow 2).aestronglyMeasurable) i1
        (fun n => ae_of_all _ fun z => ?_) ?_
      · rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        show |ψ z - u n z| ≤ _
        linarith [abs_sub (ψ z) (u n z), hdom n z]
      · have h0 : ∀ᵐ z ∂(volume : Measure ℂ), z ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [h0] with z hz
        have := ((tendsto_const_nhds (x := ψ z)).sub (hlim z hz)).pow 2
        simpa using this
    rw [integral_zero] at h1
    have h2 := h1.const_mul (8 * π)
    rw [mul_zero] at h2
    exact squeeze_zero (fun n => N26_1Fin.greenCov_nonneg diskWin_admissible le_rfl _) (fun n => cov_le_sq _) h2
  · -- the energies converge from above, the products converge
    have hE : ∀ n, ∀ δ : ℝ, 0 < δ → energyC (u n) ≤ (1 + δ) * energyC ψ + (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1)) := fun n δ hδ => by
      have := IGBlueprint.Lib.N21_3.energyC_mul_logCutoff_le ψ.contDiff ψ.hasCompactSupport hB' 0 (hr0 n) (h2r n) hδ
      rwa [hlog n] at this
    have hP : Tendsto (fun n => ∫ z, dirTest ψ z * u n z) atTop (𝓝 (∫ z, dirTest ψ z * ψ z)) :=
      lim_of_dom hdom hlim ((dirTest ψ).continuous.integrable_of_hasCompactSupport (dirTest ψ).hasCompactSupport).integrableOn
    have hE0 : 0 ≤ energyC ψ := by unfold energyC; positivity
    have hq : ∀ n, ∫ z, (ψ - u n : DiskTest) z * dirTest (ψ - u n) z = energyC ψ - 2 * (∫ z, dirTest ψ z * u n z) + energyC (u n) := fun n => by
      have e1 : ∫ z, dirTest ψ z * u n z = ∫ z, u n z * dirTest ψ z := integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
      rw [e1, ← energy_norm, ← energy_norm, int_dir, int_dir, int_dir, int_dir]
      have e2 : gradFeat (dWin : Set ℂ) (ψ - u n : DiskTest) = gradFeat (dWin : Set ℂ) ψ - gradFeat (dWin : Set ℂ) (u n) := by
        rw [← aR_dir, ← aR_dir, ← aR_dir, ← N21_1Sealed.dirCLM_apply, map_sub, N21_1Sealed.dirCLM_apply, N21_1Sealed.dirCLM_apply]
        have h3 := N26_1Fin.ambientRiesz_add diskWin_admissible (le_refl dWin) (dirTest ψ - dirTest (u n)) (dirTest (u n))
        rw [sub_add_cancel] at h3
        rw [h3, add_sub_cancel_right]
      rw [e2, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (gradFeat (dWin : Set ℂ) (u n))]
      ring
    have hPe : ∫ z, dirTest ψ z * ψ z = energyC ψ := by
      rw [← energy_norm]; exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
    rw [hPe] at hP
    have hnn : ∀ n, 0 ≤ ∫ z, (ψ - u n : DiskTest) z * dirTest (ψ - u n) z := fun n => by rw [energy_norm]; unfold energyC; positivity
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδE⟩ : ∃ δ > 0, δ * energyC ψ < ε / 3 := by
      refine ⟨ε / 3 / (energyC ψ + 1), by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    have h1 : Tendsto (fun n : ℕ => (1 + δ⁻¹) * (B ^ 2 * logCutoffConst ^ 2 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := B ^ 2 * logCutoffConst ^ 2)).div_atTop (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using this.const_mul (1 + δ⁻¹)
    obtain ⟨N, hN⟩ := ((h1.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by linarith))).and
      (hP.eventually (lt_mem_nhds (show energyC ψ - ε / 6 < energyC ψ by linarith)))).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨a1, a2⟩ := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n), hq]
    have := hE n δ hδ
    nlinarith

end IGBlueprint.Lib.N79_1Fsd
