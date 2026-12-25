import MoT.S03F4K

/-!
# F4, part L: every `C¹` function of finite energy on `ℂ` or `ℍ` is a limit of Lipschitz functions
with compact support

Four steps: translate up (`ℍ`), make bounded with `M arctan (v / M)`, cut off at infinity with a
logarithmic cutoff, extend.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F4

open MoT.S03F1 MoT.S03F2

variable {U : Window}

/-! ## Dominated convergence -/

theorem lp_dom {μ : Measure ℂ} {D : ℕ → ℂ → ℂ} {F : ℂ → ℂ} (hF : MemLp F 2 μ)
    (hm : ∀ n, AEStronglyMeasurable (D n) μ) (hb : ∀ n, ∀ᵐ z ∂μ, ‖D n z‖ ≤ ‖F z‖)
    (hl : ∀ᵐ z ∂μ, Tendsto (fun n => D n z) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (D n) 2 μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫ z, ‖D n z‖ ^ 2 ∂μ) atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖ ^ 2)
      (fun n => (hm n).norm.pow 2) (hF.integrable_norm_pow two_ne_zero) (fun n => ?_) ?_
    · filter_upwards [hb n] with z hz
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hz 2
    · filter_upwards [hl] with z hz
      simpa using hz.norm.pow 2
  rw [integral_zero] at h1
  have h2 := ENNReal.tendsto_ofReal h1.sqrt
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h2
  refine h2.congr fun n => ?_
  have h3 : MemLp (D n) 2 μ := hF.mono (hm n) (hb n)
  rw [h3.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

theorem test_dom {v : ℕ → ℂ → ℝ} {v₀ B : ℂ → ℝ} (hv : ∀ n, ContinuousOn (v n) (points U))
    (φ : Test U) (hB : Integrable fun z => B z * φ z) (hb : ∀ n, ∀ z ∈ tsupport φ, |v n z| ≤ |B z|)
    (hl : ∀ z ∈ tsupport φ, Tendsto (fun n => v n z) atTop (𝓝 (v₀ z))) :
    Tendsto (fun n => ∫ z, v n z * φ z) atTop (𝓝 (∫ z, v₀ z * φ z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖B z * φ z‖)
    (fun n => (integrable_mul_test ((hv n).locallyIntegrableOn (measurableSet_points U))
      φ).aestronglyMeasurable) hB.norm (fun n => Eventually.of_forall fun z => ?_)
    (Eventually.of_forall fun z => ?_)
  · by_cases hz : z ∈ tsupport φ
    · rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (hb n z hz) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hz]; simp
  · by_cases hz : z ∈ tsupport φ
    · exact (hl z hz).mul_const _
    · simp only [image_eq_zero_of_notMem_tsupport hz, mul_zero]; exact tendsto_const_nhds

/-! ## The classes -/

/-- `C¹` in a neighbourhood of the closed domain, with finite energy. -/
def ClA (U : Window) : Set (ℂ → ℝ) :=
  {v | (∃ W, IsOpen W ∧ closure (points U) ⊆ W ∧ ContDiffOn ℝ 1 v W) ∧
    MemLp (gradient v) 2 (volume.restrict (points U))}

theorem free_diff {v : ℂ → ℝ} (hv : ContDiffOn ℝ 1 v (points U)) {z : ℂ} (hz : z ∈ points U) :
    DifferentiableAt ℝ v z :=
  (hv.differentiableOn one_ne_zero).differentiableAt (U.isOpen.mem_nhds hz)

theorem nice_free (U : Window) : Nice (freeDir U) U where
  sub := by
    rintro v ⟨h1, h2⟩ w ⟨h3, h4⟩
    refine ⟨h1.sub h3, (h2.sub h4).ae_eq ?_⟩
    filter_upwards [self_mem_ae_restrict (measurableSet_points U)] with z hz
    show gradient v z - gradient w z = _
    unfold gradient
    rw [fderiv_fun_sub (free_diff h1 hz) (free_diff h3 hz), map_sub]
  cont := fun v hv => hv.1.continuousOn
  grad := fun v hv => hv.2
  gsub := by
    rintro v ⟨h1, h2⟩ w ⟨h3, h4⟩
    filter_upwards [self_mem_ae_restrict (measurableSet_points U)] with z hz
    unfold gradient
    rw [fderiv_fun_sub (free_diff h1 hz) (free_diff h3 hz), map_sub]

theorem clA_free : ClA U ⊆ freeDir U := by
  rintro v ⟨⟨W, -, h2, h3⟩, h4⟩
  exact ⟨h3.mono (subset_closure.trans h2), h4⟩

theorem clA_sub {v w : ℂ → ℝ} (hv : v ∈ ClA U) (hw : w ∈ ClA U) : (fun z => v z - w z) ∈ ClA U := by
  refine ⟨?_, ((nice_free U).sub v (clA_free hv) w (clA_free hw)).2⟩
  obtain ⟨⟨W, a1, a2, a3⟩, -⟩ := hv
  obtain ⟨⟨W', b1, b2, b3⟩, -⟩ := hw
  exact ⟨W ∩ W', a1.inter b1, subset_inter a2 b2,
    (a3.mono inter_subset_left).sub (b3.mono inter_subset_right)⟩

theorem nice_A (U : Window) : Nice (ClA U) U :=
  nice_mono (nice_free U) clA_free fun _ hv _ hw => clA_sub hv hw

/-- Bounded functions of the class. -/
def ClB (U : Window) : Set (ℂ → ℝ) := {v | v ∈ ClA U ∧ ∃ M, ∀ z, |v z| ≤ M}

/-- Functions of the class which vanish off a ball. -/
def ClK (U : Window) : Set (ℂ → ℝ) := {v | v ∈ ClA U ∧ ∃ R, ∀ z, R < ‖z‖ → v z = 0}

theorem nice_B (U : Window) : Nice (ClB U) U :=
  nice_mono (nice_A U) (fun _ h => h.1) fun v hv w hw => by
    obtain ⟨M, hM⟩ := hv.2
    obtain ⟨N, hN⟩ := hw.2
    exact ⟨clA_sub hv.1 hw.1, M + N, fun z => (abs_sub _ _).trans (add_le_add (hM z) (hN z))⟩

theorem nice_K (U : Window) : Nice (ClK U) U :=
  nice_mono (nice_A U) (fun _ h => h.1) fun v hv w hw => by
    obtain ⟨M, hM⟩ := hv.2
    obtain ⟨N, hN⟩ := hw.2
    exact ⟨clA_sub hv.1 hw.1, max M N, fun z hz => by
      show v z - w z = 0
      rw [hM z ((le_max_left _ _).trans_lt hz), hN z ((le_max_right _ _).trans_lt hz), sub_zero]⟩

/-! ## Compact support -/

/-- A function of `ClK` agrees on `U` with a Lipschitz function of compact support. -/
theorem clK_lip {v : ℂ → ℝ} (hv : v ∈ ClK U) : ∃ u ∈ lipDir ⊤, ∀ z ∈ points U, u z = v z := by
  obtain ⟨⟨⟨W, hW, hUW, hc⟩, -⟩, R, hR⟩ := hv
  have hR1 : R < max R 0 + 1 := by linarith [le_max_left R 0]
  set T := max R 0 + 1
  have hK : IsCompact (closure (points U) ∩ Metric.closedBall 0 (T + 1)) :=
    (isCompact_closedBall _ _).inter_left isClosed_closure
  have hloc : LocallyLipschitzOn (closure (points U) ∩ Metric.closedBall 0 (T + 1)) v := by
    intro z hz
    have hzW : z ∈ W := hUW hz.1
    obtain ⟨L, t, ht, h⟩ := (hc.contDiffAt (hW.mem_nhds hzW)).exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  obtain ⟨f, hf, hfv⟩ := hL.extend_real
  obtain ⟨u, h1, h2, h3, h4⟩ := cut_lip hf 0 (show T < T + 1 by linarith)
  refine ⟨u, ⟨h1, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    ((subset_tsupport _).trans h2), fun _ _ => trivial⟩, fun z hz => ?_⟩
  by_cases hz1 : ‖z‖ < T
  · rw [h3 z (by rwa [dist_zero_right])]
    exact (hfv ⟨subset_closure hz, by rw [mem_closedBall_zero_iff]; linarith⟩).symm
  · have h0 : v z = 0 := hR z (hR1.trans_le (not_lt.1 hz1))
    rw [h0]
    by_cases hz2 : ‖z‖ ≤ T + 1
    · exact h4 z ((hfv ⟨subset_closure hz, mem_closedBall_zero_iff.2 hz2⟩).symm.trans h0)
    · by_contra h
      exact hz2 (mem_closedBall_zero_iff.1 (h2 (subset_tsupport _ h)))

/-! ## Cutoff at infinity -/

/-- `1` in a large ball, `0` far away. -/
def far (n : ℕ) (z : ℂ) : ℝ :=
  1 - QuantumZipper.K3.logCutoff 0 ((n : ℝ) + 1) (2 * ((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1)) z

theorem far_rad (n : ℕ) : 2 * ((n : ℝ) + 1) < 2 * ((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1) := by
  have h1 : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have h2 : 1 < Real.exp ((n : ℝ) + 1) := Real.one_lt_exp_iff.2 (by positivity)
  nlinarith

theorem contDiff_far (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (far n) :=
  contDiff_const.sub (Lib.N21_3.contDiff_logCutoff 0 (by positivity) (far_rad n))

theorem far_mem (n : ℕ) (z : ℂ) : 0 ≤ far n z ∧ far n z ≤ 1 := by
  have := QuantumZipper.K3.bubbleCutoff_logCutoff_mem_Icc 0 ((n : ℝ) + 1)
    (2 * ((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1)) z
  unfold far
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

theorem far_one {n : ℕ} {z : ℂ} (h : ‖z‖ ≤ n) : far n z = 1 := by
  unfold far
  rw [QuantumZipper.K3.bubbleCutoff_logCutoff_eq_zero 0 (by positivity) (far_rad n)
    (by rw [sub_zero]; linarith [norm_nonneg z]), sub_zero]

theorem far_zero {n : ℕ} {z : ℂ} (h : 2 * ((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1) < ‖z‖) :
    far n z = 0 := by
  unfold far
  rw [QuantumZipper.K3.bubbleCutoff_logCutoff_eq_one 0 (by positivity) (far_rad n)
    (by rw [sub_zero]; exact h.le), sub_self]

theorem far_lim (z : ℂ) : Tendsto (fun n => far n z) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (far_one (hN.trans (by exact_mod_cast hn))).symm

theorem grad_far_cpt (n : ℕ) : HasCompactSupport (gradient (far n)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) (2 * ((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1))) fun z hz => ?_
  have h1 : z ∈ tsupport (far n) := by
    by_contra h
    exact hz (gradient_zero_off h)
  refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall h1
  rw [mem_closedBall_zero_iff]
  by_contra h
  exact hw (far_zero (not_le.1 h))

theorem grad_far_cont (n : ℕ) : Continuous (gradient (far n)) :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp ((contDiff_far n).continuous_fderiv (by simp))

theorem far_energy : Tendsto (fun n => eLpNorm (gradient (far n)) 2 volume) atTop (𝓝 0) := by
  have h1 : ∀ n, ∫ z, ‖gradient (far n) z‖ ^ 2 ≤
      2 * π * QuantumZipper.K3.logCutoffConst ^ 2 * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    have h2 := Lib.N21_3.integral_norm_fderiv_logCutoff_sq_le 0 (by positivity) (far_rad n)
    rw [mul_div_cancel_left₀ _ hn.ne', Real.log_exp] at h2
    rw [mul_one_div]
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun z => ?_))) h2
    show ‖gradient (far n) z‖ ^ 2 = _
    rw [norm_gradient]
    unfold far
    rw [fderiv_const_sub, norm_neg]
  have h2 : Tendsto (fun n => ∫ z, ‖gradient (far n) z‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun _ => by positivity) h1 ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (2 * π * QuantumZipper.K3.logCutoffConst ^ 2)
  have h3 := ENNReal.tendsto_ofReal h2.sqrt
  rw [Real.sqrt_zero, ENNReal.ofReal_zero] at h3
  refine h3.congr fun n => ?_
  have h4 : MemLp (gradient (far n)) 2 volume :=
    (grad_far_cont n).memLp_of_hasCompactSupport (grad_far_cpt n)
  rw [h4.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [show ((2 : ℝ)⁻¹) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

theorem gradient_mul {v w : ℂ → ℝ} {z : ℂ} (hv : DifferentiableAt ℝ v z)
    (hw : DifferentiableAt ℝ w z) :
    gradient (fun z => v z * w z) z = v z • gradient w z + w z • gradient v z := by
  unfold gradient
  rw [fderiv_fun_mul hv hw, map_add]
  congr 1 <;> exact LinearIsometryEquiv.map_smul _ _

/-- Bounded functions are limits of functions which vanish off a ball. -/
theorem finE_B {v : ℂ → ℝ} (hv : v ∈ ClB U) : FinE (ClK U) U v (gradient v) := by
  obtain ⟨hA, M, hM⟩ := hv
  have hF := clA_free hA
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hg : ∀ n, ∀ z ∈ points U, gradient (fun z => v z * far n z) z - gradient v z =
      v z • gradient (far n) z + (far n z - 1) • gradient v z := by
    intro n z hz
    rw [gradient_mul (free_diff hF.1 hz) ((contDiff_far n).differentiable (by simp) z), sub_smul,
      one_smul]
    abel
  have m1 : ∀ n, MemLp (fun z => v z • gradient (far n) z) 2 (volume.restrict (points U)) := by
    intro n
    have h4 : MemLp (gradient (far n)) 2 (volume.restrict (points U)) :=
      ((grad_far_cont n).memLp_of_hasCompactSupport (grad_far_cpt n)).restrict _
    refine (h4.const_smul M).mono (((hF.1.continuousOn).aestronglyMeasurable
      (measurableSet_points U)).smul h4.1) (Eventually.of_forall fun z => ?_)
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
  have ms : ∀ n, AEStronglyMeasurable (fun z => (far n z - 1) • gradient v z)
      (volume.restrict (points U)) := fun n =>
    (((contDiff_far n).continuous.sub continuous_const).aestronglyMeasurable).smul hF.2.1
  have hb : ∀ n z, ‖(far n z - 1) • gradient v z‖ ≤ ‖gradient v z‖ := by
    intro n z
    rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(far_mem n z).1], by linarith [(far_mem n z).2]⟩
  have m2 : ∀ n, MemLp (fun z => (far n z - 1) • gradient v z) 2 (volume.restrict (points U)) :=
    fun n => hF.2.mono (ms n) (Eventually.of_forall (hb n))
  have hae : ∀ n, (fun z => gradient (fun z => v z * far n z) z - gradient v z) =ᵐ[volume.restrict
      (points U)] ((fun z => v z • gradient (far n) z) + fun z => (far n z - 1) • gradient v z) :=
    fun n => Filter.eventually_of_mem (self_mem_ae_restrict (measurableSet_points U)) (hg n)
  refine ⟨(nice_free U).loc hF, hF.2, fun n z => v z * far n z, fun n => ⟨⟨?_, ?_⟩, ?_⟩, ?_,
    fun φ => ?_⟩
  · obtain ⟨W, h1, h2, h3⟩ := hA.1
    exact ⟨W, h1, h2, h3.mul ((contDiff_far n).of_le (by simp)).contDiffOn⟩
  · refine (((m1 n).add (m2 n)).add hF.2).ae_eq ?_
    filter_upwards [hae n] with z hz
    show ((fun z => v z • gradient (far n) z) + fun z => (far n z - 1) • gradient v z) z +
      gradient v z = _
    rw [← hz, sub_add_cancel]
  · exact ⟨2 * ((n : ℝ) + 1) * Real.exp ((n : ℝ) + 1), fun z hz => by
      show v z * far n z = 0
      rw [far_zero hz, mul_zero]⟩
  · have h1 : Tendsto (fun n => eLpNorm (fun z => (far n z - 1) • gradient v z) 2
        (volume.restrict (points U))) atTop (𝓝 0) := by
      refine lp_dom hF.2 ms (fun n => Eventually.of_forall (hb n)) (Eventually.of_forall fun z => ?_)
      have := ((far_lim z).sub_const 1).smul_const (gradient v z)
      simpa using this
    have h2 : Tendsto (fun n => eLpNorm (fun z => v z • gradient (far n) z) 2
        (volume.restrict (points U))) atTop (𝓝 0) := by
      have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) far_energy
        (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at h3
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
        fun n => ?_
      refine le_trans ?_ (mul_le_mul_right (eLpNorm_mono_measure (gradient (far n))
        (Measure.restrict_le_self (s := points U))) _)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun z => ?_) 2
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)
    have h3 := h2.add h1
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
      fun n => ?_
    show eLpNorm (fun z => gradient (fun z => v z * far n z) z - gradient v z) 2 _ ≤ _
    rw [eLpNorm_congr_ae (hae n)]
    exact eLpNorm_add_le (m1 n).1 (m2 n).1 one_le_two
  · refine test_dom (B := v) (fun n => hF.1.continuousOn.mul (contDiff_far n).continuous.continuousOn)
      φ (integrable_mul_test ((nice_free U).loc hF) φ) (fun n z _ => ?_) fun z _ => ?_
    · show |v z * far n z| ≤ |v z|
      rw [abs_mul, abs_of_nonneg (far_mem n z).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (far_mem n z).2
    · simpa using (far_lim z).const_mul (v z)

end MoT.S03F4
