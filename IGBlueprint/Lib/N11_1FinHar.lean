import IGBlueprint.Lib.N11_1FinShell

/-! # Node 11.1: the shift by a small function on a gate -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set Function
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open InteractingSLE.LocalSets (energyC)
open scoped ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

variable {S V : Set ℂ} {F : ℂ → ℂ} {g : ℂ → ℝ}

open Classical in
/-- A function moved by a conformal map. -/
def push (S : Set ℂ) (F : ℂ → ℂ) (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  if w ∈ F '' S then g (invFunOn F S w) else 0

theorem push_apply (hF : InjOn F S) {z : ℂ} (hz : z ∈ S) : push S F g (F z) = g z := by
  rw [push, ite_eq_left (mem_image_of_mem F hz), hF.leftInvOn_invFunOn hz]

theorem push_mem (hS : IsOpen S) (hd : DifferentiableOn ℂ F S) (hF : InjOn F S)
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g S) {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S)
    (h0 : ∀ z ∈ S, z ∉ K → g z = 0) (hV : F '' K ⊆ V) : push S F g ∈ zeroSpace V := by
  have hconf : IsConformalOnto F S (F '' S) :=
    ⟨hS, hd, hF, rfl, fun _ hz => CA.deriv_ne_zero_of_injOn hS hd hF hz⟩
  have hKc : IsCompact (F '' K) := hK.image_of_continuousOn (hd.continuousOn.mono hKS)
  have hz : ∀ w ∉ F '' K, push S F g w = 0 := fun w hw => by
    unfold push
    split_ifs with hb
    · exact h0 _ (invFunOn_mem hb) fun hm => hw ⟨_, hm, invFunOn_eq hb⟩
    · rfl
  have hsupp : tsupport (push S F g) ⊆ F '' K :=
    closure_minimal (fun w hw => by_contra fun h => hw (hz w h)) hKc.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, hKc.of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans hV⟩
  by_cases hb : w ∈ F '' K
  · have hbS : w ∈ F '' S := image_mono hKS hb
    set G := (CA.univalentOPH hS hd hF).symm with hG
    have hGc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G w :=
      (isConformalOnto_symm hconf).contDiffOn.contDiffAt (hconf.isOpen_target.mem_nhds hbS)
    have hGw : G w ∈ S := by
      obtain ⟨z, hz, rfl⟩ := hbS
      rw [hG, CA.univalentOPH_symm_apply_apply hS hd hF hz]
      exact hz
    refine ((hg.contDiffAt (hS.mem_nhds hGw)).comp w hGc).congr_of_eventuallyEq ?_
    filter_upwards [hconf.isOpen_target.mem_nhds hbS] with v hv
    obtain ⟨z, hz, rfl⟩ := hv
    rw [push_apply hF hz]
    simp only [comp_apply]
    rw [hG, CA.univalentOPH_symm_apply_apply hS hd hF hz]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hb] with v hv
    exact hz v hv

theorem push_energy (hS : IsOpen S) (hd : DifferentiableOn ℂ F S) (hF : InjOn F S)
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g S) {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ S)
    (h0 : ∀ z ∈ S, z ∉ K → g z = 0) (hV : F '' K ⊆ V) :
    ENNReal.ofReal (2 * Real.pi * energyC (push S F g)) =
      ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ g z‖ ^ 2) := by
  have hconf : IsConformalOnto F S (F '' S) :=
    ⟨hS, hd, hF, rfl, fun _ hz => CA.deriv_ne_zero_of_injOn hS hd hF hz⟩
  have hm := push_mem hS hd hF hg hK hKS h0 hV
  have hKc : IsCompact (F '' K) := hK.image_of_continuousOn (hd.continuousOn.mono hKS)
  have hz : ∀ w ∉ F '' K, push S F g w = 0 := fun w hw => by
    unfold push
    split_ifs with hb
    · exact h0 _ (invFunOn_mem hb) fun hm => hw ⟨_, hm, invFunOn_eq hb⟩
    · rfl
  have h1 : ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ g z‖ ^ 2) =
      ∫⁻ w in F '' S, ENNReal.ofReal (‖fderiv ℝ (push S F g) w‖ ^ 2) := by
    rw [← lintegral_norm_fderiv_sq_comp hconf hm.1]
    refine setLIntegral_congr_fun hS.measurableSet fun z hz => ?_
    have : push S F g ∘ F =ᶠ[𝓝 z] g := by
      filter_upwards [hS.mem_nhds hz] with w hw
      exact push_apply hF hw
    rw [this.fderiv_eq]
  rw [h1, ← lintegral_energy hm, ← setLIntegral_univ,
    ← lintegral_inter_add_sdiff _ univ hconf.isOpen_target.measurableSet, univ_inter]
  rw [setLIntegral_congr_fun (g := fun _ => 0) (MeasurableSet.univ.diff
    hconf.isOpen_target.measurableSet) fun w hw => ?_, lintegral_zero, add_zero]
  have : push S F g =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => hw.2 (image_mono hKS h)] with v hv
    exact hz v hv
  simp only
  rw [this.fderiv_eq]
  simp

/-- The vertical cutoff. -/
def vcut (d y : ℝ) : ℝ := stepF (1 - y / d) * stepF (1 - (1 - y) / d)

theorem vcut_abs (d y : ℝ) : |vcut d y| ≤ 1 := by
  rw [vcut, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (stepF_abs _)).trans (stepF_abs _)

theorem vcut_one {d y : ℝ} (hd : 0 < d) (h1 : d ≤ y) (h2 : d ≤ 1 - y) : vcut d y = 1 := by
  have e1 : 1 ≤ y / d := (one_le_div hd).2 h1
  have e2 : 1 ≤ (1 - y) / d := (one_le_div hd).2 h2
  rw [vcut, stepF_one (by linarith), stepF_one (by linarith), one_mul]

theorem vcut_zero {d y : ℝ} (hd : 0 < d) (h : y ≤ d / 4 ∨ 1 - y ≤ d / 4) : vcut d y = 0 := by
  rcases h with h | h
  · have e1 : y / d ≤ 1 / 4 := by rw [div_le_iff₀ hd]; linarith
    rw [vcut, stepF_zero (by linarith), zero_mul]
  · have e1 : (1 - y) / d ≤ 1 / 4 := by rw [div_le_iff₀ hd]; linarith
    rw [vcut, stepF_zero (t := 1 - (1 - y) / d) (by linarith), mul_zero]

theorem vcut_smooth (d : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vcut d) := by
  unfold vcut
  exact (stepF_smooth.comp (contDiff_const.sub (contDiff_id.div_const d))).mul
    (stepF_smooth.comp (contDiff_const.sub ((contDiff_const.sub contDiff_id).div_const d)))

theorem vcut_slope {L d y : ℝ} (hd : 0 < d) (hL : ∀ t, |deriv stepF t| ≤ L) :
    |deriv (vcut d) y| ≤ 2 * L / d := by
  have hs : ∀ t, HasDerivAt stepF (deriv stepF t) t := fun t =>
    (stepF_smooth.differentiable (by simp) t).hasDerivAt
  have h1 : HasDerivAt (fun y : ℝ => 1 - y / d) (-(1 / d)) y :=
    ((hasDerivAt_id y).div_const d).const_sub 1
  have h2 : HasDerivAt (fun y : ℝ => 1 - (1 - y) / d) (1 / d) y := by
    have := (((hasDerivAt_id y).const_sub 1).div_const d).const_sub 1
    rwa [neg_div, neg_neg] at this
  have h3 := (HasDerivAt.comp y (hs _) h1).mul (HasDerivAt.comp y (hs _) h2)
  have h4 : deriv (vcut d) y = deriv stepF (1 - y / d) * -(1 / d) * stepF (1 - (1 - y) / d) +
      stepF (1 - y / d) * (deriv stepF (1 - (1 - y) / d) * (1 / d)) := h3.deriv
  rw [h4]
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have e1 : |deriv stepF (1 - y / d) * -(1 / d) * stepF (1 - (1 - y) / d)| ≤ L * (1 / d) * 1 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / d)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hL _) (by positivity)) (stepF_abs _) (abs_nonneg _)
      (by positivity)
  have e2 : |stepF (1 - y / d) * (deriv stepF (1 - (1 - y) / d) * (1 / d))| ≤ 1 * (L * (1 / d)) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / d)]
    exact mul_le_mul (stepF_abs _) (mul_le_mul_of_nonneg_right (hL _) (by positivity)) (by positivity)
      (by norm_num)
  refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans_eq ?_)
  ring

theorem vcut_flat {d y : ℝ} (hd : 0 < d) (h1 : d < y) (h2 : d < 1 - y) : deriv (vcut d) y = 0 := by
  have : vcut d =ᶠ[𝓝 y] fun _ => 1 := by
    filter_upwards [Ioo_mem_nhds h1 (show y < 1 - d by linarith)] with t ht
    exact vcut_one hd ht.1.le (by linarith [ht.2])
  rw [this.deriv_eq]
  simp

variable {A A₂ : Set ℝ} {θ : ℝ → ℝ} {L : ℝ}

/-- The truncated function. -/
def trun (θ : ℝ → ℝ) (d : ℝ) (u : ℂ → ℝ) (z : ℂ) : ℝ := θ z.re * (vcut d z.im * u z)

theorem trun_grad {L' C d : ℝ} (hL' : ∀ t, |deriv stepF t| ≤ L') (hc : HCut A A₂ θ L) (hC : 0 ≤ C)
    (hd : 0 < d) {u : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z) (hz : z.im ∈ Ioo 0 1)
    (h1 : |u z| ≤ C * min z.im (1 - z.im)) (h2 : ‖fderiv ℝ u z‖ ≤ C) :
    ‖fderiv ℝ (trun θ d u) z‖ ≤ (L + 2 * L' + 1) * C := by
  have hL'0 : 0 ≤ L' := (abs_nonneg _).trans (hL' 0)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hc.slope 0)
  have hθ : HasFDerivAt (fun z : ℂ => θ z.re) ((deriv θ z.re) • Complex.reCLM) z :=
    HasDerivAt.comp_hasFDerivAt z ((hc.smooth.differentiable (by simp) _).hasDerivAt)
      Complex.reCLM.hasFDerivAt
  have hv : HasFDerivAt (fun z : ℂ => vcut d z.im) ((deriv (vcut d) z.im) • Complex.imCLM) z :=
    HasDerivAt.comp_hasFDerivAt z (((vcut_smooth d).differentiable (by simp) _).hasDerivAt)
      Complex.imCLM.hasFDerivAt
  have h3 := hθ.mul (hv.mul hu.hasFDerivAt)
  have h4 : fderiv ℝ (trun θ d u) z = _ := h3.fderiv
  rw [h4]
  have hu1 : |u z| ≤ C := by
    refine h1.trans (mul_le_of_le_one_right hC ((min_le_left _ _).trans hz.2.le))
  have hvu : |vcut d z.im * u z| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (vcut_abs _ _)).trans hu1
  have e1 : ‖(vcut d z.im * u z) • (deriv θ z.re • Complex.reCLM)‖ ≤ C * L := by
    rw [norm_smul, norm_smul, Complex.reCLM_norm, mul_one]
    exact mul_le_mul hvu (hc.slope _) (norm_nonneg _) hC
  have e2 : ‖u z • (deriv (vcut d) z.im • Complex.imCLM)‖ ≤ 2 * L' * C := by
    rw [norm_smul, norm_smul, Complex.imCLM_norm, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_or_gt (min z.im (1 - z.im)) d with hm | hm
    · calc _ ≤ (C * d) * (2 * L' / d) := mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hm hC))
            (vcut_slope hd hL') (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    · rw [vcut_flat hd (lt_min_iff.1 hm).1 (lt_min_iff.1 hm).2, abs_zero, mul_zero]
      positivity
  have e3 : ‖vcut d z.im • fderiv ℝ u z‖ ≤ C := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (vcut_abs _ _)).trans h2
  have e4 : ‖θ z.re • (vcut d z.im • fderiv ℝ u z + u z • (deriv (vcut d) z.im • Complex.imCLM))‖ ≤
      C + 2 * L' * C := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc.le _)).trans
      ((norm_add_le _ _).trans (add_le_add e3 e2))
  refine (norm_add_le _ _).trans ((add_le_add e4 e1).trans_eq ?_)
  ring

/-- **A small function on a gate gives a small shift.** -/
theorem pair_small {L' C : ℝ} (hL' : ∀ t, |deriv stepF t| ≤ L') (hA : IsOpen A)
    (hc : HCut A A₂ θ L) (hd : DifferentiableOn ℂ F (box A 0 1)) (hF : InjOn F (box A 0 1))
    (hV : IsOpen V) (hVH : V ⊆ H) (hFV : F '' box A₂ 0 1 ⊆ V) (hC : 0 ≤ C) {u U : ℂ → ℝ}
    (hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (box A 0 1))
    (h1 : ∀ z ∈ box A₂ 0 1, |u z| ≤ C * min z.im (1 - z.im))
    (h2 : ∀ z ∈ box A₂ 0 1, ‖fderiv ℝ u z‖ ≤ C) (φ : TestOn upperHalfPlaneOpens)
    (hU : ∀ z ∈ box A 0 1, U (F z) = u z) (hUm : Measurable U)
    (hφ : ∀ w, φ w ≠ 0 → ∃ z ∈ box A 0 1, F z = w ∧ θ z.re = 1) :
    (∫ w, U w * φ w) ^ 2 ≤ (2 * Real.pi)⁻¹ * (((L + 2 * L' + 1) * C) ^ 2 *
      volume.real (box A₂ 0 1)) * zeroGFFTestCov V φ φ := by
  set S := box A 0 1 with hS
  have hSo : IsOpen S := isOpen_box hA 0 1
  have hL'0 : 0 ≤ L' := (abs_nonneg _).trans (hL' 0)
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hc.slope 0)
  set Q := (L + 2 * L' + 1) * C with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hAA := box_mono hc.sub 0 1
  have hsm : ∀ d : ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (trun θ d u) S := fun d =>
    ((hc.smooth.comp Complex.reCLM.contDiff).contDiffOn).mul
      ((((vcut_smooth d).comp Complex.imCLM.contDiff).contDiffOn).mul hu)
  set K : ℝ → Set ℂ := fun d => A₂ ×ℂ Icc (d / 4) (1 - d / 4) with hK
  have hKc : ∀ d, IsCompact (K d) := fun d => hc.compact.reProdIm isCompact_Icc
  have hKS : ∀ d > 0, K d ⊆ box A₂ 0 1 := fun d hd0 z hz => by
    rw [hK, Complex.mem_reProdIm] at hz
    exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have h0 : ∀ d > 0, ∀ z ∈ S, z ∉ K d → trun θ d u z = 0 := fun d hd0 z hz hzK => by
    rw [hK, Complex.mem_reProdIm, not_and_or] at hzK
    rcases hzK with h | h
    · rw [trun, hc.zero _ h, zero_mul]
    · rw [trun, vcut_zero hd0, zero_mul, mul_zero]
      by_contra hcon
      push Not at hcon
      exact h ⟨hcon.1.le, by linarith [hcon.2]⟩
  have hvol : volume (box A₂ 0 1) ≠ ⊤ := by
    refine ((measure_mono ?_).trans_lt ((hc.compact.reProdIm (isCompact_Icc (a := (0 : ℝ))
      (b := 1))).measure_lt_top)).ne
    intro z hz
    rw [Complex.mem_reProdIm]
    exact ⟨hz.1, hz.2.1.le, hz.2.2.le⟩
  have hbm : MeasurableSet (box A₂ 0 1) := measurableSet_box hc.compact.measurableSet 0 1
  have hen : ∀ d > 0, energyC (push S F (trun θ d u)) ≤ (2 * Real.pi)⁻¹ * (Q ^ 2 *
      volume.real (box A₂ 0 1)) := fun d hd0 => by
    have e1 := push_energy (V := V) hSo hd hF (hsm d) (hKc d) ((hKS d hd0).trans hAA) (h0 d hd0)
      ((image_mono (hKS d hd0)).trans hFV)
    have e2 : ∫⁻ z in S, ENNReal.ofReal (‖fderiv ℝ (trun θ d u) z‖ ^ 2) ≤
        ENNReal.ofReal (Q ^ 2) * volume (box A₂ 0 1) := by
      rw [← lintegral_indicator_const hbm, ← lintegral_indicator hSo.measurableSet]
      refine lintegral_mono fun z => ?_
      by_cases hzS : z ∈ S
      swap
      · rw [indicator_of_notMem hzS]
        exact zero_le
      rw [indicator_of_mem hzS]
      by_cases hz2 : z ∈ box A₂ 0 1
      · rw [indicator_of_mem hz2]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
        exact trun_grad hL' hc hC hd0 ((hu.contDiffAt (hSo.mem_nhds hzS)).differentiableAt (by simp))
          hzS.2 (h1 z hz2) (h2 z hz2)
      · have hre : z.re ∉ A₂ := fun h => hz2 ⟨h, hzS.2⟩
        have : trun θ d u =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(hc.compact.isClosed.isOpen_compl.preimage Complex.continuous_re).mem_nhds
            hre] with w hw
          rw [trun, hc.zero _ hw, zero_mul]
        rw [this.fderiv_eq]
        simp
    rw [← e1] at e2
    have e3 : ENNReal.ofReal (Q ^ 2) * volume (box A₂ 0 1) =
        ENNReal.ofReal (Q ^ 2 * volume.real (box A₂ 0 1)) := by
      rw [ENNReal.ofReal_mul (sq_nonneg _), Measure.real, ENNReal.ofReal_toReal hvol]
    rw [e3, ENNReal.ofReal_le_ofReal_iff (by positivity)] at e2
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hcov : 0 ≤ zeroGFFTestCov V φ φ := by
    rw [← inner_proj hV hVH hV subset_rfl]
    exact real_inner_self_nonneg
  have hpair : ∀ m : ℕ, (∫ w, push S F (trun θ ((m : ℝ) + 1)⁻¹ u) w * φ w) ^ 2 ≤
      (2 * Real.pi)⁻¹ * (Q ^ 2 * volume.real (box A₂ 0 1)) * zeroGFFTestCov V φ φ := fun m => by
    have hd0 : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
    have hm := push_mem (V := V) hSo hd hF (hsm _) (hKc _) ((hKS _ hd0).trans hAA) (h0 _ hd0)
      ((image_mono (hKS _ hd0)).trans hFV)
    exact (pair_sq_le hV hVH hm φ).trans (mul_le_mul_of_nonneg_right (hen _ hd0) hcov)
  have hbound : ∀ d > 0, ∀ w, |push S F (trun θ d u) w| ≤ C := fun d hd0 w => by
    unfold push
    split_ifs with hb
    · have hz := invFunOn_mem hb
      set z := invFunOn F S w
      by_cases hz2 : z.re ∈ A₂
      · rw [trun, abs_mul, abs_mul]
        have hu1 : |u z| ≤ C := (h1 z ⟨hz2, hz.2⟩).trans
          (mul_le_of_le_one_right hC ((min_le_left _ _).trans hz.2.2.le))
        exact (mul_le_of_le_one_left (by positivity) (hc.le _)).trans
          ((mul_le_of_le_one_left (abs_nonneg _) (vcut_abs _ _)).trans hu1)
      · rw [trun, hc.zero _ hz2, zero_mul, abs_zero]
        exact hC
    · simpa using hC
  have hlim : Tendsto (fun m : ℕ => ∫ w, push S F (trun θ ((m : ℝ) + 1)⁻¹ u) w * φ w) atTop
      (𝓝 (∫ w, U w * φ w)) := by
    refine tendsto_integral_of_dominated_convergence (fun w => C * ‖φ w‖) (fun m => ?_) ?_
      (fun m => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
    · have hd0 : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
      have hm := push_mem (V := V) hSo hd hF (hsm _) (hKc _) ((hKS _ hd0).trans hAA) (h0 _ hd0)
        ((image_mono (hKS _ hd0)).trans hFV)
      exact (hm.1.continuous.mul φ.contDiff.continuous).aestronglyMeasurable
    · exact ((φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm).const_mul C
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hbound _ (by positivity) w) (norm_nonneg _)
    · by_cases hw : φ w = 0
      · simp [hw]
      · obtain ⟨z, hz, rfl, hz1⟩ := hφ w hw
        refine Tendsto.mul_const _ (tendsto_const_nhds.congr' ?_)
        have h3 : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        filter_upwards [h3.eventually (gt_mem_nhds (lt_min hz.2.1 (sub_pos.2 hz.2.2)))] with m hm
        have hm' := lt_min_iff.1 hm
        rw [push_apply hF hz, trun, hz1, vcut_one (by positivity) hm'.1.le hm'.2.le, one_mul, one_mul,
          hU z hz]
  exact le_of_tendsto' (hlim.pow 2) hpair

end IGBlueprint.Lib.N11_1FinCov
