import IGBlueprint.Lib.N11_1FinCapEn

/-! # Node 11.1, `CapDensity`: a harmonic function which vanishes at the boundary

A bounded harmonic function on an open set `W`, small outside of compact sets on the support of a cut-off
`χ`, is controlled by the variance of the zero boundary field on tests where `χ = 1` (`func_bound`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Function InnerProductSpace
open LQGMetric QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open QuantumZipper.Thm11Asm (covVec)
open InteractingSLE.LocalSets
open IGBlueprint.Lib.N11_1FinCov
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N11_1FinCap

/-! ### Convex truncations -/

/-- A smooth convex function, zero below `1`. -/
def tau (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, Real.smoothTransition (t - 1)

theorem tau_cont : Continuous fun t : ℝ => Real.smoothTransition (t - 1) :=
  Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)

theorem tau_deriv (x : ℝ) : HasDerivAt tau (Real.smoothTransition (x - 1)) x :=
  intervalIntegral.integral_hasDerivAt_right (tau_cont.intervalIntegrable _ _)
    (tau_cont.stronglyMeasurableAtFilter _ _) tau_cont.continuousAt

theorem tau_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) tau := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (tau_deriv x).differentiableAt, ?_⟩
  rw [show deriv tau = fun x => Real.smoothTransition (x - 1) from funext fun x => (tau_deriv x).deriv]
  exact Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem tau_zero {x : ℝ} (hx : x ≤ 1) : tau x = 0 := by
  refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t ht => ?_)
  refine Real.smoothTransition.zero_of_nonpos ?_
  rcases le_total 0 x with h | h
  · rw [uIoc_of_le h] at ht; linarith [ht.2]
  · rw [uIoc_of_ge h] at ht; linarith [ht.2]

theorem tau_mono : Monotone tau :=
  monotone_of_deriv_nonneg (fun x => (tau_deriv x).differentiableAt) fun x => by
    rw [(tau_deriv x).deriv]; exact Real.smoothTransition.nonneg _

theorem tau_nonneg (x : ℝ) : 0 ≤ tau x := by
  rcases le_total x 1 with h | h
  · rw [tau_zero h]
  · rw [← tau_zero le_rfl]; exact tau_mono h

theorem tau_near (x : ℝ) : |tau x - max x 0| ≤ 2 := by
  rcases le_total x 1 with h | h
  · rw [tau_zero h, zero_sub, abs_neg, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) (by norm_num)
  · rw [max_eq_left (by linarith)]
    have h1 : tau x - x ≤ tau 1 - 1 := by
      have : Antitone fun x => tau x - x := antitone_of_deriv_nonpos
        (fun x => (tau_deriv x).differentiableAt.sub differentiableAt_id) fun x => by
          have e : deriv (fun x => tau x - x) x = _ := ((tau_deriv x).sub (hasDerivAt_id x)).deriv
          rw [e]
          linarith [Real.smoothTransition.le_one (x - 1)]
      exact this h
    rw [tau_zero le_rfl] at h1
    have h2 : x - 2 ≤ tau x := by
      rcases le_total x 2 with h3 | h3
      · linarith [tau_nonneg x]
      · have h4 : Convex ℝ (Ici (2 : ℝ)) := convex_Ici 2
        have h5 : MonotoneOn (fun x => tau x - x) (Ici 2) := by
          refine monotoneOn_of_deriv_nonneg h4 (fun y _ => ((tau_deriv y).sub
            (hasDerivAt_id y)).continuousAt.continuousWithinAt) (fun y _ => ((tau_deriv y).sub
            (hasDerivAt_id y)).differentiableAt.differentiableWithinAt) fun y hy => ?_
          rw [interior_Ici, mem_Ioi] at hy
          have e : deriv (fun x => tau x - x) y = _ := ((tau_deriv y).sub (hasDerivAt_id y)).deriv
          rw [e, Real.smoothTransition.one_of_one_le
            (by linarith)]
          simp
        have := h5 (mem_Ici.2 le_rfl) (mem_Ici.2 h3) h3
        simp only at this
        linarith [tau_nonneg 2]
    rw [abs_le]
    constructor <;> linarith

/-- The truncation at `ε`. -/
def tr (ε x : ℝ) : ℝ := ε * tau (x / ε)

variable {ε : ℝ}

theorem tr_deriv (hε : 0 < ε) (x : ℝ) : HasDerivAt (tr ε) (Real.smoothTransition (x / ε - 1)) x := by
  have := ((tau_deriv (x / ε)).comp x ((hasDerivAt_id x).div_const ε)).const_mul ε
  refine this.congr_deriv ?_
  field_simp

theorem tr_smooth (ε : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (tr ε) :=
  contDiff_const.mul (tau_smooth.comp (contDiff_id.div_const ε))

theorem tr_zero (hε : 0 < ε) {x : ℝ} (hx : x ≤ ε) : tr ε x = 0 := by
  rw [tr, tau_zero ((div_le_one hε).2 hx), mul_zero]

theorem tr_nonneg (hε : 0 < ε) (x : ℝ) : 0 ≤ tr ε x := mul_nonneg hε.le (tau_nonneg _)

theorem tr_near (hε : 0 < ε) (x : ℝ) : |tr ε x - max x 0| ≤ 2 * ε := by
  have h1 : max x 0 = ε * max (x / ε) 0 := by
    rw [mul_max_of_nonneg _ _ hε.le, mul_zero, mul_div_cancel₀ _ hε.ne']
  rw [tr, h1, ← mul_sub, abs_mul, abs_of_pos hε, mul_comm 2]
  exact mul_le_mul_of_nonneg_left (tau_near _) hε.le

theorem tr_le (hε : 0 < ε) (x : ℝ) : tr ε x ≤ |x| := by
  rcases le_total x ε with h | h
  · rw [tr_zero hε h]; exact abs_nonneg _
  · have : Antitone fun x => tr ε x - x := antitone_of_deriv_nonpos
        (fun x => (tr_deriv hε x).differentiableAt.sub differentiableAt_id) fun x => by
          have e : deriv (fun x => tr ε x - x) x = _ := ((tr_deriv hε x).sub (hasDerivAt_id x)).deriv
          rw [e]
          linarith [Real.smoothTransition.le_one (x / ε - 1)]
    have h1 := this h
    simp only [tr_zero hε le_rfl] at h1
    linarith [le_abs_self x]

theorem tr_convex (hε : 0 < ε) (x : ℝ) : 0 ≤ deriv (deriv (tr ε)) x := by
  rw [show deriv (tr ε) = fun x => Real.smoothTransition (x / ε - 1) from
    funext fun x => (tr_deriv hε x).deriv]
  refine Monotone.deriv_nonneg fun a b hab => Real.smoothTransition.monotone ?_
  have := div_le_div_of_nonneg_right hab hε.le
  linarith

/-! ### The truncated function -/

/-- A smooth function on an open set, zero off a compact part, is a function of the energy space. -/
theorem ext_mem {W K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ W) {g : ℂ → ℝ}
    (hg : ∀ z ∈ W, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g z) (h0 : ∀ z, z ∉ K → g z = 0) :
    g ∈ zeroSpace W ∧ tsupport g ⊆ K := by
  have hs : tsupport g ⊆ K := closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) hK.isClosed
  refine ⟨⟨contDiff_iff_contDiffAt.2 fun z => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hKW⟩, hs⟩
  by_cases hz : z ∈ W
  · exact hg z hz
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKW h)] with v hv
    exact h0 v hv

variable {W : Set ℂ} {χ d : ℂ → ℝ}

open Classical in
/-- The truncated function, zero off `W`. -/
def cutT (W : Set ℂ) (χ : ℂ → ℝ) (T : ℝ → ℝ) (d : ℂ → ℝ) (z : ℂ) : ℝ := if z ∈ W then χ z * T (d z) else 0

theorem cutT_eq {T : ℝ → ℝ} {z : ℂ} (hz : z ∈ W) : cutT W χ T d z = χ z * T (d z) := ite_eq_left hz

theorem cutT_near (hW : IsOpen W) {T : ℝ → ℝ} {z : ℂ} (hz : z ∈ W) :
    cutT W χ T d =ᶠ[𝓝 z] fun z => χ z * T (d z) := by
  filter_upwards [hW.mem_nhds hz] with v hv
  exact cutT_eq hv

/-- **The energy of the truncated function.** -/
theorem cutT_energy (hW : IsOpen W) (hχ : ∀ z ∈ W, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ z)
    (hd : HarmonicOnNhd d W) (hi : IntegrableOn (fun z => ‖fderiv ℝ χ z‖ ^ 2) W) {M : ℝ}
    (hM : ∀ z ∈ W, fderiv ℝ χ z ≠ 0 → |d z| ≤ M) (hε : 0 < ε) {K : Set ℂ} (hK : IsCompact K) (hKW : K ⊆ W)
    (h0 : ∀ z ∈ W, z ∉ K → χ z = 0 ∨ d z ≤ ε) :
    cutT W χ (tr ε) d ∈ zeroSpace W ∧
      energyC (cutT W χ (tr ε) d) ≤ (2 * Real.pi)⁻¹ * (M ^ 2 * ∫ z in W, ‖fderiv ℝ χ z‖ ^ 2) := by
  have hdc : ∀ z ∈ W, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d z := fun z hz =>
    (HarmonicAt.analyticAt (hd z hz)).contDiffAt
  set G := cutT W χ (tr ε) d with hG
  set T' := deriv (tr ε) with hT'
  have hT's : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) T' := (contDiff_infty_iff_deriv.1 (tr_smooth ε)).2
  set P := cutT W (fun z => χ z ^ 2) (fun x => T' x * tr ε x) d with hP
  have hG0 : ∀ z, z ∉ K → G z = 0 := fun z hz => by
    by_cases hzW : z ∈ W
    · rw [hG, cutT_eq hzW]
      rcases h0 z hzW hz with h | h
      · rw [h, zero_mul]
      · rw [tr_zero hε h, mul_zero]
    · exact ite_eq_right hzW
  have hP0 : ∀ z, z ∉ K → P z = 0 := fun z hz => by
    by_cases hzW : z ∈ W
    · rw [hP, cutT_eq hzW]
      rcases h0 z hzW hz with h | h
      · rw [h]; ring
      · rw [tr_zero hε h]; ring
    · exact ite_eq_right hzW
  obtain ⟨hGm, hGs⟩ := ext_mem hK hKW (g := G) (fun z hz =>
    ((hχ z hz).mul ((tr_smooth ε).contDiffAt.comp z (hdc z hz))).congr_of_eventuallyEq
      (cutT_near hW hz)) hG0
  obtain ⟨hPm, hPs⟩ := ext_mem hK hKW (g := P) (fun z hz =>
    (((hχ z hz).pow 2).mul ((hT's.mul (tr_smooth ε)).contDiffAt.comp z (hdc z hz))).congr_of_eventuallyEq
      (cutT_near hW hz)) hP0
  refine ⟨hGm, ?_⟩
  -- the harmonic function, cut far away
  obtain ⟨χ₀, hχd, -, hχc, hχU, hχ1⟩ := FrozenMart.exists_cutoff_of_isCompact hK hW hKW
  set u : ℂ → ℝ := fun x => χ₀ x * d x with hu_def
  have hu : ContDiff ℝ 2 u := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ W
    · exact (hχd.contDiffAt.of_le (by norm_num)).mul (hd x hx).1
    · have hx' : x ∉ tsupport χ₀ := fun h' => hx (hχU h')
      have h0 : u =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
        simp [hu_def, hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have huk : ∀ x ∈ K, u =ᶠ[𝓝 x] d := fun x hx => by
    filter_upwards [hχ1 x hx] with y hy
    simp [hu_def, hy]
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hP2 : ContDiff ℝ 2 P := hPm.1.of_le (by simp)
  have z1 : ∫ z, gradInner u P z = 0 := by
    rw [integral_gradInner_eq_neg_integral_mul_laplacian hu1 hP2 hPm.2.1, neg_eq_zero]
    refine Eq.trans ?_ (LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic hW hd hP2 hPm.2.1 hPm.2.2)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    by_cases hz : z ∈ tsupport P
    · rw [(huk z (hPs hz)).eq_of_nhds]
    · rw [laplacian_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  have i1 : Integrable (gradInner u P) := integrable_gradInner_K3 hu1 (hP2.of_le (by norm_num)) hPm.2.1
  have i2 : Integrable fun z => ‖fderiv ℝ G z‖ ^ 2 := by
    have := integrable_gradInner_K3 (hGm.1.of_le (by simp)) (hGm.1.of_le (by simp)) hGm.2.1
    exact this.congr (Eventually.of_forall fun z => (norm_fderiv_sq_eq_gradInner _ z).symm)
  have key : ∀ z, ‖fderiv ℝ G z‖ ^ 2 - gradInner u P z ≤
      W.indicator (fun z => M ^ 2 * ‖fderiv ℝ χ z‖ ^ 2) z := by
    intro z
    by_cases hz : z ∈ K
    · have hzW := hKW hz
      rw [indicator_of_mem hzW]
      have dχ := (hχ z hzW).differentiableAt (by simp)
      have dd := (hdc z hzW).differentiableAt (by simp)
      have hT1 : HasDerivAt (tr ε) (T' (d z)) (d z) :=
        ((tr_smooth ε).differentiable (by simp) _).hasDerivAt
      have hT2 : HasDerivAt T' (deriv T' (d z)) (d z) := (hT's.differentiable (by simp) _).hasDerivAt
      have f1 : fderiv ℝ G z = χ z • (T' (d z) • fderiv ℝ d z) + tr ε (d z) • fderiv ℝ χ z := by
        rw [(cutT_near hW hzW).fderiv_eq]
        exact (dχ.hasFDerivAt.mul (hT1.comp_hasFDerivAt z dd.hasFDerivAt)).fderiv
      have f2 : fderiv ℝ P z = χ z ^ 2 • ((deriv T' (d z) * tr ε (d z) + T' (d z) * T' (d z)) •
          fderiv ℝ d z) + (T' (d z) * tr ε (d z)) • ((2 * χ z) • fderiv ℝ χ z) := by
        rw [(cutT_near hW hzW).fderiv_eq]
        have a1 : HasFDerivAt (fun z => χ z ^ 2) ((2 * χ z) • fderiv ℝ χ z) z := by
          have := dχ.hasFDerivAt.pow 2
          refine this.congr_fderiv ?_
          simp
        exact (a1.mul ((hT2.mul hT1).comp_hasFDerivAt z dd.hasFDerivAt)).fderiv
      have h3 : 0 ≤ χ z ^ 2 * (deriv T' (d z) * tr ε (d z)) *
          (fderiv ℝ d z 1 ^ 2 + fderiv ℝ d z Complex.I ^ 2) := by
        have := tr_convex hε (d z)
        have := tr_nonneg hε (d z)
        positivity
      have h4 : tr ε (d z) ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 ≤ M ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 := by
        by_cases h5 : fderiv ℝ χ z = 0
        · simp [h5]
        · refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tr_nonneg hε _) ?_ 2) (sq_nonneg _)
          exact (tr_le hε _).trans (hM z hzW h5)
      refine le_trans ?_ h4
      rw [norm_sq_clm_complex, norm_sq_clm_complex, gradInner, (huk z hz).fderiv_eq, f1, f2]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      linarith [h3]
    · have g1 : fderiv ℝ G z = 0 := by
        have : G =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with v hv
          exact hG0 v hv
        rw [this.fderiv_eq]; simp
      have g2 : fderiv ℝ P z = 0 := by
        have : P =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with v hv
          exact hP0 v hv
        rw [this.fderiv_eq]; simp
      rw [gradInner, g1, g2]
      simp only [norm_zero, _root_.zero_apply, mul_zero, add_zero, sub_zero]
      rw [zero_pow two_ne_zero]
      exact indicator_nonneg (fun _ _ => by positivity) z
  rw [energyC]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h6 := integral_mono (i2.sub i1) ((integrable_indicator_iff hW.measurableSet).2 (hi.const_mul (M ^ 2)))
    key
  simp only [Pi.sub_apply] at h6
  rw [integral_sub i2 i1, z1, sub_zero, integral_indicator hW.measurableSet, integral_const_mul] at h6
  exact h6

variable {D : Set ℂ}

theorem half_bound (hD : IsOpen D) (hDH : D ⊆ H) (hWD : W ⊆ D) (hW : IsOpen W)
    (hχ : ∀ z ∈ W, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ z) (hd : HarmonicOnNhd d W)
    (hi : IntegrableOn (fun z => ‖fderiv ℝ χ z‖ ^ 2) W) {M : ℝ}
    (hM : ∀ z ∈ W, fderiv ℝ χ z ≠ 0 → |d z| ≤ M)
    (hK : ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ z ∈ W, z ∉ K → χ z = 0 ∨ |d z| ≤ ε)
    (ρ : TestOn upperHalfPlaneOpens) (hρ : tsupport ρ ⊆ W) (h1 : ∀ z, ρ z ≠ 0 → χ z = 1) :
    (∫ z, max (d z) 0 * ρ z) ^ 2 ≤
      (2 * Real.pi)⁻¹ * (M ^ 2 * ∫ z in W, ‖fderiv ℝ χ z‖ ^ 2) * ‖covVec D ρ‖ ^ 2 := by
  have hdc : ContinuousOn d W := fun z hz =>
    (HarmonicAt.analyticAt (hd z hz)).continuousAt.continuousWithinAt
  have hρi : Integrable fun z => ‖ρ z‖ :=
    (ρ.contDiff.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport).norm
  have hii : ∀ {T : ℝ → ℝ}, Continuous T → Integrable fun z => T (d z) * ρ z := fun {T} hT => by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_)
      ρ.hasCompactSupport.mul_left
    by_cases hz : z ∈ tsupport ρ
    · exact ((hT.continuousAt).comp (hdc.continuousAt (hW.mem_nhds (hρ hz)))).mul
        ρ.contDiff.continuous.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
      rw [hw, Pi.zero_apply, mul_zero]
  have hm : ∀ ε > 0, |∫ z, max (d z) 0 * ρ z| ≤ √((2 * Real.pi)⁻¹ * (M ^ 2 * ∫ z in W, ‖fderiv ℝ χ z‖ ^ 2) *
      ‖covVec D ρ‖ ^ 2) + 2 * ε * ∫ z, ‖ρ z‖ := fun ε hε => by
    obtain ⟨K, hKc, hKW, hK0⟩ := hK ε hε
    obtain ⟨g1, g2⟩ := cutT_energy hW hχ hd hi hM hε hKc hKW fun z hz hzK =>
      (hK0 z hz hzK).imp_right fun h => (le_abs_self _).trans h
    have g3 := pair_sq_le hD hDH (zeroSpace_mono hWD g1) ρ
    rw [zeroGFFTestCov_eq_inner_covVec hD hDH, real_inner_self_eq_norm_sq] at g3
    have g4 := Real.abs_le_sqrt (g3.trans (mul_le_mul_of_nonneg_right g2 (sq_nonneg _)))
    have e1 : ∫ z, cutT W χ (tr ε) d z * ρ z = ∫ z, tr ε (d z) * ρ z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      beta_reduce
      by_cases h0 : ρ z = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [cutT_eq (hρ (subset_tsupport _ h0)), h1 z h0, one_mul]
    rw [e1] at g4
    have i1 := hii (T := tr ε) (tr_smooth ε).continuous
    have i2 := hii (T := fun x => max x 0) (continuous_id.max continuous_const)
    have g5 : |(∫ z, max (d z) 0 * ρ z) - ∫ z, tr ε (d z) * ρ z| ≤ 2 * ε * ∫ z, ‖ρ z‖ := by
      rw [← integral_sub i2 i1, ← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono (i2.sub i1).abs (hρi.const_mul _)
        fun z => ?_)
      rw [← sub_mul, abs_mul, abs_sub_comm, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (tr_near hε _) (abs_nonneg _)
    have g6 := abs_add_le ((∫ z, max (d z) 0 * ρ z) - ∫ z, tr ε (d z) * ρ z) (∫ z, tr ε (d z) * ρ z)
    rw [sub_add_cancel] at g6
    linarith
  have h2 : |∫ z, max (d z) 0 * ρ z| ≤ √((2 * Real.pi)⁻¹ * (M ^ 2 * ∫ z in W, ‖fderiv ℝ χ z‖ ^ 2) *
      ‖covVec D ρ‖ ^ 2) := by
    have h3 : Tendsto (fun ε : ℝ => √((2 * Real.pi)⁻¹ * (M ^ 2 * ∫ z in W, ‖fderiv ℝ χ z‖ ^ 2) *
      ‖covVec D ρ‖ ^ 2) + 2 * ε * ∫ z, ‖ρ z‖) (𝓝[>] 0) (𝓝 (√((2 * Real.pi)⁻¹ *
        (M ^ 2 * ∫ z in W, ‖fderiv ℝ χ z‖ ^ 2) * ‖covVec D ρ‖ ^ 2) + 2 * 0 * ∫ z, ‖ρ z‖)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (Continuous.tendsto (by fun_prop) 0)
    rw [mul_zero, zero_mul, add_zero] at h3
    exact ge_of_tendsto h3 (eventually_mem_nhdsWithin.mono hm)
  have h4 : 0 ≤ (2 * Real.pi)⁻¹ * (M ^ 2 * ∫ z in W, ‖fderiv ℝ χ z‖ ^ 2) * ‖covVec D ρ‖ ^ 2 := by
    have : 0 ≤ ∫ z in W, ‖fderiv ℝ χ z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    positivity
  rw [← sq_abs, ← Real.sq_sqrt h4]
  exact pow_le_pow_left₀ (abs_nonneg _) h2 2

/-- **The functional of a harmonic function which vanishes at the boundary.** -/
theorem func_bound (hD : IsOpen D) (hDH : D ⊆ H) (hWD : W ⊆ D) (hW : IsOpen W)
    (hχ : ∀ z ∈ W, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ z) (hd : HarmonicOnNhd d W)
    (hi : IntegrableOn (fun z => ‖fderiv ℝ χ z‖ ^ 2) W) {M : ℝ}
    (hM : ∀ z ∈ W, fderiv ℝ χ z ≠ 0 → |d z| ≤ M)
    (hK : ∀ ε > 0, ∃ K, IsCompact K ∧ K ⊆ W ∧ ∀ z ∈ W, z ∉ K → χ z = 0 ∨ |d z| ≤ ε)
    (ρ : TestOn upperHalfPlaneOpens) (hρ : tsupport ρ ⊆ W) (h1 : ∀ z, ρ z ≠ 0 → χ z = 1) :
    (∫ z, d z * ρ z) ^ 2 ≤
      4 * ((2 * Real.pi)⁻¹ * (M ^ 2 * ∫ z in W, ‖fderiv ℝ χ z‖ ^ 2)) * ‖covVec D ρ‖ ^ 2 := by
  have a1 := half_bound hD hDH hWD hW hχ hd hi hM hK ρ hρ h1
  have a2 := half_bound (d := fun z => -d z) hD hDH hWD hW hχ (fun z hz => (hd z hz).neg) hi
    (fun z hz h => by rw [abs_neg]; exact hM z hz h)
    (fun ε hε => by simpa only [abs_neg] using hK ε hε) ρ hρ h1
  have hdc : ContinuousOn d W := fun z hz =>
    (HarmonicAt.analyticAt (hd z hz)).continuousAt.continuousWithinAt
  have hii : ∀ {T : ℝ → ℝ}, Continuous T → Integrable fun z => T (d z) * ρ z := fun {T} hT => by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_)
      ρ.hasCompactSupport.mul_left
    by_cases hz : z ∈ tsupport ρ
    · exact ((hT.continuousAt).comp (hdc.continuousAt (hW.mem_nhds (hρ hz)))).mul
        ρ.contDiff.continuous.continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
      rw [hw, Pi.zero_apply, mul_zero]
  have e1 : ∫ z, d z * ρ z = (∫ z, max (d z) 0 * ρ z) - ∫ z, max (-d z) 0 * ρ z := by
    rw [← integral_sub (hii (T := fun x => max x 0) (continuous_id.max continuous_const))
      (hii (T := fun x => max (-x) 0) (continuous_neg.max continuous_const))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    beta_reduce
    rcases le_total 0 (d z) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  rw [e1]
  nlinarith [sq_nonneg ((∫ z, max (d z) 0 * ρ z) + ∫ z, max (-d z) 0 * ρ z)]

end IGBlueprint.Lib.N11_1FinCap
