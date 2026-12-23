import IGBlueprint.Fields
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Node 79.1, `RingZero`: the modes of a harmonic function in a ring

The mode `n ≥ 1` on the circle of radius `ρ` is `α ρ^n + β ρ^{-n}`, the mode 0 is `a + b log ρ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex IGBlueprint Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Cmn

/-- the open ring -/
def Rg (r : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < 1}

/-- the mode `n` of `w` on the circle of radius `ρ` -/
def mode (w : ℂ → ℝ) (n : ℕ) (ρ : ℝ) : ℂ := ∫ θ in (0 : ℝ)..2 * π, (w (circleMap 0 ρ θ) : ℂ) * cexp (n * θ * I)

/-- `z ∂w`: its real part is the radial derivative, its imaginary part minus the angular derivative -/
def rad (w : ℂ → ℝ) (z : ℂ) : ℂ := z * (fderiv ℝ w z 1 - I * fderiv ℝ w z I)

theorem isOpen_Rg (r : ℝ) : IsOpen (Rg r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem circle_mem {r ρ : ℝ} (hr : 0 < r) (h : r < ρ) (h1 : ρ < 1) (θ : ℝ) : circleMap 0 ρ θ ∈ Rg r := by
  simp only [Rg, mem_ofPred_eq, norm_circleMap_zero, abs_of_pos (hr.trans h)]
  exact ⟨h, h1⟩

section

variable {r : ℝ} {w : ℂ → ℝ}

theorem rad_diff (hw : Harmonic (Rg r) w) : DifferentiableOn ℂ (rad w) (Rg r) := fun z hz =>
  (differentiableAt_id.mul (HarmonicAt.differentiableAt_complex_partial (hw z hz))).differentiableWithinAt

theorem w_diff (hw : Harmonic (Rg r) w) {z : ℂ} (hz : z ∈ Rg r) : DifferentiableAt ℝ w z :=
  (HarmonicAt.analyticAt (hw z hz)).differentiableAt

theorem w_cont (hw : Harmonic (Rg r) w) : ContinuousOn w (Rg r) := fun _ hz =>
  (w_diff hw hz).continuousAt.continuousWithinAt

theorem fd_eq (w : ℂ → ℝ) (z v : ℂ) : fderiv ℝ w z v = v.re * fderiv ℝ w z 1 + v.im * fderiv ℝ w z I := by
  conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • I by simp [Complex.re_add_im]]
  rw [map_add, map_smul, map_smul]
  simp

theorem turn_deriv (hw : Harmonic (Rg r) w) {ρ θ : ℝ} (hz : circleMap 0 ρ θ ∈ Rg r) :
    HasDerivAt (fun t : ℝ => w (circleMap 0 ρ t)) (-(rad w (circleMap 0 ρ θ)).im) θ := by
  have h := (w_diff hw hz).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap 0 ρ θ)
  refine h.congr_deriv ?_
  rw [fd_eq]
  simp [rad]

theorem radial_deriv (hw : Harmonic (Rg r) w) {ρ θ : ℝ} (h0 : 0 < ρ) (hz : circleMap 0 ρ θ ∈ Rg r) :
    HasDerivAt (fun s : ℝ => w (circleMap 0 s θ)) (ρ⁻¹ * (rad w (circleMap 0 ρ θ)).re) ρ := by
  have h1 : HasDerivAt (fun s : ℝ => circleMap 0 s θ) (cexp (θ * I)) ρ := by
    have := (Complex.ofRealCLM.hasDerivAt (x := ρ)).mul_const (cexp (θ * I))
    simpa [circleMap_zero] using this
  have h := (w_diff hw hz).hasFDerivAt.comp_hasDerivAt ρ h1
  refine h.congr_deriv ?_
  rw [fd_eq]
  have h2 : cexp (θ * I) = (ρ : ℂ)⁻¹ * circleMap 0 ρ θ := by
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    rw [circleMap_zero]; field_simp
  rw [h2, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  simp only [rad, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

theorem mem_ne {z : ℂ} (hr : 0 < r) (hz : z ∈ Rg r) : z ≠ 0 := norm_pos_iff.1 (hr.trans hz.1)

/-- Cauchy's theorem in the ring. -/
theorem cauchy_ring (hr : 0 < r) (hw : Harmonic (Rg r) w) (m : ℤ) :
    ∃ P : ℂ, ∀ ρ : ℝ, r < ρ → ρ < 1 →
      ∫ θ in (0 : ℝ)..2 * π, rad w (circleMap 0 ρ θ) * circleMap 0 ρ θ ^ m = P := by
  have key : ∀ a b : ℝ, r < a → a ≤ b → b < 1 →
      ∫ θ in (0 : ℝ)..2 * π, rad w (circleMap 0 b θ) * circleMap 0 b θ ^ m =
        ∫ θ in (0 : ℝ)..2 * π, rad w (circleMap 0 a θ) * circleMap 0 a θ ^ m := by
    intro a b ha hab hb
    have ha0 := hr.trans ha
    have hd : DifferentiableOn ℂ (fun z => rad w z * z ^ m) (Rg r) :=
      (rad_diff hw).mul fun z hz => (differentiableAt_zpow.2 (Or.inl (mem_ne hr hz))).differentiableWithinAt
    have hsub : closedBall (0 : ℂ) b \ ball 0 a ⊆ Rg r := by
      intro z hz
      simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt] at hz
      exact ⟨ha.trans_le hz.2, hz.1.trans_lt hb⟩
    have h := Complex.circleIntegral_sub_center_inv_smul_eq_of_differentiable_on_annulus_off_countable
      (c := 0) ha0 hab countable_empty (hd.continuousOn.mono hsub) (fun z hz => (hd.differentiableAt
        ((isOpen_Rg r).mem_nhds (hsub ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩))))
    have hI : ∀ s : ℝ, 0 < s → (∮ z in C(0, s), (z - 0)⁻¹ • (rad w z * z ^ m)) =
        I * ∫ θ in (0 : ℝ)..2 * π, rad w (circleMap 0 s θ) * circleMap 0 s θ ^ m := by
      intro s hs
      rw [circleIntegral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have : circleMap 0 s θ ≠ 0 := circleMap_ne_center hs.ne'
      simp only [deriv_circleMap, sub_zero, smul_eq_mul]
      field_simp
    rw [hI b (ha0.trans_le hab), hI a ha0] at h
    exact mul_left_cancel₀ I_ne_zero h
  refine ⟨∫ θ in (0 : ℝ)..2 * π, rad w (circleMap 0 ((r + 1) / 2) θ) * circleMap 0 ((r + 1) / 2) θ ^ m, ?_⟩
  intro ρ h1 h2
  rcases le_total ρ ((r + 1) / 2) with h | h
  · exact (key _ _ h1 h (by linarith)).symm
  · exact key _ _ (by linarith) h h2

theorem circle_pow (ρ θ : ℝ) (n : ℕ) : circleMap 0 ρ θ ^ n = (ρ : ℂ) ^ n * cexp (n * θ * I) := by
  rw [circleMap_zero, mul_pow, ← Complex.exp_nat_mul]
  ring_nf

theorem circ_cont {E : Type*} [TopologicalSpace E] (hr : 0 < r) {g : ℂ → E} (hg : ContinuousOn g (Rg r)) {ρ : ℝ} (h1 : r < ρ)
    (h2 : ρ < 1) : Continuous fun θ : ℝ => g (circleMap 0 ρ θ) :=
  hg.comp_continuous (continuous_circleMap 0 ρ) fun θ => circle_mem hr h1 h2 θ

theorem conj_exp (n : ℕ) (θ : ℝ) : (starRingEnd ℂ) (cexp (n * θ * I)) = (cexp (n * θ * I))⁻¹ := by
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  simp

/-- The mode `n ≥ 1`. -/
theorem mode_pos (hr : 0 < r) (hw : Harmonic (Rg r) w) {n : ℕ} (hn : n ≠ 0) :
    ∃ α β : ℂ, ∀ ρ : ℝ, r < ρ → ρ < 1 → mode w n ρ = α * (ρ : ℂ) ^ n + β * ((ρ : ℂ) ^ n)⁻¹ := by
  obtain ⟨P, hP⟩ := cauchy_ring hr hw n
  obtain ⟨Q, hQ⟩ := cauchy_ring hr hw (-n)
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨(starRingEnd ℂ) Q / (2 * n), -P / (2 * n), fun ρ h1 h2 => ?_⟩
  have hρ : (ρ : ℂ) ≠ 0 := by exact_mod_cast (hr.trans h1).ne'
  have hc := circ_cont hr (rad_diff hw).continuousOn h1 h2
  have he : Continuous fun θ : ℝ => cexp (n * θ * I) := by fun_prop
  have hcs : Continuous fun θ : ℝ => (starRingEnd ℂ) (rad w (circleMap 0 ρ θ)) := Complex.continuous_conj.comp hc
  have h3 : ∫ θ in (0 : ℝ)..2 * π, rad w (circleMap 0 ρ θ) * cexp (n * θ * I) = ((ρ : ℂ) ^ n)⁻¹ * P := by
    rw [← hP ρ h1 h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [zpow_natCast, circle_pow]
    field_simp
  have h4 : ∫ θ in (0 : ℝ)..2 * π, (starRingEnd ℂ) (rad w (circleMap 0 ρ θ)) * cexp (n * θ * I) =
      (ρ : ℂ) ^ n * (starRingEnd ℂ) Q := by
    have h5 : (ρ : ℂ) ^ n * Q = ∫ θ in (0 : ℝ)..2 * π, rad w (circleMap 0 ρ θ) * (cexp (n * θ * I))⁻¹ := by
      rw [← hQ ρ h1 h2, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [zpow_neg, zpow_natCast, circle_pow, mul_inv]
      field_simp
    have h6 := congrArg (starRingEnd ℂ) h5
    rw [← intervalIntegral.intervalIntegral_conj] at h6
    simp only [map_mul, map_pow, Complex.conj_ofReal] at h6
    rw [h6]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [← conj_exp, Complex.conj_conj]
  have hE : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => cexp (n * t * I) / (n * I)) (cexp (n * θ * I)) θ := by
    intro θ
    have h := (((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (n : ℂ)).mul_const I).cexp.div_const (n * I)
    refine (h.congr_deriv ?_)
    have := mul_ne_zero hnc I_ne_zero
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
    field_simp
  have hU : ∀ θ : ℝ, HasDerivAt (fun t : ℝ => (w (circleMap 0 ρ t) : ℂ)) ((-(rad w (circleMap 0 ρ θ)).im : ℝ) : ℂ) θ :=
    fun θ => (turn_deriv hw (circle_mem hr h1 h2 θ)).ofReal_comp
  have hci : Continuous fun θ : ℝ => ((-(rad w (circleMap 0 ρ θ)).im : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Complex.continuous_im.comp hc).neg
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * π) (fun θ _ => hU θ) (fun θ _ => hE θ)
    (hci.intervalIntegrable _ _) (he.intervalIntegrable _ _)
  have h2p : cexp (n * ((2 * π : ℝ) : ℂ) * I) = 1 := by
    rw [show (n : ℂ) * ((2 * π : ℝ) : ℂ) * I = n * (2 * π * I) by push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I n
  have h0p : circleMap 0 ρ (2 * π) = circleMap 0 ρ 0 := by
    simp [circleMap]
  rw [h2p, h0p] at hp
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_self, zero_sub] at hp
  have hfin : ∫ θ in (0 : ℝ)..2 * π, ((-(rad w (circleMap 0 ρ θ)).im : ℝ) : ℂ) * (cexp (n * θ * I) / (n * I)) =
      (2 * n : ℂ)⁻¹ * ((∫ θ in (0 : ℝ)..2 * π, rad w (circleMap 0 ρ θ) * cexp (n * θ * I)) -
        ∫ θ in (0 : ℝ)..2 * π, (starRingEnd ℂ) (rad w (circleMap 0 ρ θ)) * cexp (n * θ * I)) := by
    have i1 : IntervalIntegrable (fun θ : ℝ => rad w (circleMap 0 ρ θ) * cexp (n * θ * I)) volume 0 (2 * π) :=
      (hc.mul he).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ : ℝ => (starRingEnd ℂ) (rad w (circleMap 0 ρ θ)) * cexp (n * θ * I))
      volume 0 (2 * π) := (hcs.mul he).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub i1 i2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [← sub_mul, Complex.sub_conj]
    push_cast
    field_simp
    rw [Complex.I_sq]
    ring
  unfold mode
  rw [hp, hfin, h3, h4]
  field_simp
  ring

/-- The mode 0: its derivative in `ρ` is `b / ρ`. -/
theorem mode_zero (hr : 0 < r) (hw : Harmonic (Rg r) w) :
    ∃ a b : ℝ, ∀ ρ : ℝ, r < ρ → ρ < 1 → mode w 0 ρ = ((a + b * Real.log ρ : ℝ) : ℂ) := by
  obtain ⟨P, hP⟩ := cauchy_ring hr hw 0
  let m : ℝ → ℝ := fun ρ => ∫ θ in (0 : ℝ)..2 * π, w (circleMap 0 ρ θ)
  have hD : ∀ ρ ∈ Ioo r 1, HasDerivAt m (ρ⁻¹ * P.re) ρ := by
    intro ρ hρ
    obtain ⟨a, ha, haρ⟩ := exists_between hρ.1
    obtain ⟨b, hbρ, hb⟩ := exists_between hρ.2
    have hcp : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) (2 * π)) := isCompact_Icc.prod isCompact_Icc
    have hco : ContinuousOn (fun x : ℝ × ℝ => x.1⁻¹ * (rad w (circleMap 0 x.1 x.2)).re)
        (Icc a b ×ˢ Icc (0 : ℝ) (2 * π)) := by
      refine (continuousOn_fst.inv₀ fun x hx => (hr.trans (ha.trans_le hx.1.1)).ne').mul
        (Complex.continuous_re.comp_continuousOn ((rad_diff hw).continuousOn.comp ?_ ?_))
      · have : Continuous fun x : ℝ × ℝ => circleMap 0 x.1 x.2 := by
          unfold circleMap; fun_prop
        exact this.continuousOn
      · exact fun x hx => circle_mem hr (ha.trans_le hx.1.1) (hx.1.2.trans_lt hb) x.2
    obtain ⟨C, hC⟩ := hcp.exists_bound_of_continuousOn hco
    have hmc : ∀ s : ℝ, r < s → s < 1 → Continuous fun θ : ℝ => w (circleMap 0 s θ) := fun s h1 h2 =>
      circ_cont hr (w_cont hw) h1 h2
    have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := 2 * π)
      (F := fun s θ => w (circleMap 0 s θ)) (F' := fun s θ => s⁻¹ * (rad w (circleMap 0 s θ)).re)
      (bound := fun _ => C) (Ioo_mem_nhds haρ hbρ)
      (by
        filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with s hs
        exact (hmc s hs.1 hs.2).aestronglyMeasurable)
      ((hmc ρ hρ.1 hρ.2).intervalIntegrable _ _)
      ((continuous_const.mul (Complex.continuous_re.comp
        (circ_cont hr (rad_diff hw).continuousOn hρ.1 hρ.2))).aestronglyMeasurable)
      (ae_of_all _ fun θ hθ s hs => by
        rw [uIoc_of_le Real.two_pi_pos.le] at hθ
        exact hC (s, θ) ⟨Ioo_subset_Icc_self hs, Ioc_subset_Icc_self hθ⟩)
      intervalIntegrable_const
      (ae_of_all _ fun θ _ s hs => radial_deriv hw (hr.trans (ha.trans hs.1))
        (circle_mem hr (ha.trans hs.1) (hs.2.trans hb) θ))).2
    refine h.congr_deriv ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hi : IntervalIntegrable (fun θ : ℝ => rad w (circleMap 0 ρ θ)) volume 0 (2 * π) :=
      (circ_cont hr (rad_diff hw).continuousOn hρ.1 hρ.2).intervalIntegrable _ _
    have h7 := hP ρ hρ.1 hρ.2
    simp only [zpow_zero, mul_one] at h7
    rw [← h7]
    exact Complex.reCLM.intervalIntegral_comp_comm hi
  let c : ℝ := (r + 1) / 2
  refine ⟨m c - P.re * Real.log c, P.re, fun ρ h1 h2 => ?_⟩
  have hc : c ∈ Ioo r 1 := by constructor <;> simp only [c] <;> linarith
  have hm : mode w 0 ρ = (m ρ : ℂ) := by
    simp only [mode, m, Nat.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    exact intervalIntegral.integral_ofReal
  have hd0 : ∀ x ∈ Ioo r 1, HasDerivAt (fun s => m s - P.re * Real.log s) 0 x := by
    intro x hx
    refine ((hD x hx).sub ((Real.hasDerivAt_log (hr.trans hx.1).ne').const_mul P.re)).congr_deriv ?_
    ring
  have hk := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (hd0 x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd0 x hx).deriv) ⟨h1, h2⟩ hc
  rw [hm]
  congr 1
  linarith

end

end IGBlueprint.Lib.N79_1Cmn
