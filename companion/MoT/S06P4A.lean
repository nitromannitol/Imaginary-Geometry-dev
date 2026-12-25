import MoT.S06P4Def

/-!
# Piece P4, lemmas 1: Harnack's inequality on a disk, periodicity, the mass of one ball
-/

set_option autoImplicit false
noncomputable section

open Set Metric MeasureTheory InnerProductSpace
open scoped Real ENNReal

namespace MoT.S06P4

/-- Harnack's upper bound on a closed disk, by the Poisson formula. -/
theorem harnack_upper {f : ℂ → ℝ} {c w : ℂ} {R : ℝ} (hf : HarmonicOnNhd f (closedBall c R)) (h0 : ∀ z ∈ sphere c R, 0 ≤ f z)
    (hw : w ∈ ball c R) : f w ≤ (R + ‖w - c‖) / (R - ‖w - c‖) * f c := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hcf : ContinuousOn f (sphere c |R|) := by
    rw [abs_of_pos hR]
    exact fun z hz => (hf z (sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt
  have hK : ContinuousOn (Complex.re ∘ herglotzRieszKernel c w) (sphere c |R|) := by
    rw [abs_of_pos hR]
    have : ∀ x ∈ sphere c R, x - c - (w - c) ≠ 0 := by
      intro x hx h
      have : x = w := by linear_combination h
      subst this
      exact absurd (mem_ball.1 hw) (by rw [mem_sphere.1 hx]; exact lt_irrefl _)
    refine Complex.continuous_re.comp_continuousOn ?_
    rw [herglotzRieszKernel_fun_def]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) this
  rw [← hf.circleAverage_re_herglotzRieszKernel_smul hw]
  have hm : f c = Real.circleAverage f c R :=
    (InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos hR])).symm
  rw [hm, ← smul_eq_mul, ← Real.circleAverage_smul]
  refine Real.circleAverage_mono (hK.smul hcf).circleIntegrable' (hcf.const_smul _).circleIntegrable' ?_
  intro x hx
  rw [abs_of_pos hR] at hx
  exact mul_le_mul_of_nonneg_right (re_herglotzRieszKernel_le hx hw) (h0 x hx)

/-- If `u ≤ m` on the closed disk of radius `R`, and `(R + r) ≤ q (R - r)`, then `m - u ≤ q (m - u(c))` on the ball of radius `r`. -/
theorem sub_le_of_le {u : ℂ → ℝ} {c : ℂ} {R r m q : ℝ} (hu : HarmonicOnNhd u (closedBall c R)) (hm : ∀ z ∈ closedBall c R, u z ≤ m)
    (hr : 0 < r) (hrR : r < R) (hq : R + r ≤ q * (R - r)) {w : ℂ} (hw : w ∈ ball c r) : m - u w ≤ q * (m - u c) := by
  have hwn : ‖w - c‖ < r := mem_ball_iff_norm.1 hw
  have hh : HarmonicOnNhd (fun z => m - u z) (closedBall c R) := fun z hz => (harmonicAt_const m).sub (hu z hz)
  have h := harnack_upper hh (fun z hz => sub_nonneg.2 (hm z (sphere_subset_closedBall hz))) (ball_subset_ball hrR.le hw)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (hm c (mem_closedBall_self (hr.trans hrR).le))))
  rw [div_le_iff₀ (by linarith)]
  have hq1 : 0 ≤ q := by
    by_contra hq0
    nlinarith [mul_pos (neg_pos.2 (not_le.1 hq0)) (sub_pos.2 hrR)]
  nlinarith [mul_nonneg hq1 (sub_nonneg.2 hwn.le)]

/-- The translate by `n` periods. -/
theorem periodic_int {u : ℂ → ℝ} (hp : ∀ z ∈ cBand, u (z + (2 * π : ℝ) * Complex.I) = u z) (n : ℤ) :
    ∀ z ∈ cBand, u (z + (n * (2 * π) : ℝ) * Complex.I) = u z := by
  have hb : ∀ z ∈ cBand, ∀ t : ℝ, z + (t : ℂ) * Complex.I ∈ cBand := fun z hz t => by simpa [cBand] using hz
  induction n using Int.induction_on with
  | zero => intro z _; simp
  | succ i ih =>
    intro z hz
    refine Eq.trans (congrArg u ?_) ((hp _ (hb z hz (i * (2 * π)))).trans (ih z hz))
    push_cast; ring
  | pred i ih =>
    intro z hz
    refine (hp _ (hb z hz _)).symm.trans (Eq.trans (congrArg u ?_) (ih z hz))
    push_cast; ring

/-- A cylinder ball which stays in the open band. -/
theorem cylBall_subset {z : ℂ} {s : ℝ} (h1 : 1 + s ≤ z.re) (h2 : z.re + s ≤ 2) : cylBall z s ⊆ oBand := by
  rintro w ⟨n, hn⟩
  have h := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hn)
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero] at h
  rw [abs_lt] at h
  exact ⟨by linarith, by linarith⟩

theorem isOpen_cylBall (z : ℂ) (s : ℝ) : IsOpen (cylBall z s) := by
  have : cylBall z s = ⋃ n : ℤ, (fun w : ℂ => w + (n * (2 * π) : ℝ) * Complex.I) ⁻¹' ball z s := by
    ext w; simp [cylBall]
  rw [this]
  exact isOpen_iUnion fun n => isOpen_ball.preimage (by fun_prop)

/-- A lower bound of `u` on one ball gives a lower bound of the integral. -/
theorem mass_ball {u : ℂ → ℝ} {μ : Measure ℂ} {Z γ m s b : ℝ} {z : ℂ} (hγ : 0 < γ) (hb0 : 0 ≤ b)
    (hp : ∀ z ∈ cBand, u (z + (2 * π : ℝ) * Complex.I) = u z) (h1 : 1 + s ≤ z.re) (h2 : z.re + s ≤ 2)
    (hu : ∀ w ∈ ball z s, m ≤ u w) (hμ : ENNReal.ofReal (Z * s ^ 11) ≤ μ (cylBall z s))
    (hb : b ≤ Real.exp (γ * m) * s ^ 11) :
    ENNReal.ofReal (b * Z) ≤ ∫⁻ z in oBand, ENNReal.ofReal (Real.exp (γ * u z)) ∂μ := by
  rcases le_or_gt Z 0 with hZ | hZ
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hb0 hZ)]; exact zero_le
  have hsub := cylBall_subset h1 h2
  calc ENNReal.ofReal (b * Z) ≤ ENNReal.ofReal (Real.exp (γ * m)) * ENNReal.ofReal (Z * s ^ 11) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
    _ ≤ ENNReal.ofReal (Real.exp (γ * m)) * μ (cylBall z s) := by gcongr
    _ = ∫⁻ _ in cylBall z s, ENNReal.ofReal (Real.exp (γ * m)) ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ w in cylBall z s, ENNReal.ofReal (Real.exp (γ * u w)) ∂μ := by
        refine setLIntegral_mono' (isOpen_cylBall z s).measurableSet fun w hw => ?_
        have hwb : w ∈ cBand := Ioo_subset_Icc_self (hsub hw)
        obtain ⟨n, hn⟩ := hw
        have := hu _ hn
        rw [periodic_int hp n w hwb] at this
        gcongr
    _ ≤ _ := lintegral_mono_set hsub

end MoT.S06P4
