import IGBlueprint.Lib.N59_2FinSob
import IGBlueprint.Lib.N4_5

/-!
# Node 59.2: a holomorphic map seen through flat rescalings

For `g` holomorphic near a real point and real on the reals, the functions
`Re g (x + i t y)` and `Im g (x + i t y) / t` have derivatives of every order bounded uniformly in
`t ∈ (0, 1]` (`thin_bound`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ContDiff

namespace IGBlueprint.Lib.N59_2Fin

/-- The flattening `x + i y ↦ x + i t y`. -/
def sq (t : ℝ) (z : ℂ) : ℂ := (z.re : ℂ) + ((t * z.im : ℝ) : ℂ) * Complex.I

@[simp] theorem sq_re (t : ℝ) (z : ℂ) : (sq t z).re = z.re := by simp [sq]
@[simp] theorem sq_im (t : ℝ) (z : ℂ) : (sq t z).im = t * z.im := by simp [sq]

theorem contDiff_sq (t : ℝ) : ContDiff ℝ ∞ (sq t) := by
  unfold sq
  have h1 : ContDiff ℝ ∞ (fun z : ℂ => (z.re : ℂ)) :=
    (Complex.ofRealCLM.comp Complex.reCLM).contDiff
  have h2 : ContDiff ℝ ∞ (fun z : ℂ => ((t * z.im : ℝ) : ℂ) * Complex.I) := by
    have h3 : ContDiff ℝ ∞ (fun z : ℂ => ((t * z.im : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Complex.imCLM.contDiff)
    exact h3.mul contDiff_const
  exact h1.add h2

theorem continuous_sq (t : ℝ) : Continuous (sq t) := (contDiff_sq t).continuous

/-- Real part of the flattened function. -/
def thU (t : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℝ := (g (sq t z)).re
/-- Rescaled imaginary part of the flattened function. -/
def thV (t : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℝ := (g (sq t z)).im / t

/-- Holomorphic on the ball of radius `r` at the real point `p` and real on the reals. -/
structure RH (g : ℂ → ℂ) (p r : ℝ) : Prop where
  diff : DifferentiableOn ℂ g (ball (p : ℂ) r)
  real : ∀ x : ℝ, (x : ℂ) ∈ ball (p : ℂ) r → (g x).im = 0

variable {g : ℂ → ℂ} {p r : ℝ}

theorem RH.deriv (h : RH g p r) : RH (deriv g) p r := by
  refine ⟨h.diff.deriv isOpen_ball, fun x hx => ?_⟩
  refine N4_5.im_deriv_eq_zero (h.diff.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt ?_
  have hc : ContinuousAt (fun y : ℝ => (y : ℂ)) x := Complex.continuous_ofReal.continuousAt
  filter_upwards [hc.preimage_mem_nhds (isOpen_ball.mem_nhds hx)] with y hy using h.real y hy

theorem RH.contDiffAt (h : RH g p r) {w : ℂ} (hw : w ∈ ball (p : ℂ) r) : ContDiffAt ℝ ∞ g w :=
  ((h.diff.analyticAt (isOpen_ball.mem_nhds hw)).contDiffAt (n := ∞)).restrict_scalars ℝ

theorem RH.contDiffAt_comp (h : RH g p r) {t : ℝ} {z : ℂ} (hw : sq t z ∈ ball (p : ℂ) r) :
    ContDiffAt ℝ ∞ (fun z => g (sq t z)) z :=
  ContDiffAt.comp (g := g) (f := sq t) z (h.contDiffAt hw) (contDiff_sq t).contDiffAt

theorem RH.contDiffAt_U (h : RH g p r) {t : ℝ} {z : ℂ} (hw : sq t z ∈ ball (p : ℂ) r) :
    ContDiffAt ℝ ∞ (thU t g) z :=
  Complex.reCLM.contDiff.contDiffAt.comp z (h.contDiffAt_comp hw)

theorem RH.contDiffAt_V (h : RH g p r) {t : ℝ} {z : ℂ} (hw : sq t z ∈ ball (p : ℂ) r) :
    ContDiffAt ℝ ∞ (thV t g) z :=
  (Complex.imCLM.contDiff.contDiffAt.comp z (h.contDiffAt_comp hw)).div_const t

theorem RH.hasFDerivAt (h : RH g p r) {t : ℝ} {z : ℂ} (hw : sq t z ∈ ball (p : ℂ) r) :
    HasFDerivAt (fun z => g (sq t z))
      ((((ContinuousLinearMap.toSpanSingleton ℂ (_root_.deriv g (sq t z))).restrictScalars ℝ).comp
        (Complex.ofRealCLM.comp Complex.reCLM + (t : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ
          Complex.I).comp Complex.imCLM)))) z := by
  have h1 : HasFDerivAt g ((ContinuousLinearMap.toSpanSingleton ℂ (_root_.deriv g (sq t z))).restrictScalars ℝ)
      (sq t z) :=
    ((h.diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have h2 : HasFDerivAt (sq t) (Complex.ofRealCLM.comp Complex.reCLM +
      (t : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp Complex.imCLM)) z := by
    have e : sq t = ⇑(Complex.ofRealCLM.comp Complex.reCLM +
      (t : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ Complex.I).comp Complex.imCLM)) := by
      funext w
      simp [sq, mul_assoc]
    rw [e]
    exact ContinuousLinearMap.hasFDerivAt _
  exact h1.comp z h2

theorem RH.fderiv_U (h : RH g p r) {t : ℝ} (ht : t ≠ 0) {z : ℂ} (hw : sq t z ∈ ball (p : ℂ) r) :
    fderiv ℝ (thU t g) z = thU t (_root_.deriv g) z • Complex.reCLM +
      (-(t ^ 2) * thV t (_root_.deriv g) z) • Complex.imCLM := by
  have h1 : HasFDerivAt (thU t g) _ z := Complex.reCLM.hasFDerivAt.comp z (h.hasFDerivAt hw)
  rw [h1.fderiv]
  ext v <;> simp [thU, thV] <;> field_simp

theorem RH.fderiv_V (h : RH g p r) {t : ℝ} (ht : t ≠ 0) {z : ℂ} (hw : sq t z ∈ ball (p : ℂ) r) :
    fderiv ℝ (thV t g) z = thV t (_root_.deriv g) z • Complex.reCLM +
      thU t (_root_.deriv g) z • Complex.imCLM := by
  have h1 : HasFDerivAt (fun z => (g (sq t z)).im) _ z :=
    Complex.imCLM.hasFDerivAt.comp z (h.hasFDerivAt hw)
  have h2 : HasFDerivAt (thV t g) _ z := h1.mul_const t⁻¹
  rw [h2.fderiv]
  ext v <;> simp [thU, thV] <;> field_simp

theorem norm_iter_smul_le {a : ℂ → ℝ} {z : ℂ} (ha : ContDiffAt ℝ ∞ a z) (L : ℂ →L[ℝ] ℝ)
    (hL : ‖L‖ ≤ 1) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun w => a w • L) z‖ ≤ ‖iteratedFDeriv ℝ j a z‖ := by
  have e : (fun w => a w • L) = (ContinuousLinearMap.toSpanSingleton ℝ L) ∘ a := by
    funext w; simp
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_left _ ha (by exact_mod_cast le_top)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton]
  exact mul_le_of_le_one_left (norm_nonneg _) hL

theorem norm_reCLM_le : ‖Complex.reCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa using Complex.abs_re_le_norm z
theorem norm_imCLM_le : ‖Complex.imCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    simpa using Complex.abs_im_le_norm z

theorem eventually_sq_mem {t : ℝ} {z : ℂ} (hw : sq t z ∈ ball (p : ℂ) r) :
    ∀ᶠ w in 𝓝 z, sq t w ∈ ball (p : ℂ) r :=
  (continuous_sq t).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hw)

/-- **Uniform bounds.** -/
theorem thin_bound (j : ℕ) : ∀ g : ℂ → ℂ, RH g p r → ∀ r' < r, ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z : ℂ, |z.im| ≤ R → sq t z ∈ closedBall (p : ℂ) r' →
      ‖iteratedFDeriv ℝ j (thU t g) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ j (thV t g) z‖ ≤ C := by
  induction j with
  | zero =>
    intro g hg r' hr' R
    have hsub : closedBall (p : ℂ) r' ⊆ ball (p : ℂ) r := closedBall_subset_ball hr'
    obtain ⟨M, hM⟩ := (isCompact_closedBall (p : ℂ) r').exists_bound_of_continuousOn
      (hg.diff.continuousOn.mono hsub)
    obtain ⟨M', hM'⟩ := (isCompact_closedBall (p : ℂ) r').exists_bound_of_continuousOn
      (hg.deriv.diff.continuousOn.mono hsub)
    refine ⟨|M| + |M'| * |R|, by positivity, fun t ht0 ht1 z hz hw => ?_⟩
    rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero]
    have h1 : ‖thU t g z‖ ≤ |M| :=
      (Complex.abs_re_le_norm _).trans ((hM _ hw).trans (le_abs_self M))
    have hx : ((z.re : ℝ) : ℂ) ∈ closedBall (p : ℂ) r' := by
      rw [mem_closedBall, Complex.dist_eq] at hw ⊢
      refine le_trans ?_ hw
      have := Complex.abs_re_le_norm (sq t z - p)
      rw [Complex.sub_re, sq_re, Complex.ofReal_re] at this
      rwa [← Complex.ofReal_sub, Complex.norm_real]
    have h2 : ‖g (sq t z) - g (z.re : ℝ)‖ ≤ |M'| * ‖sq t z - (z.re : ℝ)‖ := by
      refine (convex_closedBall (p : ℂ) r').norm_image_sub_le_of_norm_deriv_le
        (fun w hw => hg.diff.differentiableAt (isOpen_ball.mem_nhds (hsub hw)))
        (fun w hw => (hM' w hw).trans (le_abs_self _)) hx hw
    have h3 : ‖sq t z - (z.re : ℝ)‖ = t * |z.im| := by
      rw [sq, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
    have h4 : |(g (sq t z)).im| ≤ |M'| * (t * |z.im|) := by
      have := (Complex.abs_im_le_norm (g (sq t z) - g (z.re : ℝ))).trans h2
      rwa [Complex.sub_im, hg.real _ (hsub hx), sub_zero, h3] at this
    have h5 : ‖thV t g z‖ ≤ |M'| * |R| := by
      rw [thV, Real.norm_eq_abs, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      refine h4.trans ?_
      have h6 : |z.im| ≤ |R| := hz.trans (le_abs_self R)
      calc |M'| * (t * |z.im|) ≤ |M'| * (t * |R|) := by gcongr
        _ = _ := by ring
    exact ⟨h1.trans (le_add_of_nonneg_right (by positivity)),
      h5.trans (le_add_of_nonneg_left (abs_nonneg _))⟩
  | succ j ih =>
    intro g hg r' hr' R
    obtain ⟨C, hC0, hC⟩ := ih (_root_.deriv g) hg.deriv r' hr' R
    refine ⟨C + C, by positivity, fun t ht0 ht1 z hz hw => ?_⟩
    have hwb := closedBall_subset_ball hr' hw
    obtain ⟨hU, hV⟩ := hC t ht0 ht1 z hz hw
    have sU := hg.deriv.contDiffAt_U hwb
    have sV := hg.deriv.contDiffAt_V hwb
    have hjt : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have e1 : fderiv ℝ (thU t g) =ᶠ[𝓝 z] (fun w => thU t (_root_.deriv g) w • Complex.reCLM) +
        fun w => (-(t ^ 2) * thV t (_root_.deriv g) w) • Complex.imCLM := by
      filter_upwards [eventually_sq_mem hwb] with w hw using hg.fderiv_U ht0.ne' hw
    have e2 : fderiv ℝ (thV t g) =ᶠ[𝓝 z] (fun w => thV t (_root_.deriv g) w • Complex.reCLM) +
        fun w => thU t (_root_.deriv g) w • Complex.imCLM := by
      filter_upwards [eventually_sq_mem hwb] with w hw using hg.fderiv_V ht0.ne' hw
    have sV' : ContDiffAt ℝ ∞ (fun w => -(t ^ 2) * thV t (_root_.deriv g) w) z := contDiffAt_const.mul sV
    have hV' : ‖iteratedFDeriv ℝ j (fun w => -(t ^ 2) * thV t (_root_.deriv g) w) z‖ ≤ C := by
      have e : (fun w => -(t ^ 2) * thV t (_root_.deriv g) w) = (-(t ^ 2)) • thV t (_root_.deriv g) := by
        funext w; simp
      rw [e, iteratedFDeriv_const_smul_apply (sV.of_le hjt), norm_smul]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hV
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ ht0.le ht1
    have hs : ∀ a : ℂ → ℝ, ContDiffAt ℝ ∞ a z → ∀ L : ℂ →L[ℝ] ℝ,
        ContDiffAt ℝ j (fun w => a w • L) z := fun a ha L =>
      (ha.smul contDiffAt_const).of_le hjt
    constructor
    · rw [← norm_iteratedFDeriv_fderiv, (e1.iteratedFDeriv ℝ j).eq_of_nhds,
        iteratedFDeriv_add_apply (hs _ sU _) (hs _ sV' _)]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_iter_smul_le sU _ norm_reCLM_le j).trans hU)
        ((norm_iter_smul_le sV' _ norm_imCLM_le j).trans hV'))
    · rw [← norm_iteratedFDeriv_fderiv, (e2.iteratedFDeriv ℝ j).eq_of_nhds,
        iteratedFDeriv_add_apply (hs _ sV _) (hs _ sU _)]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_iter_smul_le sV _ norm_reCLM_le j).trans hV)
        ((norm_iter_smul_le sU _ norm_imCLM_le j).trans hU))

end IGBlueprint.Lib.N59_2Fin
