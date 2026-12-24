import IGBlueprint.Lib.N79_1CmnDefs
import IGBlueprint.Lib.N76_1FinAreaEnd

/-!
# Node 79.1, `CutMean`: the ring tests and their pull-backs
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.QMarkov
open scoped Real Classical

namespace IGBlueprint.Lib.N79_1Cmn

/-- the closed ring which carries the test number `k` -/
def shell (k : ℕ) : Set ℂ := {z | 1 ≤ 2 ^ k * (1 - ‖z‖ ^ 2) ∧ 2 ^ k * (1 - ‖z‖ ^ 2) ≤ 2}

theorem isClosed_shell (k : ℕ) : IsClosed (shell k) :=
  have hc : Continuous fun z : ℂ => (2 : ℝ) ^ k * (1 - ‖z‖ ^ 2) := by fun_prop
  (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)

theorem shell_lt {k : ℕ} {z : ℂ} (hz : z ∈ shell k) : ‖z‖ < 1 := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos h2.le (not_lt.1 h)
    linarith [hz.1]
  nlinarith [norm_nonneg z]

theorem isCompact_shell (k : ℕ) : IsCompact (shell k) :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_shell k) fun _ hz =>
    mem_closedBall_zero_iff.2 (shell_lt hz).le

theorem shell_eventually {r : ℝ} (hr1 : r < 1) : ∀ᶠ k in atTop, shell k ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  wlog h0 : 0 ≤ r generalizing r
  · exact (this zero_lt_one le_rfl).mono fun k hk z hz => ⟨(not_le.1 h0).trans (hk hz).1, (hk hz).2⟩
  have hp : 0 < 1 - r ^ 2 := by nlinarith
  have h := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).eventually_gt_atTop (2 / (1 - r ^ 2))
  filter_upwards [h] with k hk z hz
  refine ⟨?_, shell_lt hz⟩
  by_contra hc
  have h1 : ‖z‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hc) 2
  rw [div_lt_iff₀ hp] at hk
  have h2 : (2 : ℝ) ^ k * (1 - r ^ 2) ≤ 2 ^ k * (1 - ‖z‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [hz.2]

theorem ringTest_zero {k n : ℕ} {b : Bool} {z : ℂ} (hz : z ∉ shell k) : ringTest k n b z = 0 := by
  have h : bump (2 ^ k * (1 - ‖z‖ ^ 2)) = 0 := by
    unfold bump
    by_cases h1 : 1 ≤ 2 ^ k * (1 - ‖z‖ ^ 2)
    · have h2 : ¬ 2 ^ k * (1 - ‖z‖ ^ 2) ≤ 2 := fun h => hz ⟨h1, h⟩
      rw [expNegInvGlue.zero_of_nonpos (show 2 - 2 ^ k * (1 - ‖z‖ ^ 2) ≤ 0 by linarith), mul_zero]
    · rw [expNegInvGlue.zero_of_nonpos (show 2 ^ k * (1 - ‖z‖ ^ 2) - 1 ≤ 0 by linarith), zero_mul]
  unfold ringTest
  rw [h, mul_zero, zero_mul]

theorem tsupport_ringTest (k n : ℕ) (b : Bool) : tsupport (ringTest k n b) ⊆ shell k :=
  closure_minimal (fun _ hz => by_contra fun h => hz (ringTest_zero h)) (isClosed_shell k)

theorem ringTest_smooth (k n : ℕ) (b : Bool) : ContDiff ℝ (⊤ : ℕ∞) (ringTest k n b) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ => (2 : ℝ) ^ k * (1 - ‖z‖ ^ 2) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ => bump (2 ^ k * (1 - ‖z‖ ^ 2)) :=
    (expNegInvGlue.contDiff.comp (h1.sub contDiff_const)).mul (expNegInvGlue.contDiff.comp (contDiff_const.sub h1))
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ => z ^ n := contDiff_id.pow n
  have h4 : ContDiff ℝ (⊤ : ℕ∞) fun z : ℂ => if b then (z ^ n).im else (z ^ n).re := by
    cases b
    · simp only [Bool.false_eq_true, ite_false]
      exact Complex.reCLM.contDiff.comp h3
    · simp only [ite_true]
      exact Complex.imCLM.contDiff.comp h3
  exact (contDiff_const.mul h2).mul h4

section Pull

variable {W : Window} {d : ℂ → ℂ}

theorem isOpen_img (hd : DifferentiableOn ℂ d (points W)) (hi : InjOn d (points W)) : IsOpen (d '' points W) :=
  SmallGammaGeodesics.CC.isOpen_image_conf W.isOpen hd hi

/-- the inverse of the chart -/
def back (W : Window) (d : ℂ → ℂ) : ℂ → ℂ := Function.invFunOn d (points W)

theorem back_chart (hi : InjOn d (points W)) {z : ℂ} (hz : z ∈ points W) : back W d (d z) = z :=
  hi.leftInvOn_invFunOn hz

theorem back_mem {x : ℂ} (hx : x ∈ d '' points W) : back W d x ∈ points W := Function.invFunOn_mem hx

theorem chart_back {x : ℂ} (hx : x ∈ d '' points W) : d (back W d x) = x := Function.invFunOn_eq hx

theorem back_diff (hd : DifferentiableOn ℂ d (points W)) (hi : InjOn d (points W)) :
    DifferentiableOn ℂ (back W d) (d '' points W) := fun _ hx =>
  (SmallGammaGeodesics.CC.hasDerivAt_leftInv W.isOpen hd hi (fun _ hw => back_chart hi hw) hx).differentiableAt
    |>.differentiableWithinAt

/-- The pull-back of a test of the disk is a test of the window. -/
theorem pull_test (hd : DifferentiableOn ℂ d (points W)) (hi : InjOn d (points W)) {ψ : ℂ → ℝ} {S : Set ℂ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hS : IsCompact S) (h0 : ∀ z ∉ S, ψ z = 0) (hSW : S ⊆ d '' points W) :
    ContDiff ℝ (⊤ : ℕ∞) (pull W d ψ) ∧ HasCompactSupport (pull W d ψ) ∧
      tsupport (pull W d ψ) ⊆ back W d '' S := by
  have hK : IsCompact (back W d '' S) := hS.image_of_continuousOn ((back_diff hd hi).continuousOn.mono hSW)
  have hz : ∀ z ∉ back W d '' S, pull W d ψ z = 0 := by
    intro z hz
    unfold pull
    by_cases hzW : z ∈ points W
    · rw [indicator_of_mem hzW, h0 _ (fun h => hz ⟨d z, h, back_chart hi hzW⟩), zero_mul]
    · exact indicator_of_notMem hzW _
  have hsup : tsupport (pull W d ψ) ⊆ back W d '' S :=
    closure_minimal (fun z h => by_contra fun h' => h (hz z h')) hK.isClosed
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, HasCompactSupport.of_support_subset_isCompact hK
    (subset_tsupport _ |>.trans hsup), hsup⟩
  by_cases hzW : z ∈ points W
  · have ha : AnalyticAt ℂ d z := hd.analyticAt (W.isOpen.mem_nhds hzW)
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) d z := (ha.contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (deriv d) z := (ha.deriv.contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ
    have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => ψ (d z) * ‖deriv d z‖ ^ 2) z :=
      (hψ.contDiffAt.comp z h1).mul (h2.norm_sq ℝ)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [W.isOpen.mem_nhds hzW] with y hy
    exact indicator_of_mem (s := points W) hy _
  · have hzK : z ∉ back W d '' S := by
      rintro ⟨x, hx, rfl⟩
      exact hzW (back_mem (hSW hx))
    refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    exact hz y hy

theorem back_sub {S : Set ℂ} (hSW : S ⊆ d '' points W) : back W d '' S ⊆ points W := by
  rintro _ ⟨x, hx, rfl⟩
  exact back_mem (hSW hx)

/-- Change of variables for the pull-back. -/
theorem integral_pull (hd : DifferentiableOn ℂ d (points W)) (hi : InjOn d (points W)) (v ψ : ℂ → ℝ)
    (h0 : ∀ z ∉ d '' points W, ψ z = 0) :
    ∫ z, v z * pull W d ψ z = ∫ x, v (back W d x) * ψ x := by
  have h1 : ∫ x, v (back W d x) * ψ x = ∫ x in d '' points W, v (back W d x) * ψ x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [h0 x hx, mul_zero]).symm
  have h2 : ∫ z, v z * pull W d ψ z = ∫ z in points W, v z * pull W d ψ z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      unfold pull; rw [indicator_of_notMem hx, mul_zero]).symm
  have h3 := IGBlueprint.Lib.N76_1Fin.integral_image (V := points W) W.isOpen hd hi fun x => v (back W d x) * ψ x
  rw [h1, h2, h3]
  refine setIntegral_congr_fun W.isOpen.measurableSet fun z hz => ?_
  have hz' : z ∈ points W := hz
  simp only [pull, indicator_of_mem hz', back_chart hi hz', Real.rpow_two]
  ring

end Pull

end IGBlueprint.Lib.N79_1Cmn
