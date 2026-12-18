import IGBlueprint.Lib.N29_1OpeningDiskChart
import IGBlueprint.Lib.N29_1CutBank
import IGBlueprint.Lib.N29_2AnalyticRead
import IGBlueprint.Lib.N29_2ChartInverse

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open TopologicalSpace (Opens)

namespace IGBlueprint.Lib.N29_1
open IGBlueprint N29_2 LQGMetric SupercriticalConformalCovariance
open SupercriticalConformalCovariance.ZBConformal SupercriticalConformalCovariance.Reversal
open SmallGammaGeodesics.CC

/-- The compact support of a conformally pushed test lies in the actual image
of its original support. -/
theorem confPush_support_image {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (φ : Test U) :
    tsupport (confPushTest hf φ : ℂ → ℝ) ⊆ f '' tsupport (φ : ℂ → ℝ) := by
  refine closure_minimal ?_ ((φ.hasCompactSupport.image_of_continuousOn (hf.1.continuousOn.mono φ.tsupport_subset)).isClosed)
  intro y hy
  by_contra hn
  apply hy
  change confPullFun (Function.invFunOn f U) V φ y = 0
  by_cases hv : y ∈ (V : Set ℂ)
  · rw [confPullFun_of_mem hv]
    have hy' : y ∈ f '' (U : Set ℂ) := hf.2.image_eq.symm ▸ hv
    have hzero : φ (Function.invFunOn f U y) = 0 := image_eq_zero_of_notMem_tsupport (fun h =>
      hn ⟨_,h,Function.invFunOn_eq hy'⟩)
    rw [hzero,mul_zero]
  · rw [confPullFun_of_notMem hv]

/-- Evaluation of a conformal push is Borel for a pointwise measurable family
of conformal bijections of two fixed windows. -/
theorem measurable_confPush_eval {Ω : Type} [MeasurableSpace Ω] {U V : Window}
    (f : Ω → ℂ → ℂ) (hf : ∀ ω, IsConformalBijection (f ω) U V)
    (hm : ∀ z ∈ points U, Measurable fun ω => f ω z) (φ : Test U) (y : ℂ) :
    Measurable fun ω => confPushTest (hf ω) φ y := by
  let I := fun ω => Function.invFunOn (f ω) (points U)
  have hI : Measurable I := Measurable.of_eval fun z =>
    measurable_invFunOn_chart (fun ω => (hf ω).1.continuousOn) (fun ω => (hf ω).2.injOn) hm z
  by_cases hy : y ∈ points V
  · have hd : Measurable fun ω => deriv (I ω) y := by
      have he : (fun ω => deriv (I ω) y) = fun ω => derivativeRead (I ω) y := funext fun ω =>
        (derivativeRead_eq ((inverse_conformal (hf ω)).1.differentiableAt (V.isOpen.mem_nhds hy))).symm
      rw [he]
      exact (measurable_derivativeRead y).comp hI
    have hEq (ω : Ω) : confPushTest (hf ω) φ y = ‖deriv (I ω) y‖^2 * φ (I ω y) :=
      confPullFun_of_mem hy
    simp_rw [hEq]
    exact (hd.norm.pow_const 2).mul (φ.continuous.measurable.comp ((measurable_pi_apply y).comp hI))
  · have hEq (ω : Ω) : confPushTest (hf ω) φ y = 0 := confPullFun_of_notMem hy
    simp_rw [hEq]
    exact measurable_const

/-- A fixed anchoring test, regarded as a test of the whole half-plane. -/
def halfBankTest (a : OpeningCode) (n : ℕ) : HTest :=
  let φ := bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n
  ⟨(φ : ℂ → ℝ),φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans (fun _ hz => (PlaneTurn.mem_of_points_hCap hz).1)⟩

/-- Push the fixed bank test into the whole disk. The target zero is outside
the tested cap, so the same function is also a punctured disk test. -/
def diskBankTest (w v ρ : ℝ) (a : OpeningCode) (n : ℕ) : Test dWin :=
  confPushTest (opening_full_disk w v ρ (target a) (radius a) (anchor a)
    (by linarith [(opening_parameters a).1,(opening_parameters a).2.1])) (halfBankTest a n)

theorem diskBankTest_support (w v ρ : ℝ) (a : OpeningCode) (n : ℕ) :
    let o := PlaneTurn.before w v ρ (target a) (radius a) (anchor a)
    tsupport (diskBankTest w v ρ a n : ℂ → ℝ) ⊆
      o.f '' tsupport (bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n : ℂ → ℝ) := by
  intro o
  exact confPush_support_image _ _

def puncturedBankTest (w v ρ : ℝ) (a : OpeningCode) (n : ℕ) : Test punctured :=
  let φ := diskBankTest w v ρ a n
  ⟨(φ : ℂ → ℝ),φ.contDiff,φ.hasCompactSupport,(diskBankTest_support w v ρ a n).trans
    (image_subset_iff.2 ((PlaneTurn.opening_chart w v ρ (target a) (radius a) (anchor a)
      (opening_parameters a).1 (opening_parameters a).2.1).2.2.comp (fun _ h =>
        (bankTest (hCap (2*radius a)) (bumpIn (unmarkedAnchorInterval (radius a) (anchor a))) n).tsupport_subset h)))⟩

/-- Measurability of the fixed-code test values for any measurable marks. -/
theorem measurable_diskBankTest {Ω : Type} [MeasurableSpace Ω] {w v : Ω → ℝ}
    (hw : Measurable w) (hv : Measurable v) (ρ : ℝ) (a : OpeningCode) (n : ℕ) (y : ℂ) :
    Measurable fun ω => diskBankTest (w ω) (v ω) ρ a n y := by
  apply measurable_confPush_eval (fun ω => (PlaneTurn.before (w ω) (v ω) ρ (target a) (radius a) (anchor a)).f)
  intro z hz
  change Measurable fun ω => cis (w ω)*star (target a)/(target a)*(z-target a)/(z-star (target a))
  exact (((((N21_2.continuous_cis.measurable.comp hw).mul_const _).div_const _).mul_const _).div_const _)

/-- The actual pushed bank variance in the full disk is exactly its half-plane
variance, including the tests of the punctured disk obtained by restriction. -/
theorem diskBankTest_variance {w v ρ : ℝ} {a : OpeningCode}
    (hv : (PlaneTurn.before w v ρ (target a) (radius a) (anchor a)).valid)
    (hI : (PlaneTurn.before w v ρ (target a) (radius a) (anchor a)).interval = unmarkedAnchorInterval (radius a) (anchor a)) :
    Tendsto (fun n => greenCov (points dWin) (diskBankTest w v ρ a n) (diskBankTest w v ρ a n)) atTop (𝓝 0) := by
  have h := bank_variance_tendsto_zero hv
  rw [hI] at h
  convert h using 1
  funext n
  exact zeroGFFTestCov_conformal (opening_full_disk w v ρ (target a) (radius a) (anchor a) (by linarith [hv.2.1,hv.2.2.1])) (halfBankTest a n) (halfBankTest a n)

end IGBlueprint.Lib.N29_1
