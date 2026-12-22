import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1_TrialDisk
import IGBlueprint.Lib.N27_1_ClosedFit
import IGBlueprint.Lib.N27_1_AccessShrink

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

theorem AccessTrace {xs ys : ℕ → ℝ} (hx : Tendsto xs atTop (𝓝 0)) (hy : Tendsto ys atTop (𝓝 0))
    (hp : ∀ n, 0 < ys n) {K : Set ℂ} {p : ℂ} {F : ℂ → ℂ} (hf : accessAt F K p)
    {z : ℕ → ℂ} (hz : ∀ᶠ n in atTop, F ((xs n : ℂ) + ys n * Complex.I) = z n) :
    ∀ᶠ n in atTop, let g := F ∘ (affChart (xs n) (ys n)).2.1
      ContinuousOn g (closure trialDisk) ∧ InjOn g (closure trialDisk) ∧
      DifferentiableOn ℂ g trialDisk ∧ g Complex.I = z n ∧
      ∀ w ∈ closure trialDisk, g w ∈ K ↔ w.im = 0 := by
  obtain ⟨V, hV, hVm⟩ := hf.2.2.2.2.exists_mem
  filter_upwards [ClosedFit hx hy hp hV, hz] with n hn hzn
  intro g
  have hAc : Continuous (affChart (xs n) (ys n)).2.1 := by
    show Continuous fun w : ℂ => (xs n : ℂ) + ys n * w
    fun_prop
  have hy0 : (ys n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hp n).ne'
  have hAi : Function.Injective (affChart (xs n) (ys n)).2.1 := fun u v h => by
    change (xs n : ℂ) + ys n * u = xs n + ys n * v at h
    exact mul_left_cancel₀ hy0 (add_left_cancel h)
  have hm : MapsTo (affChart (xs n) (ys n)).2.1 (closure trialDisk) (closure IGBlueprint.H) :=
    fun w hw => (hn hw).1
  have hH : MapsTo (affChart (xs n) (ys n)).2.1 trialDisk IGBlueprint.H := fun w hw => by
    show 0 < ((affChart (xs n) (ys n)).2.1 w).im
    rw [im_affChart]
    exact mul_pos (hp n) hw.1
  have hAd : DifferentiableOn ℂ (affChart (xs n) (ys n)).2.1 trialDisk := by
    show DifferentiableOn ℂ (fun w : ℂ => (xs n : ℂ) + ys n * w) trialDisk
    fun_prop
  refine ⟨hf.2.1.comp hAc.continuousOn hm, hf.2.2.1.comp hAi.injOn hm,
    hf.2.2.2.1.comp hAd hH, hzn, fun w hw => ?_⟩
  show F ((affChart (xs n) (ys n)).2.1 w) ∈ K ↔ w.im = 0
  rw [hVm _ (hn hw).2 (hn hw).1, im_affChart]
  exact mul_eq_zero.trans (or_iff_right (hp n).ne')

end IGBlueprint.Lib.N27_1
