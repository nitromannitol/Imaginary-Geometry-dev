import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! A smooth replacement for `(x-a)_+` with derivative in `[0,1]`,
zero precisely below the level and strictly positive above it. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ContDiff NNReal

namespace IGBlueprint.Lib.N30_2PositiveCut

/-- A smooth, monotone, one-Lipschitz positive truncation vanishing
exactly on the lower level half-line. -/
theorem exists_positive_cut (a : ℝ) (ha : 0 < a) : ∃ η : ℝ → ℝ,
    ContDiff ℝ ∞ η ∧ η 0 = 0 ∧ LipschitzWith 1 η ∧
    (∀ t, 0 ≤ deriv η t ∧ deriv η t ≤ 1) ∧ (∀ t, η t = 0 ↔ t ≤ a) := by
  let f (t : ℝ) := Real.smoothTransition (t-a)
  let η (t : ℝ) := ∫ z in a..t, f z
  have hs : ContDiff ℝ ∞ f := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hc : Continuous f := hs.continuous
  have hd (x : ℝ) : HasDerivAt η (f x) x := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hderiv : deriv η = f := funext fun t => (hd t).deriv
  have hdiff : Differentiable ℝ η := fun x => (hd x).differentiableAt
  have hsη : ContDiff ℝ ∞ η := contDiff_infty_iff_deriv.2 ⟨hdiff,hderiv.symm ▸ hs⟩
  have hnonneg (t : ℝ) : 0 ≤ f t := Real.smoothTransition.nonneg _
  have hle (t : ℝ) : f t ≤ 1 := Real.smoothTransition.le_one _
  have hlip : LipschitzWith 1 η := lipschitzWith_of_nnnorm_deriv_le hdiff (fun t => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one,hderiv,Real.norm_eq_abs,abs_of_nonneg (hnonneg t)]
    exact hle t)
  have hz (t : ℝ) : η t = 0 ↔ t ≤ a := by
    constructor
    · intro ht
      by_contra h
      have hlt : a < t := lt_of_not_ge h
      have hp : 0 < η t := intervalIntegral.integral_pos hlt hc.continuousOn (fun z _ => hnonneg z)
        ⟨t,⟨hlt.le,le_rfl⟩,Real.smoothTransition.pos_of_pos (sub_pos.2 hlt)⟩
      exact hp.ne' ht
    · intro ht
      have he : EqOn f (fun _ => (0 : ℝ)) (uIcc a t) := by
        intro z hz
        rw [uIcc_of_ge ht] at hz
        exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hz.2)
      calc
        η t = ∫ z in a..t, (0 : ℝ) := intervalIntegral.integral_congr he
        _ = 0 := by simp
  refine ⟨η,hsη,(hz 0).2 ha.le,hlip,fun t => ?_,hz⟩
  rw [hderiv]
  exact ⟨hnonneg t,hle t⟩

end IGBlueprint.Lib.N30_2PositiveCut
