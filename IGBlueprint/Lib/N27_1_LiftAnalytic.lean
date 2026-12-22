import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Node 27.1, card 177. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1


theorem LiftAnalytic {F : ℂ → ℂ} {x : ℂ} (hc : ContinuousAt F x)
    (hd : DifferentiableAt ℂ (fun z => Complex.exp (F z)) x) :
    DifferentiableAt ℂ F x := by
  set G : ℂ → ℂ := fun z => Complex.exp (F z) / Complex.exp (F x) with hG
  have hGd : DifferentiableAt ℂ G x := hd.div_const _
  have hG1 : G x = 1 := div_self (Complex.exp_ne_zero _)
  have hlog : DifferentiableAt ℂ (fun z => Complex.log (G z) + F x) x :=
    (hGd.clog (by rw [hG1]; exact Complex.one_mem_slitPlane)).add_const _
  refine hlog.congr_of_eventuallyEq ?_
  have him : ∀ᶠ z in 𝓝 x, |(F z - F x).im| < π := by
    have : ContinuousAt (fun z => |(F z - F x).im|) x :=
      (Complex.continuous_im.continuousAt.comp (hc.sub continuousAt_const)).abs
    exact this.tendsto.eventually (gt_mem_nhds (show |(F x - F x).im| < π by simp [Real.pi_pos]))
  filter_upwards [him] with z hz
  rw [abs_lt] at hz
  have h2 : G z = Complex.exp (F z - F x) := (Complex.exp_sub _ _).symm
  rw [h2, Complex.log_exp hz.1 hz.2.le, sub_add_cancel]

end IGBlueprint.Lib.N27_1
