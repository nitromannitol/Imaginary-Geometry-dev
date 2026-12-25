import IGBlueprint.Lenses
import IGBlueprint.Lib.N4_1CorrA

/-!
# The difference of the two readings is harmonic

A continuous logarithm of a holomorphic function is holomorphic. So the mean of one ray, read through a
holomorphic chart, minus the mean of another ray and the two singular terms, is harmonic.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem differentiableOn_of_exp {U : Set ℂ} (hU : IsOpen U) {g G : ℂ → ℂ} (hG : ContinuousOn G U)
    (hg : DifferentiableOn ℂ g U) (hexp : ∀ w ∈ U, Complex.exp (G w) = g w) :
    DifferentiableOn ℂ G U := by
  intro w0 hw0
  refine DifferentiableAt.differentiableWithinAt ?_
  have hUn : ∀ᶠ w in 𝓝 w0, w ∈ U := hU.mem_nhds hw0
  have hne : g w0 ≠ 0 := by
    rw [← hexp w0 hw0]
    exact Complex.exp_ne_zero _
  have hGc : ContinuousAt G w0 := hG.continuousAt (hU.mem_nhds hw0)
  have hq : DifferentiableAt ℂ (fun w => g w / g w0) w0 :=
    (hg.differentiableAt (hU.mem_nhds hw0)).div_const _
  have hslit : g w0 / g w0 ∈ Complex.slitPlane := by
    rw [div_self hne]
    exact Complex.one_mem_slitPlane
  have hlog : DifferentiableAt ℂ (fun w => G w0 + Complex.log (g w / g w0)) w0 :=
    (hq.clog hslit).const_add _
  refine hlog.congr_of_eventuallyEq ?_
  have him : ∀ᶠ w in 𝓝 w0, |(G w - G w0).im| < π := by
    have h1 : ContinuousAt (fun w => |(G w - G w0).im|) w0 :=
      (Complex.continuous_im.continuousAt.comp (hGc.sub continuousAt_const)).abs
    have h2 : |(G w0 - G w0).im| < π := by simpa using Real.pi_pos
    exact h1.tendsto.eventually (Iio_mem_nhds h2)
  filter_upwards [him, hUn] with w h1 h2
  have h3 : Complex.exp (G w - G w0) = g w / g w0 := by
    rw [Complex.exp_sub, hexp w h2, hexp w0 hw0]
  have h4 := abs_lt.1 h1
  rw [← h3, Complex.log_exp h4.1 h4.2.le]
  ring

/-- The mean of one ray minus the mean of another and the two singular terms, through a chart. -/
theorem harmonic_arc_diff {U : Set ℂ} (hU : IsOpen U) {V1 V2 : Set ℂ} {F1 F2 : ℂ → ℝ}
    (h1 : Harmonic V1 F1) (h2 : Harmonic V2 F2) {g G : ℂ → ℂ} {z a : ℂ} (hg : DifferentiableOn ℂ g U)
    (hm1 : ∀ w ∈ U, g w - z ∈ V1) (hm2 : ∀ w ∈ U, g w - a ∈ V2) (hG : ContinuousOn G U)
    (hexp : ∀ w ∈ U, Complex.exp (G w) = g w - z) (α β c : ℝ) :
    Harmonic U (fun w => F1 (g w - z) - (F2 (g w - a) + α * (G w).im + β * (G w).re + c)) := by
  intro w hw
  have hGa : AnalyticAt ℂ G w :=
    (differentiableOn_of_exp hU hG (hg.sub_const z) hexp).analyticAt (hU.mem_nhds hw)
  have hga : AnalyticAt ℂ g w := hg.analyticAt (hU.mem_nhds hw)
  have h3 := IGBlueprint.Lib.N4_1.harmonicAt_comp (f := fun w => g w - z) (h1 _ (hm1 w hw))
    (hga.sub analyticAt_const)
  have h4 := IGBlueprint.Lib.N4_1.harmonicAt_comp (f := fun w => g w - a) (h2 _ (hm2 w hw))
    (hga.sub analyticAt_const)
  have him := hGa.harmonicAt_im.const_smul (c := α)
  have hre := hGa.harmonicAt_re.const_smul (c := β)
  have hc : HarmonicAt (fun _ : ℂ => c) w := by
    have := (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (c : ℂ)) w).harmonicAt_re
    simpa using this
  have h5 := h3.sub (((h4.add him).add hre).add hc)
  refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun x => ?_)).1 h5
  simp

end IGBlueprint.PrintedP5
