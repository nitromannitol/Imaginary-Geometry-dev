import IGBlueprint.Lib.N4_5X

/-! Calibrate the continuous winding difference on a connected upper
neighborhood from one surviving real boundary point. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N4_1
open N4_5X

theorem ambient_arg_calibration {S : Set ℂ} (hS : IsPreconnected S)
    {d : ℂ → ℂ} {A : ℂ → ℝ} (hd : ContinuousOn d S) (hA : ContinuousOn A S)
    (hslit : ∀ z ∈ S, d z ∈ slitPlane) (harg : ∀ z ∈ S, ArgOf (A z) (d z))
    {x : ℝ} (hnear : S ∈ 𝓝[QuantumZipper.H] (x:ℂ))
    (hlim : Tendsto (fun z => A z-arg (d z)) (𝓝[QuantumZipper.H] (x:ℂ)) (𝓝 0)) :
    ∀ z ∈ S, A z = arg (d z) := by
  let f (z : ℂ) := A z-arg (d z)
  have hfa : ContinuousOn (fun z => arg (d z)) S := by
    intro z hz
    exact (continuousAt_arg (hslit z hz)).comp_continuousWithinAt (hd z hz)
  have hfc : ContinuousOn f S := hA.sub hfa
  have hf : MapsTo f S N4_5.TT := fun z hz => argOf_sub_mem_TT (harg z hz)
  haveI := nhdsWithin_QH_neBot x
  intro z hz
  have hconst : ∀ᶠ y in 𝓝[QuantumZipper.H] (x:ℂ), f y = f z := by
    filter_upwards [hnear] with y hy
    exact hS.constant_of_mapsTo N4_5.isDiscrete_TT hfc hf hy hz
  have hzero := tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)) hlim
  exact sub_eq_zero.1 hzero

end IGBlueprint.Lib.N4_1
