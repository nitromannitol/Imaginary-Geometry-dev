import IGBlueprint.Lib.N4_1AmbientArgCalibration
import IGBlueprint.Lib.N4_1AmbientWinding
import InteractingSLE.Spec.Sec6.DrivingArgLift
import InteractingSLE.Foundations.Complex.DerivLog

/-! The spatial winding branch can be normalized from a single surviving
real endpoint. The actual derivative-chain identity determines the
branch throughout a connected upper collar. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE
namespace IGBlueprint.Lib.N4_1
open N4_5X

theorem ambient_winding_spatial {W U : ℝ → ℝ} (hW : Continuous W) (hU : Continuous U)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) {ψ : ℂ → ℂ} {S : Set ℂ} (hS : IsPreconnected S)
    (hψc : ContinuousOn ψ S) (hactive : ∀ z∈S, z∈H\fwdHull W t ∧ ψ z∈H\fwdHull U s)
    {a₀ : ℂ → ℝ} (ha₀c : ContinuousOn a₀ S) (ha₀ : ∀ z∈S, ArgOf (a₀ z) (deriv ψ z))
    {d : ℂ → ℂ} (hd : ContinuousOn d S) (hslit : ∀ z∈S, d z∈slitPlane)
    (hchain : ∀ z∈S, deriv (fwdMap U s) (ψ z)*deriv ψ z=d z*deriv (fwdMap W t) z)
    {x y : ℝ} {u v : ℝ → ℂ} (hu : IsForwardSol W (x:ℂ) t u) (hv : IsForwardSol U (y:ℂ) s v)
    (hnear : S∈𝓝[H] (x:ℂ)) (hψlim : Tendsto ψ (𝓝[H] (x:ℂ)) (𝓝[H] (y:ℂ)))
    (ha₀lim : Tendsto a₀ (𝓝[H] (x:ℂ)) (𝓝 0))
    {b : ℝ} (hb : 0<b) (hdlim : Tendsto d (𝓝[H] (x:ℂ)) (𝓝 (b:ℂ))) :
    ∀ z∈S, (logDerivFwd U s (ψ z)).im+a₀ z-(logDerivFwd W t z).im=arg (d z) := by
  let A := fun z => (logDerivFwd U s (ψ z)).im+a₀ z-(logDerivFwd W t z).im
  let f := fun z => A z-arg (d z)
  have hL : ContinuousOn (fun z => (logDerivFwd U s (ψ z)).im) S := fun z hz =>
    (Complex.continuous_im.continuousAt.comp (InteractingSLE.continuousAt_logDerivFwd hU hs (hactive z hz).2)).comp_continuousWithinAt (hψc z hz)
  have hR : ContinuousOn (fun z => (logDerivFwd W t z).im) S := fun z hz =>
    (Complex.continuous_im.continuousAt.comp (InteractingSLE.continuousAt_logDerivFwd hW ht (hactive z hz).1)).continuousWithinAt
  have harg : ContinuousOn (fun z => arg (d z)) S := fun z hz => (continuousAt_arg (hslit z hz)).comp_continuousWithinAt (hd z hz)
  have hfc : ContinuousOn f S := ((hL.add ha₀c).sub hR).sub harg
  have hf : MapsTo f S N4_5.TT := by
    intro z hz
    have h₁ : ArgOf ((logDerivFwd U s (ψ z)).im+a₀ z) (deriv (fwdMap U s) (ψ z)*deriv ψ z) := by
      rw [Ito.deriv_fwdMap_eq_exp hU hs (hactive z hz).2]
      exact argOf_mul (argOf_exp _) (ha₀ z hz)
    have h₂ : ArgOf (arg (d z)+(logDerivFwd W t z).im) (deriv (fwdMap U s) (ψ z)*deriv ψ z) := by
      rw [hchain z hz,Ito.deriv_fwdMap_eq_exp hW ht (hactive z hz).1]
      exact argOf_mul (N4_2.argOf_arg (slitPlane_ne_zero (hslit z hz))) (argOf_exp _)
    have he := N4_5.sub_mem_TT (argOf_sub_mem_TT h₁) (argOf_sub_mem_TT h₂)
    convert he using 1
    dsimp [f,A]
    ring
  have hOld := Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real hW ht hu
  have hNew := (Sec6.tendsto_im_logDerivFwd_of_isForwardSol_real hU hs hv).comp hψlim
  have hF := (continuousAt_arg (ofReal_mem_slitPlane.2 hb)).tendsto.comp hdlim
  rw [arg_ofReal_of_nonneg hb.le] at hF
  have hlim : Tendsto f (𝓝[H] (x:ℂ)) (𝓝 0) := by
    simpa only [f,A,Function.comp_apply,add_zero,sub_zero] using ((hNew.add ha₀lim).sub hOld).sub hF
  haveI : NeBot (𝓝[H] (x:ℂ)) := nhdsWithin_QH_neBot x
  intro z hz
  have he : ∀ᶠ w in 𝓝[H] (x:ℂ), f w=f z := by
    filter_upwards [hnear] with w hw
    exact hS.constant_of_mapsTo N4_5.isDiscrete_TT hfc hf hw hz
  have hzero := tendsto_nhds_unique (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)) hlim
  exact sub_eq_zero.1 hzero

end IGBlueprint.Lib.N4_1
