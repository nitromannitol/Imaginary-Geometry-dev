import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N4_5X
import InteractingSLE.Foundations.Loewner.HullKernel

/-! A conformal map to the upper half-plane admits a derivative argument
normalized at a real anchor with a positive derivative limit. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric Function
open SupercriticalConformalCovariance InteractingSLE
namespace IGBlueprint.Lib.N4_1
open N5_3LiftBase N4_5X

theorem ambient_normalized_lift {D : Set ℂ} (hDo : IsOpen D) {f : ℂ → ℂ}
    (hf : IsConformalBijection f D H) {x b : ℝ} (hb : 0<b)
    (hnear : D∈𝓝[H] (x:ℂ)) (hlim : Tendsto (deriv f) (𝓝[H] (x:ℂ)) (𝓝 (b:ℂ))) :
    ∃ a₀, Lift D f a₀ ∧ Tendsto a₀ (𝓝[H] (x:ℂ)) (𝓝 0) := by
  let inv := invFunOn f D
  have hi := isConformalBijection_invFunOn hDo hf
  have hdc : ContinuousOn (deriv f) D := (hf.1.deriv hDo).continuousOn
  have hn : ∀ z∈D, deriv f z≠0 := fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hDo hf.1 hf.2.injOn hz
  have hs : (b:ℂ)∈slitPlane := ofReal_mem_slitPlane.2 hb
  have hN := inter_mem hnear (hlim.eventually (isOpen_slitPlane.mem_nhds hs))
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhdsWithin_iff.1 hN
  let B := ball (x:ℂ) δ∩H
  have hBD : B⊆D := fun z hz => (hδN hz).1
  have hBslit : ∀ z∈B, deriv f z∈slitPlane := fun z hz => (hδN hz).2
  haveI : NeBot (𝓝[H] (x:ℂ)) := nhdsWithin_QH_neBot x
  have hBn : B∈𝓝[H] (x:ℂ) := inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ hδ)) self_mem_nhdsWithin
  have hBe : ∀ᶠ z in 𝓝[H] (x:ℂ), z∈B := hBn
  obtain ⟨z₀,hz₀⟩ := hBe.exists
  have hinv : ∀ z∈D, inv (f z)=z := hf.2.injOn.leftInvOn_invFunOn
  have hcomp : ContinuousOn (deriv f ∘ inv) H := hdc.comp hi.1.continuousOn hi.2.mapsTo
  have hn' : ∀ w∈H, (deriv f ∘ inv) w≠0 := fun w hw => hn _ (hi.2.mapsTo hw)
  have ha₀ : ArgOf (arg (deriv f z₀)) ((deriv f ∘ inv) (f z₀)) := by
    rw [Function.comp_apply,hinv z₀ (hBD hz₀)]
    exact N4_2.argOf_arg (hn z₀ (hBD hz₀))
  obtain ⟨β,hβc,hβ0,hβ⟩ := exists_arg_lift_convex (convex_halfSpace_im_gt 0) hcomp hn'
    (hf.2.mapsTo (hBD hz₀)) ha₀
  let α := β ∘ f
  have hαc : ContinuousOn α D := hβc.comp hf.1.continuousOn hf.2.mapsTo
  have hα : ∀ z∈D, ArgOf (α z) (deriv f z) := by
    intro z hz
    have h := hβ (f z) (hf.2.mapsTo hz)
    simpa only [α,Function.comp_apply,hinv z hz] using h
  have hα0 : α z₀=arg (deriv f z₀) := hβ0
  have he : EqOn α (fun z => arg (deriv f z)) B := arg_lifts_eqOn
    ((convex_ball (x:ℂ) δ).inter (convex_halfSpace_im_gt 0)).isPreconnected (hαc.mono hBD)
    (fun z hz => (continuousAt_arg (hBslit z hz)).comp_continuousWithinAt (hdc z (hBD hz) |>.mono hBD))
    (fun z hz => hα z (hBD hz)) (fun z hz => N4_2.argOf_arg (hn z (hBD hz))) hz₀ hα0
  have harg := (continuousAt_arg hs).tendsto.comp hlim
  rw [arg_ofReal_of_nonneg hb.le] at harg
  exact ⟨α,⟨hαc,hα⟩,harg.congr' (hBe.mono fun z hz => (he hz).symm)⟩

end IGBlueprint.Lib.N4_1
