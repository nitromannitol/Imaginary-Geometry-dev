import IGBlueprint.Lib.N4_6PoleSelection
import IGBlueprint.Lib.N4_6ReceiveInverse
import IGBlueprint.Lib.N4_6ReflectedInverse
import IGBlueprint.Lib.N4_6AdjustedAccess

/-! The pole selected from the opposite access makes the normalized common
coordinate finite and regular across the entire genuine forward bank. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N4_6ForwardCoord

open InteractingSLE SupercriticalConformalCovariance
open IGBlueprint.Lib.N4_6ReceiveCoord IGBlueprint.Lib.N4_6CommonRotation
open IGBlueprint.Lib.N4_6PositiveReal IGBlueprint.Lib.N4_6ReflectedInverse IGBlueprint.Lib.N4_6AdjustedAccess
open QuantumZipper (Hbar)
open QuantumZipper.CA

/-- With its pole absent, the adjusted physical coordinate extends
holomorphically across a real forward collar. -/
theorem receiveCoord_extension {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H)
    {ψ : ℂ → ℂ} (hψ : IsConformalBijection ψ U (ball 0 1))
    {β γ : ℂ} (hβ : ‖β‖ = 1) (hγ : ‖γ‖ = 1)
    {y r : ℝ} (hr : 0 < r) (hcol : ball (y : ℂ) r ∩ QuantumZipper.H ⊆ U)
    (hfinite : ∀ w : ℂ, Tendsto ψ (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 w) → γ*(β*w) ≠ 1) :
    ∃ δ > 0, δ ≤ r ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (y : ℂ) δ) ∧
      EqOn G (receiveCoord β γ ψ) (ball (y : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ ball (y : ℂ) δ, z.im = 0 → (G z).im = 0) ∧
      MapsTo G (ball (y : ℂ) δ ∩ QuantumZipper.H) QuantumZipper.H ∧ InjOn G (ball (y : ℂ) δ ∩ QuantumZipper.H) := by
  obtain ⟨ρ,hρ,hρr,R,hRd,hRe,hRr⟩ := disk_bank_extension hU hUH hψ hr hcol
  have hRy : Tendsto ψ (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (R y)) := by
    refine (((hRd.differentiableAt (ball_mem_nhds _ hρ)).continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds _ hρ),self_mem_nhdsWithin] with z hz hzH
    exact hRe ⟨hz,hzH⟩
  have hnot := hfinite _ hRy
  have hsub : ball (y : ℂ) ρ ∩ QuantumZipper.H ⊆ U := (inter_subset_inter (ball_subset_ball hρr) subset_rfl).trans hcol
  have hRm : MapsTo R (ball (y : ℂ) ρ ∩ QuantumZipper.H) (ball 0 1) := (hψ.2.mapsTo.mono hsub subset_rfl).congr hRe.symm
  have hRi : InjOn R (ball (y : ℂ) ρ ∩ QuantumZipper.H) := (hψ.2.injOn.mono hsub).congr hRe.symm
  obtain ⟨δ,hδ,hδρ,hGd,hGr,hGm,hGi⟩ := adjusted_access hρ hRd hRr hRm hRi hβ hγ hnot
  refine ⟨δ,hδ,hδρ.trans hρr,receiveCoord β γ R,hGd,?_,hGr,hGm,hGi⟩
  intro z hz
  unfold receiveCoord
  rw [hRe (inter_subset_inter (ball_subset_ball hδρ) subset_rfl hz)]

/-- The real boundary value of a normalized coordinate is read by its
half-plane limit. -/
def realValue (F : ℂ → ℂ) (x : ℝ) : ℝ := (limUnder (𝓝[QuantumZipper.H] (x : ℂ)) F).re

/-- The upper limit and reflected extension agree at every point on its
real diameter. -/
theorem realValue_eq {F G : ℂ → ℂ} {x r : ℝ}
    (hc : ContinuousOn G (ball (x : ℂ) r)) (he : EqOn G F (ball (x : ℂ) r ∩ QuantumZipper.H))
    {y : ℝ} (hy : (y : ℂ) ∈ ball (x : ℂ) r) :
    Tendsto F (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (G y)) ∧ realValue F y = (G y).re := by
  have ht : Tendsto F (𝓝[QuantumZipper.H] (y : ℂ)) (𝓝 (G y)) := by
    refine (((hc _ hy).continuousAt (isOpen_ball.mem_nhds hy)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hy),self_mem_nhdsWithin] with z hz hzH
    exact he ⟨hz,hzH⟩
  have hcl : (y : ℂ) ∈ closure QuantumZipper.H := by rw [closure_H]; simp [Hbar]
  haveI : (𝓝[QuantumZipper.H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  exact ⟨ht,congrArg re (Tendsto.limUnder_eq ht)⟩

/-- Connected intervals of regular forward-bank reflection have a continuous
strictly increasing real boundary coordinate. -/
theorem forward_real_mono {F : ℂ → ℂ} {l r : ℝ}
    (hext : ∀ x ∈ Ioo l r, ∃ δ > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (x : ℂ) δ) ∧
      EqOn G F (ball (x : ℂ) δ ∩ QuantumZipper.H) ∧
      (∀ z ∈ ball (x : ℂ) δ, z.im = 0 → (G z).im = 0) ∧
      MapsTo G (ball (x : ℂ) δ ∩ QuantumZipper.H) QuantumZipper.H ∧ InjOn G (ball (x : ℂ) δ ∩ QuantumZipper.H)) :
    ContinuousOn (realValue F) (Ioo l r) ∧ StrictMonoOn (realValue F) (Ioo l r) := by
  have hder (x : ℝ) (hx : x ∈ Ioo l r) : ∃ d > 0, HasDerivAt (realValue F) d x := by
    obtain ⟨δ,hδ,G,hGd,hGe,hGr,hGm,hGi⟩ := hext x hx
    obtain ⟨d,hd,hval⟩ := reflected_deriv_positive hδ hGd hGr hGm hGi
    have hG := ((hGd.differentiableAt (ball_mem_nhds _ hδ)).hasDerivAt).real_of_complex
    rw [hval,ofReal_re] at hG
    have hev : (fun y : ℝ => (G y).re) =ᶠ[𝓝 x] realValue F := by
      filter_upwards [(continuous_ofReal.continuousAt (x := x)).tendsto.eventually (ball_mem_nhds _ hδ)] with y hy
      exact (realValue_eq hGd.continuousOn hGe hy).2.symm
    exact ⟨d,hd,hG.congr_of_eventuallyEq hev.symm⟩
  have hc : ContinuousOn (realValue F) (Ioo l r) := by
    intro x hx
    obtain ⟨d,-,hd⟩ := hder x hx
    exact hd.continuousAt.continuousWithinAt
  refine ⟨hc,strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc ?_⟩
  intro x hx
  obtain ⟨d,hd,hD⟩ := hder x (interior_subset hx)
  rw [hD.deriv]
  exact hd

end IGBlueprint.Lib.N4_6ForwardCoord
