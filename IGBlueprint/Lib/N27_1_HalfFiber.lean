import IGBlueprint.Lib.N27_1_DiscFiber
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N15_3Ret

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open HydroBdry

/-- The one-preimage property for a half-plane uniformization (27.1, card 235). -/
theorem HalfFiber {C U : Set Sph} (hc : IsClosed C) (hu : IsComp Cᶜ U)
    {F : SphereMap} (hf : Extended F half U) {p : Sph} (hp : p ∈ C)
    (hd : IsConnected (C \ {p})) :
    soleFiber F half p := by
  have hT : T.symm '' disc = half := by
    rw [← T_image_half]
    exact T.toEquiv.symm_image_image half
  have hg : Extended (F ∘ T.symm) disc U := by
    refine extended_comp hf hT SphereRiemann.isRegion_disc ?_
    intro z hz
    have hzb : z ∈ ball (0 : ℂ) 1 := by
      obtain ⟨z', hz', e⟩ := hz
      rw [← OnePoint.coe_injective e]
      exact hz'
    refine ⟨QuantumZipper.CA.cayleyInv z, N15_3Ret.T_symm_pt hzb, ?_⟩
    have hev : (value ∘ T.symm ∘ pt) =ᶠ[𝓝 z] QuantumZipper.CA.cayleyInv := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with y hy
      simp only [Function.comp_apply, N15_3Ret.T_symm_pt hy]
      rfl
    exact (QuantumZipper.CA.differentiableAt_cayleyInv
      (N15_3Ret.ne_one_of_mem_ball hzb)).congr_of_eventuallyEq hev
  have h := DiscFiber hc hu hg hp hd
  have hcl : ∀ x ∈ closure half, T x ∈ closure disc := fun x hx => by
    rw [← T_image_half, ← T.image_closure]
    exact mem_image_of_mem T hx
  intro x hx y hy hFx hFy
  exact T.injective (h (T x) (hcl x hx) (T y) (hcl y hy)
    (by rw [Function.comp_apply, T.symm_apply_apply]; exact hFx)
    (by rw [Function.comp_apply, T.symm_apply_apply]; exact hFy))

end IGBlueprint.Lib.N27_1
