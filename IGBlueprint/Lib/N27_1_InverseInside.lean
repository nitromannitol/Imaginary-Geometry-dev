import IGBlueprint.Lib.N27_1_InverseLimit
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.SphereRiemann

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- The inverse uniformization is continuous on the image (27.1, card 251). -/
theorem InverseInside {U : Set Sph} {F : SphereMap} (hf : Extended F half U) (hu : U ⊆ half) :
    ContinuousOn (value ∘ Function.invFunOn F half) U := by
  intro p hp
  have hbij := hf.1.2.2.1
  obtain ⟨x, hx, hFx⟩ := hbij.surjOn hp
  have hUo : IsOpen U := hf.1.2.1.1
  have hint : ∀ a ∈ closure half, F a = F x → a ∈ half := by
    intro a ha haF
    by_contra h
    have hfr : a ∈ frontier half := ⟨ha, fun hi => h (interior_subset hi)⟩
    have h1 := N25_6.extended_half_maps_frontier hf hu hfr
    rw [haF, hFx, hUo.frontier_eq] at h1
    exact h1.2 hp
  have hsole : soleFiber F half (F x) := fun a ha b hb haF hbF =>
    hbij.injOn (hint a ha haF) (hint b hb hbF) (haF.trans hbF.symm)
  have hlim := InverseLimit hf (subset_closure hx) hsole (l := 𝓝[U] p) (v := id)
    (by rw [hFx]; exact tendsto_id.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin
  have hinv : Function.invFunOn F half p = x :=
    hbij.injOn (Function.invFunOn_mem (hbij.surjOn hp)) hx
      ((Function.invFunOn_eq (hbij.surjOn hp)).trans hFx.symm)
  have hc : ContinuousWithinAt (Function.invFunOn F half) U p := by
    show Tendsto _ (𝓝[U] p) (𝓝 (Function.invFunOn F half p))
    rw [hinv]
    exact hlim.mono_right nhdsWithin_le_nhds
  have hv : ContinuousAt value (Function.invFunOn F half p) := by
    rw [hinv]
    obtain ⟨z, -, rfl⟩ := hx
    exact SphereRiemann.continuousAt_value z
  exact hv.comp_continuousWithinAt hc

end IGBlueprint.Lib.N27_1
