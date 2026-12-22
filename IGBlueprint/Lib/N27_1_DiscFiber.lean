import IGBlueprint.Lib.SectorSeparation
import IGBlueprint.Lib.N15_3Access
import IGBlueprint.Lib.SphereRiemann

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- `F` has at most one preimage of `p` in the closure of `V`. -/
def soleFiber (F : SphereMap) (V : Set Sph) (p : Sph) : Prop :=
  ∀ x ∈ closure V, ∀ y ∈ closure V, F x = p → F y = p → x = y

/-- A point of the boundary set with connected complement has one preimage (27.1, card 234). -/
theorem DiscFiber {C U : Set Sph} (hc : IsClosed C) (hu : IsComp Cᶜ U)
    {G : SphereMap} (hg : Extended G disc U) {p : Sph} (hp : p ∈ C)
    (hd : IsConnected (C \ {p})) :
    soleFiber G disc p := by
  have hle : (accesses G p).encard ≤ 1 := by
    have h := SectorSeparation.accesses_le hc hu hg p
      (by rw [N15_3Acc.componentsOf_eq hd]; exact finite_singleton _)
    rwa [N15_3Acc.componentsOf_eq hd, encard_singleton] at h
  have hmem : ∀ x ∈ closure disc, G x = p → x ∈ accesses G p := by
    intro x hx hGx
    have hxn : x ∉ disc := fun hxd => by
      have h1 : G x ∈ U := hg.1.2.2.1.mapsTo hxd
      obtain ⟨z, -, rfl⟩ := hu
      rw [hGx] at h1
      exact (connectedComponentIn_subset _ _ h1) hp
    obtain ⟨v, hv, rfl⟩ := SphereRiemann.closure_disc_subset hx
    have hv1 : ‖v‖ ≤ 1 := by rwa [mem_closedBall, dist_zero_right] at hv
    have hv2 : ¬ ‖v‖ < 1 := fun h => hxn ⟨v, by rwa [D, mem_ball, dist_zero_right], rfl⟩
    exact ⟨⟨v, by rw [circle, mem_sphere, dist_zero_right]; linarith [not_lt.1 hv2], rfl⟩, hGx⟩
  intro x hx y hy hGx hGy
  by_contra hne
  have h2 := (encard_le_encard (show ({x, y} : Set Sph) ⊆ accesses G p by
    rintro _ (rfl | rfl)
    exacts [hmem _ hx hGx, hmem _ hy hGy])).trans hle
  rw [encard_pair hne] at h2
  norm_num at h2

end IGBlueprint.Lib.N27_1
