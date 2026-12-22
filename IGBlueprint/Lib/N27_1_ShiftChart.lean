import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N27_1_ComponentAvoid

/-! Node 27.1, card 74: the shifted chart into the slit window. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem ShiftChart {K : Set ℂ} {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet K q d) U) (hf : Extended F half U)
    {V : Window} (hv : points V = {z : ℂ | z + Complex.I ∈ IGBlueprint.H \ K}) :
    ∃ (D : Set ℂ) (a : ℂ → ℝ), SupercriticalConformalCovariance.IsConformalBijection
      (fun z => localCoord F z - Complex.I) IGBlueprint.H D ∧ D ⊆ points V ∧
      Lift IGBlueprint.H (fun z => localCoord F z - Complex.I) a := by
  have hsub := (ComponentAvoid (p := 0) hu hf.1.2.1.1).1
  have key : ∀ z ∈ IGBlueprint.H, pt (localCoord F z) = F (pt z) ∧
      localCoord F z ∈ IGBlueprint.H ∧ localCoord F z ∉ cutSet K q d := by
    intro z hz
    obtain ⟨⟨w, hw, he⟩, hn⟩ := hsub (hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩)
    have : localCoord F z = w := by
      show value (F (pt z)) = w
      rw [← he]; rfl
    rw [this]
    exact ⟨he, hw, fun hc => hn ⟨w, hc, he⟩⟩
  have hd : DifferentiableOn ℂ (fun z => localCoord F z - Complex.I) IGBlueprint.H := by
    intro z hz
    have hne : F (pt z) ≠ pole := by
      rw [← (key z hz).1]; exact OnePoint.coe_ne_infty _
    exact ((hf.1.2.2.2.2 z ⟨z, hz, rfl⟩ hne).sub_const Complex.I).differentiableWithinAt
  have hi : InjOn (fun z => localCoord F z - Complex.I) IGBlueprint.H := by
    intro x hx y hy h
    have h' : localCoord F x = localCoord F y := sub_left_inj.1 h
    have : F (pt x) = F (pt y) := by rw [← (key x hx).1, ← (key y hy).1, h']
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ this)
  obtain ⟨a, ha⟩ := exists_lift_H hd hi
  refine ⟨_, a, ⟨hd, hi.bijOn_image⟩, ?_, ha⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [hv]
  show localCoord F z - Complex.I + Complex.I ∈ IGBlueprint.H \ K
  rw [sub_add_cancel]
  exact ⟨(key z hz).2.1, fun h => (key z hz).2.2 (Or.inl h)⟩

end IGBlueprint.Lib.N27_1
