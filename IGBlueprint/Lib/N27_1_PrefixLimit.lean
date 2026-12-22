import IGBlueprint.Laws
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! 27.1: the limit of the prefixes maps to the point. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint PiNat

theorem PrefixLimit {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f)
    {w : ℕ → ℕ} {x : X} (h : ∀ n, x ∈ closure (f '' cylinder w n)) :
    f w = x := by

  by_contra hne
  obtain ⟨U, V, hU, hV, hwU, hxV, hd⟩ := t2_separation hne
  obtain ⟨t, ⟨v, n, rfl⟩, hwv, hvU⟩ :=
    (isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open
      (show w ∈ f ⁻¹' U from hwU) (hU.preimage hf)
  have hc : cylinder v n = cylinder w n := (mem_cylinder_iff_eq.1 hwv).symm
  obtain ⟨y, hyV, a, ha, rfl⟩ := mem_closure_iff.1 (h n) V hV hxV
  rw [hc] at hvU
  exact Set.disjoint_left.1 hd (hvU ha) hyV

end IGBlueprint.Lib.N27_1
