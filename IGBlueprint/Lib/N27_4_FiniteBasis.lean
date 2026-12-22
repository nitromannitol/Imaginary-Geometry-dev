import IGBlueprint.Geometry
import IGBlueprint.Lib.CurveBorel

/-! Finite unions of a countable basis separate compact sets (Node 27.4, card 167). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem finite_basis_cover :
    ∃ D : Finset ℕ → Set Sph, ∀ (K B : Set Sph), IsCompact K →
      (∀ p ∈ K, ∃ V : Set Sph, IsOpen V ∧ p ∈ V ∧ V ⊆ B) →
      ∃ i, K ⊆ D i ∧ D i ⊆ B := by
  haveI := CurveBorel.sph_secondCountable
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis Sph
  refine ⟨fun i => ⋃ n ∈ i, b n, fun K B hK hcov => ?_⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun j : {n : ℕ // b n ⊆ B} => b j.1)
    (fun j => hb.isOpen ⟨j.1, rfl⟩) (fun p hp => by
      obtain ⟨V, hV, hpV, hVB⟩ := hcov p hp
      obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ := hb.exists_subset_of_mem_open hpV hV
      exact mem_iUnion.2 ⟨⟨n, h2.trans hVB⟩, h1⟩)
  refine ⟨S.image Subtype.val, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨j, hj, h1⟩ := mem_iUnion₂.1 (hS hp)
    exact mem_iUnion₂.2 ⟨j.1, Finset.mem_image_of_mem _ hj, h1⟩
  · obtain ⟨n, hn, h1⟩ := mem_iUnion₂.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hn
    exact j.2 h1

end IGBlueprint.Lib.N27_4
