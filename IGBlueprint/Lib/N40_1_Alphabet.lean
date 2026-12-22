import IGBlueprint.S40Dictionary
import IGBlueprint.S05
import IGBlueprint.S04Local
import IGBlueprint.Lib.N42_1Angle
import IGBlueprint.Lib.N42_1JoinGeometry
import IGBlueprint.Lib.N42_1Sampler

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

/-- The letters, holds and entries used by the schedules form a countable
alphabet, hence there are countably many finite histories. -/
theorem Alphabet (C : Set (List Switch)) (D : ChordDictionary) (A : Set ℝ) (hc : C.Countable) (ha : A.Countable) :
    ∃ E : Set Switch, E.Countable ∧ D.letters A ⊆ E ∧ (∀ θ ∈ A, hold θ ∈ E) ∧
      (∀ p ∈ C, ∀ i ∈ p, i ∈ E) ∧
      {p : List Switch | ∀ i ∈ p, i ∈ E}.Countable := by
  let E : Set Switch := (⋃ p ∈ C, {i | i ∈ p}) ∪
    ((fun q : ℝ × ℕ => ((q.1, D q.1 q.2) : Switch)) '' (A ×ˢ univ)) ∪ hold '' A
  have hE : E.Countable :=
    ((hc.biUnion fun p _ => p.finite_toSet.countable).union
      ((ha.prod countable_univ).image _)).union (ha.image hold)
  refine ⟨E, hE, ?_, ?_, ?_, ?_⟩
  · rintro i ⟨hθ, n, hT⟩
    exact Or.inl (Or.inr ⟨(i.1, n), ⟨hθ, trivial⟩, Prod.ext rfl hT.symm⟩)
  · intro θ hθ
    exact Or.inr ⟨θ, hθ, rfl⟩
  · intro p hp i hi
    exact Or.inl (Or.inl (mem_biUnion hp hi))
  · haveI : Countable E := hE.to_subtype
    have hsub : {p : List Switch | ∀ i ∈ p, i ∈ E} ⊆ range (List.map (Subtype.val : E → Switch)) := by
      intro p hp
      refine ⟨p.attach.map fun i => ⟨i.1, hp i.1 i.2⟩, ?_⟩
      rw [List.map_map]
      exact List.attach_map_subtype_val p
    exact (countable_range _).mono hsub

end IGBlueprint.Lib.N40_1
