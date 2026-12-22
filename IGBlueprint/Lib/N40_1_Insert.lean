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

/-- Density gives a dictionary cut inside any interval of the current strand,
keeping the whole history available. -/
theorem Insert (c : SwitchState) (k : ℝ) (D : ChordDictionary) (A : Set ℝ) (p : List Switch) (θ : ℝ) (h : D.dense c k A)
    (hp : (∀ i ∈ p, i ∈ D.letters A) ∧ (∀ a j b, p = a ++ j::b → (c.run k a).available k j)) (hθ : θ ∈ A) (hr : (c.run k p).runs k θ)
    (u v : ℝ≥0∞) (hu : u < v) (hv : v ≤ ((c.run k p).strand k θ).life) :
    ∃ n, let i : Switch := (θ,D θ n)
         let d := c.run k p
         i.2 d.record (d.strand k θ) ∈ Ioo u v ∧
         (∀ j ∈ p ++ [i], j ∈ D.letters A) ∧
         ∀ a j b, p ++ [i] = a ++ j::b → (c.run k a).available k j := by
  obtain ⟨n, hn, hav⟩ := h p hp.1 hp.2 θ hθ hr u v hu hv
  refine ⟨n, hn, ?_, ?_⟩
  · intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · exact hp.1 j hj
    · rw [List.mem_singleton.1 hj]
      exact ⟨hθ, n, rfl⟩
  · intro a j b he
    obtain rfl | ⟨b, z, rfl⟩ := b.eq_nil_or_concat
    · obtain ⟨hpa, hij⟩ := List.append_inj' he rfl
      rw [← hpa, ← (List.cons.inj hij).1]
      exact hav
    · rw [List.concat_eq_append] at he
      have he' : p ++ [(θ, D θ n)] = (a ++ j::b) ++ [z] := by
        rw [he, List.append_assoc, List.cons_append]
      exact hp.2 a j b (List.append_inj' he' rfl).1

end IGBlueprint.Lib.N40_1
