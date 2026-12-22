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

/-- An available history followed by a hold is a dictionary program, interior
along the way, and its range lies in the dictionary ranges. -/
theorem Program (c : SwitchState) (k : ℝ) (D : ChordDictionary) (A : Set ℝ) (p : List Switch) (θ : ℝ)
    (hp : (∀ i ∈ p, i ∈ D.letters A) ∧ (∀ a j b, p = a ++ j::b → (c.run k a).available k j)) (hθ : θ ∈ A) :
    p ++ [hold θ] ∈ D.programs A ∧ c.interior k (p ++ [hold θ]) ∧
    ((c.run k p).run k [hold θ]).past.trace ⊆ ordinaryRanges c k (D.programs A) := by
  have hmem : p ++ [hold θ] ∈ D.programs A := ⟨p, hp.1, θ, hθ, rfl⟩
  have hint : c.interior k (p ++ [hold θ]) := by
    intro u i v he hv
    obtain rfl | ⟨w, z, rfl⟩ := v.eq_nil_or_concat
    · exact absurd rfl hv
    rw [List.concat_eq_append] at he
    have he' : p ++ [hold θ] = (u ++ i::w) ++ [z] := by
      rw [he, List.append_assoc, List.cons_append]
    have hpe : p = u ++ i::w := (List.append_inj' he' rfl).1
    intro d _ _
    exact hp.2 u i w hpe
  refine ⟨hmem, hint, fun z hz => subset_closure ⟨p ++ [hold θ], hmem, hint, ?_⟩⟩
  simpa only [SwitchState.run, List.foldl_append] using hz

end IGBlueprint.Lib.N40_1
