import IGBlueprint.Lib.N27_1Final
import IGBlueprint.Lib.N27_3IndexedJoint
import IGBlueprint.Lib.N27_3_FirstRule
import IGBlueprint.Lib.N27_3_Confined
import IGBlueprint.Lib.N27_3StrictBounds
import IGBlueprint.Lib.N27_3_GatesLink

/-! Node 27.3: the whole statement from the persistence rule `ContinueAt`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- The statement of node 27.3, given its persistence rule. -/
theorem n27_3_of_continueAt (k : ℝ) (hk : flowing k) (hc : ContinueAt k) :
    ShortHelpers k ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
        ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
          (a 0).matchedOut (a 1) k s t := by
  have hf : First k :=
    @firstRule k hk (@joint k hk) (gates hk (strictBounds hk))
  refine ⟨confined hk (N27_1.Q025.n27_1_strict k hk).2 hf hc, ?_⟩
  intro Ω _ b P z θ h γ ho
  filter_upwards [@hf Ω _ b P z θ h γ ho, @hc Ω _ b P z θ h γ ho] with x h₁ h₂
  exact ⟨h₁, h₂⟩

end IGBlueprint.Lib.N27_3
