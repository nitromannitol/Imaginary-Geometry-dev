import IGBlueprint.Lib.N27_3Assembly
import IGBlueprint.Lib.N27_3SlitLink
import IGBlueprint.Lib.N27_3_SlitTransition

/-! Node 27.3 from the transfer of the field reader. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_3

open IGBlueprint IGBlueprint.Lib

/-- The statement of node 27.3, given the transfer of the field reader. -/
theorem n27_3_of_transfer (k : ℝ) (hk : flowing k) (htr : SlitTransfer k) :
    ShortHelpers k ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
        ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
          (a 0).matchedOut (a 1) k s t :=
  n27_3_of_continueAt k hk (slit_of hk (slitTransition hk) htr)

end IGBlueprint.Lib.N27_3
