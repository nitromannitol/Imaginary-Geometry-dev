import IGBlueprint.S27ArrivalData
import IGBlueprint.Arrivals
import IGBlueprint.Capacity
import IGBlueprint.Lib.N27_1Final
import IGBlueprint.Lib.N27_3Final
import IGBlueprint.Lib.N27_3_SlitTransfer

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 27.1. The right trial uses the +λ wall, the reflected trial
the -λ wall. The selected sequence need not fill a cone. -/
theorem n27_1 (k : ℝ) (hk : flowing k) :
    (∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧
    ShrinkingTrials k := by
  exact Lib.N27_1.Q025.n27_1_strict k hk

/-- 27.3. Order the samples as receiver, incoming. At a first
contact both visits must be fresh. Persistence is stated at every
possible first split of a common directed stretch. -/
theorem n27_3 (k : ℝ) (hk : flowing k) :
    ShortHelpers k ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (b : Background) (P : Measure Ω)
      (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ) (h : Ω → Fld b.U) (γ : Ω → Fin 2 → Ray),
      OrdinaryFamily b k P z θ h γ →
      ∀ᵐ x ∂P, let a := fun i => Passage.ray b.U (z i) (γ x i) k (θ i);
        (∀ T s t, (a 0).firstAt (a 1) T s t → (a 0).rule (a 1) k s t) ∧
        ∀ s t, (a 0).freshAt (a 1) s t → (a 0).matchedIn (a 1) k s t →
          (a 0).matchedOut (a 1) k s t := by
  exact Lib.N27_3.n27_3_of_transfer k hk (Lib.N27_3.slitTransfer k hk)

end IGBlueprint
