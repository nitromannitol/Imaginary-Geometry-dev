import IGBlueprint.S69CopiesData
import IGBlueprint.Lib.N69_1Fin
import IGBlueprint.Lib.N69Top
import IGBlueprint.S35Targets
import IGBlueprint.S42First
import IGBlueprint.S66Proper

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 69.1. The common contact is a point of the chosen lift,
even if another sheet has the same physical landing. -/
theorem n69_1 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, ∃ W, reachCommon D K w u g W ∧
      ∀ x ∈ commonInterior (geometricBanks K w u g), precedingRead D K w u g W x := by
  exact (Lib.N69_1Fin.n69_1_of n66_3 n42_2 n35_3) D K w u hK hw hu hD

/-- 69.2. The fields are transports of one sample using
the indicated lift in each copy. -/
theorem n69_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ J : SlitJourney, J.ofAccess K w u g :=
  Lib.N69Top.n69_2 K w u hK hw hu

/-- 69.3. The directed genuine advance and the ordinary
graph are tested in the physical chart, not on the projection
of an unmarked concatenation. -/
theorem n69_3 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.gates D K w u g W :=
  Lib.N69Top.n69_3 D K w u hK hw hu hD

/-- 69.4. The seam is shared by all the designated programs,
including the case in which it is their seed. -/
theorem n69_4 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W :=
  Lib.N69Top.n69_4 D K w u hK hw hu hD

end IGBlueprint
