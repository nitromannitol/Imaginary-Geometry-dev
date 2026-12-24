import IGBlueprint.S70RangeData
import IGBlueprint.Lib.N69Top
import IGBlueprint.Lib.N69_4FinUseEnd
import IGBlueprint.S42First
import IGBlueprint.S66Proper

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 70.1. Preserve both the projected stopped word
and the full directed lift across the junctions. -/
theorem n70_1 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W ∧
        (∀ s, J.assemble D K u g W (HitProgram.extreme s) = geometricBanks K w u g s) ∧
        ∀ p ∈ lowList D, J.assemble D K u g W p = W p :=
  Lib.N69Top.n70_1 D K w u hK hw hu hD

/-- 70.2. The strict rational letters and their own tests
are those of the supplied dictionary. -/
theorem n70_2 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    lowProgramRange D K w u := by
  exact (Lib.N69_4Use.low_range n66_3 n42_2) D K w u hK hw hu hD

end IGBlueprint
