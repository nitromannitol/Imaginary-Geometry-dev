import IGBlueprint.S70RangeData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 70.1. Preserve both the projected stopped word
and the full directed lift across the junctions. -/
theorem n70_1 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, ∀ J : SlitJourney, J.ofAccess K w u g →
      (∀ s, J.assemble D K w u g (HitProgram.extreme s) = geometricBanks K w u g s) ∧
      (∀ p ∈ HitProgram.dictionary D ∪ range HitProgram.extreme,
        let A := J.assemble D K w u g p
        A.Simple ∧ programLift u (fromCenter D K w u p g) A) := by
  sorry

/-- 70.2. The strict rational letters and their own tests
are those of the supplied dictionary. -/
theorem n70_2 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    lowProgramRange D K w u := by
  sorry

end IGBlueprint
