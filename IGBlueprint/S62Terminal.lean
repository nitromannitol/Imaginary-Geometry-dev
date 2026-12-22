import IGBlueprint.S62TerminalData
import IGBlueprint.RealReadings
import IGBlueprint.Lib.N62_4RootCheck

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 62.4. Probes in the two systems need only have a common
dense subfamily. Each conditional law is tested separately.
Earlier separated intervals need not be legal. -/
theorem n62_4 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ) (A B : Ω → HeldStage)
    (hk : flowing k) (hP : IsProbabilityMeasure P) (ha : heldLaw k P A) (hb : heldLaw k P B) :
    ∀ᵐ x ∂P, ∀ s g m, g ∈ Ioo (-2) (avoid k) → -2 < m →
      terminalWeights (A x) s g m → terminalWeights (B x) s g m →
      (A x).X.life = ⊤ → (B x).X.life = ⊤ →
      ∀ r F G, sharedSector k r s (A x) (B x) F G →
        commonTerminal r (A x) (B x) F G := by
  exact IGBlueprint.Lib.N62_4.terminal_comparison P k A B hk hP ha hb

end IGBlueprint
