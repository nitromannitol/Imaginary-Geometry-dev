import IGBlueprint.Lib.N69Join
import IGBlueprint.Lib.N69_2FinGstEnd
import IGBlueprint.Lib.N69_2FinPgmTop
import IGBlueprint.Lib.N69_2FinSgmMai

/-!
# Nodes 69.2, 69.3, 69.4 and 70.1

The step `BankStep` from its three parts (`seamGerm`, `portGerm`, `goStep`), and the four nodes with the text of `S69Copies.lean` and
`S70Range.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N69Top

open IGBlueprint

/-- One step of the bank along the copies. -/
theorem bankStep : N69_2Fin.BankStep :=
  N69_2Fin.bankStep N69Join.inps (N69_2Fin.seamGerm N69Join.inps)
    (N69_2Fin.portGerm N69Join.inps (N69_3Fin.rule62_6_of N69Join.goal62_6) n42_2)

/-- **69.2.** -/
theorem n69_2 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ J : SlitJourney, J.ofAccess K w u g :=
  N69Join.n69_2 bankStep K w u hK hw hu

/-- **69.3.** -/
theorem n69_3 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.gates D K w u g W :=
  N69Join.n69_3 bankStep D K w u hK hw hu hD

/-- **69.4.** -/
theorem n69_4 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W :=
  N69Join.n69_4 bankStep D K w u hK hw hu hD

/-- **70.1.** -/
theorem n70_1 (D : HitBook) (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) (hD : D.forProfile w u) :
    ∀ᵐ g ∂w.field K, lowerFirstGenuine K w u g →
      ∃ (J : SlitJourney) (W : HitProgram → Curve), J.realized D K w u g W ∧
        (∀ s, J.assemble D K u g W (HitProgram.extreme s) = geometricBanks K w u g s) ∧
        ∀ p ∈ lowList D, J.assemble D K u g W p = W p :=
  N69Join.n70_1 bankStep D K w u hK hw hu hD

end IGBlueprint.Lib.N69Top
