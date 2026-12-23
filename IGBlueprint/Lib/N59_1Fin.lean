import IGBlueprint.Lib.Stm59_1
import IGBlueprint.Lib.N59_1FinTrk
import IGBlueprint.Lib.N59_1FinInr
import IGBlueprint.Lib.N59_1FinTss
import IGBlueprint.Lib.N59_1FinFlw

/-!
# Node 59.1: incoming bank and genuine direction

`n59_1`: two walks of the same extreme angle which arrive together at a point have the same continuation, and at a real point they arrive from
the same side. The proof puts the four steps `trackStep`, `innerStep`, `turnStep`, `flowStep` into `assembly`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N59_1Fin

/-- **59.1.** -/
theorem n59_1 (K : ℝ) (w : Word) (L : Set Candidate)
    (hK : 4 < K) (hw : w.branching K)
    (hc : L.Countable) (hl : ∀ d ∈ L, d.valid K w) :
    ∀ᵐ g ∂w.field K, ∀ d ∈ L, d.available K w g →
      ∀ e ∈ L, e.available K w g → ∀ s, sameTail K w g d e s :=
  assembly (fun _ h => trackStep h) (fun _ h => innerStep h) (fun _ h => turnStep h) (fun _ h => flowStep h) K w L hK hw hc hl

end IGBlueprint.Lib.N59_1Fin
