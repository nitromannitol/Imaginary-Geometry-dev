import IGBlueprint.S30AccessData
import IGBlueprint.Lib.N30_2AroundBase

/-!
# The window seen from a seed has proper data (hypothesis H1 of report 022)

For a bounded background `b`, the translated window `around b.U z` with the translated harmonic
mean `m (· + z) + c` satisfies `properData`. Admissibility of test measures (`ZBAdmissible`) is
invariant under translation: a test, its energy and its pairing translate together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N30_2Around

open IGBlueprint QuantumZipper

/-- **H1 for a survey**: the hypothesis `hprop` of cards 022, 06 and 075 holds. -/
theorem hprop_of_samples {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (d : Survey n)
    {P : Measure Ω} {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} (hf : d.samples P h γ) :
    d.b.U ≠ ⊤ → ∀ l, properData (around d.b.U (d.z l))
      (fun w => d.b.m (w + d.z l) + d.θ l * d.p.σ) := by
  intro hU l
  obtain ⟨-, -, -, ⟨hfits, -, -, hsam, -⟩⟩ := hf
  obtain ⟨hval, hconn, -⟩ := hfits
  rcases hval with ⟨hG, -, hm, -⟩ | ⟨hU', -⟩
  · exact properData_around _ hG hU hconn hm (hsam l).1
  · exact absurd hU' hU

end IGBlueprint.Lib.N30_2Around
