import IGBlueprint.S72ConeData
import IGBlueprint.S21Radial
import IGBlueprint.Lib.N72_2Fin
import IGBlueprint.S42First

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- Existence, the full-fusion threshold and local comparison
up to the fusion cut. The compared fields pass any test which is
fixed before the sample. -/
theorem n72_2 (p : ConeProfile) (hp : p.good) (hc : -2 < p.c)
    (T : ChordTests) (hT : FullChord p.K T) (z : ℕ → ℂ) (hz : denseList hWin z) :
    ∀ᵐ x ∂p.markedLaw, p.Before T z x := by
  exact (Lib.N72_2Fin.n72_2_of n42_2) p hp hc T hT z hz

/-- Stabilization of the genuine preterminal bank portions
and simultaneous identification at the negative end. -/
theorem n72_0 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r)
    (hc : avoid p.K ≤ p.c) (T : ChordTests) (hT : FullChord p.K T)
    (z : ℕ → ℂ) (hz : denseList hWin z) :
    ∀ᵐ x ∂p.markedLaw,
      p.shape x (p.banks x) ∧ p.Germs x (p.banks x) ∧ p.Late T z x (p.banks x) := by
  sorry

theorem n72_1 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    AEMeasurable p.banks p.markedLaw ∧
      (∀ T : WalkTests, T.Full (dual p.K) → ∀ᵐ x ∂p.markedLaw, p.Completed T x) ∧
      Conditional p.markedLaw p.banks id p.componentLaw := by
  sorry

end IGBlueprint
