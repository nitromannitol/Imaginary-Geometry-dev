import IGBlueprint.S72ConeData
import IGBlueprint.S21Radial
import IGBlueprint.Lib.N72_2Fin
import IGBlueprint.S42First
import IGBlueprint.Lib.N72_0Fin
import IGBlueprint.Lib.N33_2_MarkedSplit
import IGBlueprint.S34Inward
import IGBlueprint.S34Cells
import IGBlueprint.S25Interior
import IGBlueprint.S35Targets
import IGBlueprint.S46Strip
import IGBlueprint.Lib.N72_8FinClosed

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
  exact (Lib.N72_0Fin.n72_0_of_inputs Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1) p hp hr hc T hT z hz

theorem n72_1 (p : ConeProfile) (hp : p.good) (hr : p.a₀ ≤ p.r) :
    AEMeasurable p.banks p.markedLaw ∧
      (∀ T : WalkTests, T.Full (dual p.K) → ∀ᵐ x ∂p.markedLaw, p.Completed T x) ∧
      Conditional p.markedLaw p.banks id p.componentLaw := by
  exact (Lib.N72_8Fin.n72_1_top Lib.N33_2.MarkedSplit n34_2 n34_3 n34_4 n25_6 n35_3 n42_2 n46_1) p hp hr

end IGBlueprint
