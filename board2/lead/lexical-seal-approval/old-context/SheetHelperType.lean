import IGBlueprint.CommonGate

noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N29_1
open IGBlueprint
/-- The plane minus the nonnegative reals. -/
def negSlit : Set ℂ := {w | -w ∈ Complex.slitPlane}

theorem isOpen_negSlit : IsOpen negSlit :=
  Complex.isOpen_slitPlane.preimage continuous_neg

/-- The two windows: the slit plane (index `0`) and its negative (index `1`). -/
def sheetWin (b : Fin 2) : Window :=
  if b = 1 then ⟨negSlit, isOpen_negSlit⟩ else ⟨Complex.slitPlane, Complex.isOpen_slitPlane⟩

/-- The branches of the logarithm on the two windows, shifted by `N` turns. -/
def sheetLog (b : Fin 2) (N : ℤ) (w : ℂ) : ℂ :=
  (if b = 1 then Complex.log (-w) + Real.pi * Complex.I else Complex.log w) +
    (N : ℂ) * (2 * Real.pi * Complex.I)

def sheetAt (b : Fin 2) (N : ℤ) : Sheet := ⟨0, sheetLog b N⟩

example (b : Fin 2) (N : ℤ) : ((sheetAt b N).over (sheetWin b)) = ((sheetAt b N).«over» (sheetWin b)) := rfl
end IGBlueprint.Lib.N29_1
