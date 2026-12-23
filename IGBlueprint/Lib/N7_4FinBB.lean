import IGBlueprint.Lib.N7_4FinBA
import IGBlueprint.Lib.N7_4FinO
import IGBlueprint.Lib.N7_4FinAH

/-!
# Node 7.4: the pair of lines after a cut of one of them

`cT F a`: the time at which the stage `a` meets the closed set `F`. `Cl F d a`: this time comes before the
end and the piece up to it misses the ray `d`. `mW`, `mE`: the word of the first line and the launch point of
the second one after a cut of the first line. `yW`, `yE`, `yC`: the same after a cut of the second line, and
the chart. `St`: the data of a pair. `ExtK`: a kernel for the first line given the second.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (aff)

/-- The time at which the stage meets the set `F`. -/
def cT (F : Set Sph) (a : Stage) : ℝ≥0 := N10_6Fin.Tm (N4_6ClosedHit.closedHit F) a

/-- The stage meets `F` before its end, and the piece up to this time misses the ray `d`. -/
def Cl (F : Set Sph) (d : Side) (a : Stage) : Prop :=
  a ∈ N10_6Fin.ES (N4_6ClosedHit.closedHit F) ∧ Disjoint (a.segment (cT F a)).trace d.physicalRay

/-- The launch point of the second line after the first line has run up to the time `T`. -/
def mE (s : Side) (e : ℝ) (a : Stage) (T : ℝ≥0) : ℝ := N7_3Fin.loc s a.toDrive.realDriver T e

/-- The word of the first line after it has run up to the time `T`. -/
def mW (k : ℝ) (w : Word) (a : Stage) (T : ℝ≥0) : Word := can k (a.reword w T)

/-- The launch point of the second line, seen from the first one, after the second line has run up to `T`. -/
def yE (s : Side) (e : ℝ) (b : Stage) (T : ℝ≥0) : ℝ := -N7_3Fin.loc s.opp b.toDrive.realDriver T (-e)

/-- The word of the first line after the second line has run up to `T`. -/
def yW (k : ℝ) (s : Side) (w : Word) (e : ℝ) (b : Stage) (T : ℝ≥0) : Word :=
  wdOf k (fun y => (b.reword (oword k s w e) T).heights k y + -hh k s) (-yE s e b T)

/-- The chart after the second line has run up to `T`, read from the start of the first line. -/
def yC (s : Side) (e : ℝ) (b : Stage) (T : ℝ≥0) : SphereMap := aff 1 e ∘ b.zipChart T ∘ aff 1 (-yE s e b T)

/-- The data of a pair of lines. -/
structure St (k : ℝ) (s : Side) (w : Word) (e : ℝ) : Prop where
  rdy : w.ready
  can : can k w = w
  low : Low k s w e
  out : (oword k s w e).ready

/-- A kernel for the first line given the second one. -/
def ExtK (k : ℝ) (s : Side) (w : Word) (e : ℝ) (J₂ : Curve → Measure Curve) : Prop :=
  Measurable J₂ ∧ (∀ Y, J₂ Y univ ≤ 1) ∧
    ∀ᵐ Y ∂chordal k (oword k s w e), ∃ a, a.path = Y ∧ a ∈ N8_1Fin.Reg ∧
      (¬ N7_3Fin.Fit s (oword k s w e) a → J₂ Y = 0) ∧
      (N7_3Fin.Fit s (oword k s w e) a → ∃ o, s.sign * o ≤ 0 ∧ rch s a (realPt o) = realPt (-e) ∧
        (wdOf k (hout k s (oword k s w e) a) o).ready ∧
        J₂ Y = ((chordal k (wdOf k (hout k s (oword k s w e) a) o)).restrict (Gd s)).map
          fun m => m.map (aff 1 e ∘ rch s a ∘ aff 1 o))

end IGBlueprint.Lib.N7_4Fin
