import IGBlueprint.Lib.Stm48_1
import IGBlueprint.S48BlockData
import IGBlueprint.Lib.N36_2FinDefs
import IGBlueprint.Lib.N48_1FinReal

/-!
# Node 48.1: definitions, the statement, and the steps

`Filled K G` lists them.

`Dev48_1`: the statement.

Steps: `RealStep` (the real law), `BlockStep` (the block in a disk of the past), `GivenStep` (its conditional law), `CleanStep` (clean disks).
The second and the third are on the space of the plane fields.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N48_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin (wls Open34_4)

/-- The properties of the filling which are used. -/
def Filled (K : ℝ) (G : HGraph) : Prop := Measurable G ∧ Recovers (Word.bare.field K) G id ∧ continuedOrder K G

/-- The first clause of `lowerLaw` for the filling `G`. -/
def blockG {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (G : HGraph) (P : Measure Ω) (z : ℂ) (Z : Ω → Walls) (h : Ω → PlaneField)
    (c : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, ∀ l : Lens, l.atWalls (dual K) (Z x) .left → l.scaled →
    l.orderedBlock z ((c x).outward z .left) ∧
      l.lowerBlock z (c x) = pairG K G (l.lowerField (dual K) z (h x))

/-- The second clause of `lowerLaw` for the filling `G`. -/
def givenG {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (G : HGraph) (P : Measure Ω) (z : ℂ) (Z : Ω → Walls) (h : Ω → PlaneField)
    (c : Ω → Contour) : Prop :=
  ∀ w : ℂ, let Q := P.restrict {x | w ∈ points ((c x).openSide z .left)}
            let l := fun x => diskAt (dual K) (Z x) .left (w-z)
            Recovers Q Z (fun x => (l x).chartCode) ∧
            Given Q (fun x => (Z x,(c x).side z .right,offDisk (l x) z (h x)))
              (fun x => ((l x).lowerField (dual K) z (h x),(l x).lowerBlock z (c x)))
              (fun _ => ((criticalPair K).field K).map fun g => (g,pairG K G g))

/-- The third clause of `lowerLaw`. -/
def cleanG {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (P : Measure Ω) (z : ℂ) (Z : Ω → Walls) (c : Ω → Contour) : Prop :=
  ∃ w : ℂ, 0 < P {x | w ∈ points ((c x).openSide z .left) ∧
    (diskAt (dual K) (Z x) .left (w-z)).cleanLower (dual K) z (Z x)}

/-- `lowerLaw` for the filling `G`. -/
def lowerG {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (G : HGraph) (P : Measure Ω) (z : ℂ) (Z : Ω → Walls) (h : Ω → PlaneField)
    (c : Ω → Contour) : Prop := blockG K G P z Z h c ∧ givenG K G P z Z h c ∧ cleanG K P z Z c

/-- 48.1 for the filling `G K`. -/
def For48_1 (G : ℝ → HGraph) : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (P : Measure Ω)
    (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray), narrow K → IsProbabilityMeasure P →
    ordinarySample P (.plane (period (dual K))) (dual K) z (π/2) h L →
    ordinarySample P (.plane (period (dual K))) (dual K) z (-π/2) h R →
    realG K (G K) ∧ lowerG K (G K) P z (wallData L R) (wallSection (dual K) L h) (ordinaryContour (dual K) ∘ h)

/-- **48.1 in the text.** -/
def Dev48_1 : Prop := For48_1 N36_2Fin.plainFill

/-- The frozen text is the case of the frozen filling. -/
theorem frozen_eq (H : For48_1 IGBlueprint.plainFill) : IGBlueprint.Lib.Stm.n48_1 := H

/-! ### The steps -/

/-- The real law of the reversed graph. -/
def RealStep : Prop := ∀ K G, narrow K → Filled K G → realG K G

/-- **The block in each disk of the past.** -/
def BlockStep : Prop := Open34_4 → ∀ K G, narrow K → Filled K G → ∀ z L R, N36_2Fin.Two (dual K) z L R →
  blockG K G (plaw (sd (dual K))) z (wallData L R) (wallSection (dual K) L id) (ctr (dual K))

/-- **The conditional law of the block.** -/
def GivenStep : Prop := Open34_4 → ∀ K G, narrow K → Filled K G → ∀ z L R, N36_2Fin.Two (dual K) z L R →
  givenG K G (plaw (sd (dual K))) z (wallData L R) (wallSection (dual K) L id) (ctr (dual K))

/-- **Clean disks occur.** -/
def CleanStep : Prop := Open34_4 → ∀ {Ω : Type} [MeasurableSpace Ω] (K : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField)
  (L R : Ω → Ray), narrow K → IsProbabilityMeasure P →
    ordinarySample P (.plane (period (dual K))) (dual K) z (π/2) h L →
    ordinarySample P (.plane (period (dual K))) (dual K) z (-π/2) h R →
    cleanG K P z (wallData L R) (ordinaryContour (dual K) ∘ h)

theorem realStep : RealStep := fun K _ hK hG => real_of (by have := hK.1; linarith) hG.1 hG.2.1

end IGBlueprint.Lib.N48_1Fin
