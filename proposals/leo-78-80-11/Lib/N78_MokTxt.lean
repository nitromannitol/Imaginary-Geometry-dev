import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N78_2Support
import IGBlueprint.Lib.N77_1FinMixAna

/-!
# Node 78.1, one cut: the parts of `flow_kernel`

`CutHeld`: in the words of the statement. `Joined I p A s ν`: the law `ν` of a line which consists of independent chordal pieces in the complete
chambers of the held line `A` and of a last piece up to the far edge. `FlowPart` with fields follows from it (`FieldStep`, proved in `N78_MokFld`).

* `JoinStep`: such a law exists for every held line of a crossing pair (gluing of the pieces along the given partner).
* `CodeStep`: the relation `Joined` is a projection of a Borel set, in the cut, the held line and the law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Piece

attribute [-instance] IGBlueprint.curveTopology

variable (p : PairParameters)

/-- What is known of the cut data and the held crossing `w` (held colour `j`): the cut is good, `w.2` is one of a
crossing pair, and there is a chamber which reaches the far edge. -/
def CutHeld (j : Bool) (w : AnnularCut × Curve) : Prop :=
  w.1.marked ∧ w.1.separated ∧ w.1.outer.matched p ∧ (∃ B : DirectedPair, w.1.crossing B ∧ pr B j = w.2) ∧
    ∃ D ∈ w.1.disks w.2 (!j), (closure D.U ∩ w.1.oneEdge).Nonempty

end IGBlueprint.E3

namespace IGBlueprint.Lib.N78_Mok
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib
open IGBlueprint.Lib.N77_1Fin (Ana)

attribute [-instance] IGBlueprint.curveTopology

/-- The complete chambers: those which do not reach the far edge. -/
def full (I : AnnularCut) (A : Curve) (s : Bool) : Set Chamber := {D ∈ I.disks A s | Disjoint (closure D.U) I.oneEdge}

/-- **The line made of independent pieces.** In each complete chamber the piece is the chordal line of the word of the chamber, the pieces are
independent of each other and of the rest of the line behind the entrance of a chamber `D₀` which reaches the far edge; the rest is the chordal line of
a terminal word of `D₀` up to the edge; the chambers are passed one after the other, and with `A` the line is an ordered pair. -/
def Joined (I : AnnularCut) (p : PairParameters) (A : Curve) (s : Bool) (ν : Measure Curve) : Prop :=
  (∀ D ∈ full I A s, (I.word p s A D).ordered ∧ HasLawOn ν D.piece (inChart D.chart (chordal p.q (I.word p s A D)))) ∧
  iIndepFun (fun (D : full I A s) (B : Curve) => D.val.piece B) ν ∧
  (∃ D₀ ∈ I.disks A s, (closure D₀.U ∩ I.oneEdge).Nonempty ∧ ∃ w : Word, I.terminalWord p s A D₀ w ∧
    IndepFun (fun (B : Curve) (D : full I A s) => D.val.piece B) (fun B => B.after (B.through {D₀.enter})) ν ∧
    Given ν (fun B => B.through {D₀.enter}) (fun B => B.after (B.through {D₀.enter}))
      (fun _ => (inChart D₀.chart (chordal p.q w)).map (fun B => B.through I.oneEdge))) ∧
  (∀ᵐ B ∂ν, ∀ D ∈ full I A s, ∀ C ∈ full I A s, D ≠ C → D.prior C B ∨ C.prior D B) ∧
  ∀ᵐ B ∂ν, I.ordered (if s then (A, B) else (B, A))

/-- **Open.** The pieces can be glued to one line. -/
def JoinStep : Prop := ∀ (p : PairParameters), p.good → ∀ (j : Bool) (w : AnnularCut × Curve), E3.CutHeld p j w →
  ∃ ν : Measure Curve, IsProbabilityMeasure ν ∧ Joined w.1 p w.2 (!j) ν

/-- **Open.** On the cuts and held lines in question, the relation `Joined` is a projection of a Borel set. -/
def CodeStep : Prop := ∀ (p : PairParameters), p.good → ∀ j : Bool, ∃ Q : (AnnularCut × Curve) × ProbabilityMeasure Curve → Prop, Ana Q ∧
  ∀ (w : AnnularCut × Curve), E3.CutHeld p j w → ∀ ν : ProbabilityMeasure Curve, Q (w, ν) ↔ Joined w.1 p w.2 (!j) ν

/-- The fields of the pieces can be read from the line. -/
def FieldStep : Prop := ∀ (p : PairParameters), p.good → ∀ (j : Bool) (w : AnnularCut × Curve), E3.CutHeld p j w →
  ∀ ν : Measure Curve, IsProbabilityMeasure ν → Joined w.1 p w.2 (!j) ν → E3.FlowPart w.1 p w.2 (!j) ν

end IGBlueprint.Lib.N78_Mok
