import IGBlueprint.Lib.N78_1FinWrdB
import IGBlueprint.Lib.N78_2Support

/-! The law of the moving line in ONE cut domain. By w1; a piece of `cross_land` (CrossLand-w1.lean).

Nothing here is conditioned and there is no field model: a cut `I`, a held crossing `A`, the chambers `I.disks A (!j)`
and the clauses `FlowPart` (N78_1FinWrd) for a law `ν` of the moving line: independent fields in the chambers which miss
the far edge, with the moving piece as flow line; in the last chamber the chordal flow line after the entrance.
The disks are those of main (a156514c): a chamber lies in the gap and, if it does not leave through the far edge, its
entrance is before its exit. With the older `disks` the independence clause is false. -/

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

/-- Piece (law of the moving line in one cut domain). No conditioning and no field model: in the chambers of a good cut
with a held crossing there is a law of the moving line as in `FlowPart`, and it can be chosen measurably in `(I, A)`.
`σ` is any finite measure on the data. A cut of `CutHeld` for which there is no such law: tell w1. -/
theorem flow_kernel (hp : p.good) (j : Bool) (σ : Measure (AnnularCut × Curve)) [IsFiniteMeasure σ] :
    ∃ κ : AnnularCut × Curve → Measure Curve,
      (∀ w, IsProbabilityMeasure (κ w)) ∧ AEMeasurable κ σ ∧
        ∀ᵐ w ∂σ, CutHeld p j w → FlowPart w.1 p w.2 (!j) (κ w) := by
  sorry

/-- Piece (measurability). The restriction of a measurable law to the landing event is measurable in the data. It is
enough that `{(w, B) | B.finish ∈ w.1.receive (!j)}` is measurable on marked cuts. `σ` charges only marked cuts: on an
unmarked cut `edgeAngle` rests on an arbitrary choice. -/
theorem lands_measurable (j : Bool) (κ : AnnularCut × Curve → Measure Curve) (hκ : ∀ w, IsProbabilityMeasure (κ w))
    (σ : Measure (AnnularCut × Curve)) [IsFiniteMeasure σ] (hm : AEMeasurable κ σ)
    (h : ∀ᵐ w ∂σ, w.1.marked) :
    AEMeasurable (fun w => (κ w).restrict {B : Curve | B.finish ∈ w.1.receive (!j)}) σ := by
  sorry

#print axioms flow_kernel

end IGBlueprint.E3
