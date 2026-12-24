import DL78.CxTargetW

/-! The bridge from group L's `terminal_law` (`N78_MtoFin.lean`, team branch 6816a705) to `TargetChange`. By w1.

The hypothesis `h` is the statement of `terminal_law`, with `HeldPath I A second` written out. So where group L's module
is imported, `targetChange_of_terminalLaw terminal_law : TargetChange`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] IGBlueprint.curveTopology

theorem targetChange_of_terminalLaw
    (h : ∀ (p : PairParameters), p.good → ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool),
      (∃ A' : Curve, I.ordered (if second then (A, A') else (A', A))) →
      ∀ (D D' : Chamber), D ∈ I.disks A second → D' ∈ I.disks A second →
      (closure D.U ∩ I.oneEdge).Nonempty → (closure D'.U ∩ I.oneEdge).Nonempty → ∀ (w w' : Word),
      I.terminalWord p second A D w → I.terminalWord p second A D' w' →
      (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge)
        = (inChart D'.chart (chordal p.q w')).map (fun B => B.through I.oneEdge)) :
    TargetChange := by
  intro p hp I hI A second hA D hD D' hD' hU _ e w w' hw hw'
  exact h p hp I hI A second hA D D' hD hD' e (hU ▸ e) w w' hw hw'

end IGBlueprint.E3
