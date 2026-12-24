import IGBlueprint.S78AnnulusData

/-! Node 78.1: the words of `TargetChange`, from the other group (`proposals/w1-decorlaw-root/DL78/CxTargetW.lean`, commit fa09818aa7cb), text, name and name
space unchanged. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] IGBlueprint.curveTopology

/-- **Change of target for the terminal chamber.** `κ < 4` (`p.good`). `A` is a held path (some `A'` is ordered with
it). `D`, `D'` are two records of chambers at the outer edge with the same domain and the same entry (`leave`, hence the
chart, may differ), `w`, `w'` their terminal words. Then the flow lines of the two words, each drawn in its chart and
stopped at the first hit of the outer edge, have one law. -/
def TargetChange : Prop :=
  ∀ p : PairParameters, p.good → ∀ (I : AnnularCut), I.marked → ∀ (A : Curve) (second : Bool),
    (∃ A' : Curve, I.ordered (if second then (A, A') else (A', A))) →
    ∀ D ∈ I.disks A second, ∀ D' ∈ I.disks A second, D.U = D'.U → D.enter = D'.enter →
      (closure D.U ∩ I.oneEdge).Nonempty →
    ∀ w w' : Word, I.terminalWord p second A D w → I.terminalWord p second A D' w' →
      (inChart D.chart (chordal p.q w)).map (fun B => B.through I.oneEdge) =
        (inChart D'.chart (chordal p.q w')).map (fun B => B.through I.oneEdge)

end IGBlueprint.E3
