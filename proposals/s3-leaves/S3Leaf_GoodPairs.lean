import IGBlueprint.Lib.N78_CcdFinRd
import IGBlueprint.Lib.N78_MhgAna
import IGBlueprint.Lib.N80_5FinJnMkn4
import IGBlueprint.Lib.N15_3Up

/-! Node 78.1, the held mean: the good pairs form a null measurable set. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3.S3Leaf.Null

/-- The good pairs are measurable for every measure (they need not be Borel). -/
theorem goodPairs_nullMeasurable (ν : Measure (AnnularCut × DirectedPair)) [SFinite ν] :
    NullMeasurableSet {w : AnnularCut × DirectedPair | w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧
      pole ∉ w.2.2.trace} ν := by
  have h1 : IGBlueprint.Lib.N77_1Fin.Ana fun w : AnnularCut × DirectedPair => w.1.marked :=
    (IGBlueprint.Lib.N78_CcdFin.marked_ana IGBlueprint.Piece.rayAnalytic).comp measurable_fst
  have h2 : IGBlueprint.Lib.N77_1Fin.Ana fun w : AnnularCut × DirectedPair => 0 < w.1.modulus ∧ w.1.ordered w.2 :=
    ((IGBlueprint.Lib.N78_Mhg.ord_ana true).comp
      (f := fun w : AnnularCut × DirectedPair => ((w.1, w.2.1), w.2.2))
      ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)).congr fun _ => Iff.rfl
  have hp : MeasurableSet {c : Curve | pole ∈ c.trace} := IGBlueprint.Lib.N15_3.measurableSet_mem_trace' pole
  have h3 : IGBlueprint.Lib.N77_1Fin.Ana fun w : AnnularCut × DirectedPair => pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace :=
    .of_meas (measurableSet_setOfPred.1
      ((hp.compl.preimage measurable_snd.fst).inter (hp.compl.preimage measurable_snd.snd)))
  have h := (h1.and (h2.and h3)).null ν.toFinite
  have e : {w : AnnularCut × DirectedPair | w.1.marked ∧ w.1.ordered w.2 ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace} =
      {w | w.1.marked ∧ (0 < w.1.modulus ∧ w.1.ordered w.2) ∧ pole ∉ w.2.1.trace ∧ pole ∉ w.2.2.trace} := by
    ext w
    exact ⟨fun ⟨a, b, c⟩ => ⟨a, ⟨a.2.2.2.1, b⟩, c⟩, fun ⟨a, b, c⟩ => ⟨a, b.2, c⟩⟩
  rw [e]
  exact h.mono_ac (absolutelyContinuous_toFinite ν)

end IGBlueprint.E3.S3Leaf.Null
