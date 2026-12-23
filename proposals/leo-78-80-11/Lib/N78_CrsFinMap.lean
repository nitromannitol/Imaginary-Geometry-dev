import IGBlueprint.Lib.N78_CrsFinUnq
import IGBlueprint.Lib.N78_CcdFinAsm
import IGBlueprint.Lib.N80_5FinJnMkn4
import IGBlueprint.Lib.N56_3FinStrand
import IGBlueprint.Lib.N73_1FinPath
import IGBlueprint.Lib.N80_2FinRoot
import IGBlueprint.Lib.AeFactor

/-!
# 78.1, `crossing_select`: the crossing pair as a Borel function of the cut and the two paths

`exists_cross`: the clauses of the cut and of the crossing pair are a projection of a Borel set (`solves_ana`) with at most one pair over each cut and each
pair of paths (`cross_unique`), so one Borel map reads the crossing pair (`AeFactor.exists_factor`). No law and no decoration enters.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N78_CrsFin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N78_CcdFin (CrsP)
open IGBlueprint.Lib.N77_1Fin (Ana)

attribute [-instance] IGBlueprint.curveTopology

theorem proper_meas : MeasurableSet properCurves := by
  have e : N73_1Fin.carrier False = properCurves := by ext c; simp [N73_1Fin.carrier]
  exact e ▸ N73_1Fin.measurableSet_carrier False

theorem exists_cross : ∃ g : AnnularCut × DirectedPair → DirectedPair, Measurable g ∧
    ∀ (I : AnnularCut) (x B : DirectedPair), x.1 ∈ properCurves → x.2 ∈ properCurves → I.marked → I.separated → I.stubMark →
      CrsP I x B → B = g (I, x) := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace AnnularCut := Root802.cut_standard
  have : Nonempty DirectedPair := ⟨(default, default)⟩
  obtain ⟨Y, i1, i2, R, hR, hP⟩ := N78_CcdFin.solves_ana (Ω := (AnnularCut × DirectedPair) × DirectedPair)
    (N78_CcdFin.marked_ana Piece.rayAnalytic) (I := fun v => v.1.1) (x := fun v => v.1.2) (B := fun v => v.2)
    measurable_fst.fst measurable_fst.snd measurable_snd
  set E : Set (((AnnularCut × DirectedPair) × DirectedPair) × Y) :=
    {q | R q} ∩ {q | q.1.1.2.1 ∈ properCurves ∧ q.1.1.2.2 ∈ properCurves} with hE
  have hEm : MeasurableSet E := (measurableSet_setOfPred.2 hR).inter
    ((measurable_fst.fst.snd.fst proper_meas).inter (measurable_fst.fst.snd.snd proper_meas))
  classical
  let ψ : AnnularCut × DirectedPair → DirectedPair := fun z => Classical.epsilon (CrsP z.1 z.2)
  obtain ⟨g, hg, h⟩ := AeFactor.exists_factor (π := fun q : ((AnnularCut × DirectedPair) × DirectedPair) × Y => q.1.1) measurable_fst.fst
    (φ := fun q => q.1.2) measurable_fst.snd hEm (ψ := ψ) (fun q hq => by
      obtain ⟨h1, h2, h3, h4⟩ := (hP q.1).2 ⟨q.2, hq.1⟩
      exact cross_unique hq.2.1 hq.2.2 h1 h2 h3 (Classical.epsilon_spec (p := CrsP q.1.1.1 q.1.1.2) ⟨_, h4⟩) h4)
  refine ⟨g, hg, fun I x B hx1 hx2 h1 h2 h3 h4 => ?_⟩
  obtain ⟨y, hy⟩ := (hP ((I, x), B)).1 ⟨h1, h2, h3, h4⟩
  exact h (((I, x), B), y) ⟨hy, hx1, hx2⟩

end IGBlueprint.Lib.N78_CrsFin
