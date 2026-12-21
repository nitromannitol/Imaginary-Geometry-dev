import IGBlueprint.Lib.N4_5ClosingMean

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5CompletedClosing

open IGBlueprint IGBlueprint.Lib.N4_5ZE IGBlueprint.Lib.N4_5ZQ
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5J
open IGBlueprint.Lib.N4_5ClosingMean

/-- The closing time of a geometrically good pocket equals the censored swallowing time at every point
of that pocket. -/
theorem closing_eq_good {k : ℝ} {w : Word} {a : Stage} {p : Pocket}
    (ha : a.generated) (hs : N2_8.SimpleStage a) (hp : p.ofChord a.path) (hgood : N4_5ZF.Good a p) (hF : N4_5ZL.Frozen k w a p) {z : ℂ}
    (hz : z ∈ points p.dom) : closing a z = closeTime a p := by
  have hH : z ∈ QuantumZipper.H := (pocket_sub_offTr hp hz).1
  have hs₁ : closeTime a p ≤ QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z := by
    refine ENNReal.le_of_forall_nnreal_lt fun t ht => ?_
    have hd := N4_5ZM.disjoint_hull hp hF ht
    have hn : z ∉ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal) (t : ℝ) :=
      fun h => Set.disjoint_left.1 hd hz h
    have hi : ENNReal.ofReal (t : ℝ) < QuantumZipper.swallowTime (fun s : ℝ => a.W s.toNNReal) z :=
      lt_of_not_ge fun h => hn ⟨hH, h⟩
    rw [ENNReal.ofReal_coe_nnreal] at hi
    exact hi.le
  refine le_antisymm ?_ (le_min hF.1 hs₁)
  rcases hF.1.eq_or_lt with he | he
  · exact (min_le_left _ _).trans_eq he.symm
  · have h := (pocket_sub_hull ha hs hp hgood he hz).2
    rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (ne_top_of_lt he)] at h
    exact (min_le_right _ _).trans h

end IGBlueprint.Lib.N4_5CompletedClosing

#print axioms IGBlueprint.Lib.N4_5CompletedClosing.closing_eq_good
