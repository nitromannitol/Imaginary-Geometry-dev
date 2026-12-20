import IGBlueprint.Lib.N29_4UniformMean

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- A deterministic containing radius for all the current marks of a fixed
word, given a containing radius for the physical hull. -/
def wordRadius (w : Word) (R : ℝ) : ℝ :=
  6*R+(∑ i : Fin (w.atSide .left).length, |((w.atSide .left).get i).1|)+
    (∑ i : Fin (w.atSide .right).length, |((w.atSide .right).get i).1|)

theorem wordRadius_ge (w : Word) (R : ℝ) : 6*R ≤ wordRadius w R := by
  unfold wordRadius
  have h1 : 0 ≤ ∑ i : Fin (w.atSide .left).length, |((w.atSide .left).get i).1| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ i : Fin (w.atSide .right).length, |((w.atSide .right).get i).1| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem wordRadius_mark {a : HalfPath} (ha : a.valid) (t : ℝ≥0) {w : Word} (hw : w.legal)
    {R : ℝ} (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    (htrack : a.track t ⊆ closedBall (0 : ℂ) R) (s : Side) (i : Fin (w.atSide s).length) :
    |a.mark s ((w.atSide s).get i).1 t| ≤ wordRadius w R := by
  have hx : 0 ≤ s.sign*((w.atSide s).get i).1 := by
    cases s
    · simpa [Word.atSide,Side.select,Side.sign,Word.xL] using hw.1.2.1 i
    · simpa [Word.atSide,Side.select,Side.sign,Word.xR] using hw.1.2.2.2 i
  have h := mark_bound ha t hR hK htrack hx
  apply h.trans
  unfold wordRadius
  have hi : |((w.atSide s).get i).1| ≤ ∑ j : Fin (w.atSide s).length, |((w.atSide s).get j).1| :=
    Finset.single_le_sum (f := fun j : Fin (w.atSide s).length => |((w.atSide s).get j).1|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  cases s
  · have h2 : 0 ≤ ∑ j : Fin (w.atSide .right).length, |((w.atSide .right).get j).1| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have h2 : 0 ≤ ∑ j : Fin (w.atSide .left).length, |((w.atSide .left).get j).1| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith

theorem wordRadius_driver {a : HalfPath} (ha : a.valid) (t : ℝ≥0) (w : Word)
    {R : ℝ} (hR : 0 < R) (hK : fillH (a.track t) ⊆ closedBall (0 : ℂ) R)
    (htrack : a.track t ⊆ closedBall (0 : ℂ) R) {W : ℝ}
    (hW : W ∈ Icc (a.edge .left t) (a.edge .right t)) :
    |W| ≤ wordRadius w R := by
  have h1 := abs_le.1 (edge_bound ha t hR hK htrack .left)
  have h2 := abs_le.1 (edge_bound ha t hR hK htrack .right)
  exact (abs_le.2 ⟨h1.1.trans hW.1,hW.2.trans h2.2⟩).trans (wordRadius_ge w R)

end IGBlueprint.Lib.N29_4
