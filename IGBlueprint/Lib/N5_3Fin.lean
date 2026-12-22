import IGBlueprint.Lib.N5_3FinFour

/-!
# Node 5.3: two levels of the same boundary field (IG.tex 2057-2160)

`n5_3_of` is the frozen statement `IGBlueprint.n5_3` with the two cited theorems as hypotheses, in
their exact form: `YuStatement` is `IGBlueprint.External.Yu.prop_2_1` (used for `κ < 4` only) and
`LevelStatement` is `IGBlueprint.External.WangWuLevel.two_level_lines` (used for `κ = 4` only).
`n5_3_of_pair` needs of Yu's proposition only `PairStatement`, the case of zero powers.
The cited theorems give the law of the pair of curves; everything about the field is proved here.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint

/-- **Node 5.3**, from the exchange identity for the pair of curves (`κ < 4`) and the level line
theorem (`κ = 4`). -/
theorem n5_3_of_pair (hY : PairStatement) (hW : LevelStatement)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k d : ℝ) (hk : ordinary k) (hd : 0 < d) (wL wR : Word)
    (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR)
    (h4 : k = 4 → Raywise wL ∧ Raywise wR)
    (h : Ω → HField) (L R : Ω → Curve) (hl : PathOf k wL P h L)
    (hr : PathOf k wR P (fun ω => shift (h ω) (-d)) R) :
    Conditional P L (fun ω => (R ω, shift (h ω) (-d))) (ReadsSecond k .right wR (d / lam k - 2)) ∧
    Conditional P R (fun ω => (L ω, h ω)) (ReadsSecond k .left wL (d / lam k - 2)) := by
  obtain ⟨J, hJ⟩ : ∃ J, PairLaw k wL wR .right (d / lam k - 2) J := by
    rcases hk.2.lt_or_eq with h1 | rfl
    · exact exists_pair_flowing hY ⟨hk.1, h1⟩ hd hL hR hw
    · exact exists_pair_four hW hd hL hR hw (h4 rfl).1 (h4 rfl).2
  exact core hk hd hL hR hw hJ hl hr

/-- **Node 5.3**, from the two cited theorems on pairs of curves. -/
theorem n5_3_of (hY : YuStatement) (hW : LevelStatement)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k d : ℝ) (hk : ordinary k) (hd : 0 < d) (wL wR : Word)
    (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR)
    (h4 : k = 4 → Raywise wL ∧ Raywise wR)
    (h : Ω → HField) (L R : Ω → Curve) (hl : PathOf k wL P h L)
    (hr : PathOf k wR P (fun ω => shift (h ω) (-d)) R) :
    Conditional P L (fun ω => (R ω, shift (h ω) (-d))) (ReadsSecond k .right wR (d / lam k - 2)) ∧
    Conditional P R (fun ω => (L ω, h ω)) (ReadsSecond k .left wL (d / lam k - 2)) :=
  n5_3_of_pair (pair_of_yu hY) hW P hP k d hk hd wL wR hL hR hw h4 h L R hl hr

end IGBlueprint.Lib.N5_3Fin
