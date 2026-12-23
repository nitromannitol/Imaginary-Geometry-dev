import IGBlueprint.Lib.N5_3Fin
import IGBlueprint.Lib.ExtYuFull
import IGBlueprint.Lib.ExtWangWuLevelTwo

/-! # Node 5.3 with the literature inputs of Yu and Wang-Wu proved -/

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint

theorem yuStatement : YuStatement := @ExtYu.prop_2_1
theorem levelStatement : LevelStatement := @ExtWangWuLevel.two_level_lines

/-- Node 5.3. -/
theorem n5_3 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (k d : ℝ) (hk : ordinary k) (hd : 0 < d) (wL wR : Word)
    (hL : wL.legal) (hR : wR.legal) (hw : DiffBy k d wL wR)
    (h4 : k = 4 → Raywise wL ∧ Raywise wR)
    (h : Ω → HField) (L R : Ω → Curve) (hl : PathOf k wL P h L)
    (hr : PathOf k wR P (fun ω => shift (h ω) (-d)) R) :
    Conditional P L (fun ω => (R ω, shift (h ω) (-d))) (ReadsSecond k .right wR (d / lam k - 2)) ∧
    Conditional P R (fun ω => (L ω, h ω)) (ReadsSecond k .left wL (d / lam k - 2)) :=
  n5_3_of yuStatement levelStatement P hP k d hk hd wL wR hL hR hw h4 h L R hl hr

end IGBlueprint.Lib.N5_3Fin
