import IGBlueprint.Lib.N8_4FarWord
import IGBlueprint.Lib.N7_4CurveTools
import IGBlueprint.Lib.N7_4ShieldGeom
import IGBlueprint.Lib.N5_2L
import IGBlueprint.Lib.N59_2MapSimple
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N6_3OpeningSegment
import IGBlueprint.Lib.N6_3PieceCoupling

/-!
# Node 8.4: a segment followed by the shifted ray is the ray
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal


namespace IGBlueprint.Lib.N8_4

open IGBlueprint IGBlueprint.Lib N7_4

theorem translate_realPt (L x : ℝ) : translate (L : ℂ) (realPt x) = realPt (x + L) := by
  show pt ((x : ℂ) + L) = pt ((x + L : ℝ) : ℂ)
  push_cast
  rfl

theorem translate_pole' (a : ℂ) : translate a pole = pole := rfl

theorem translate_zero (L : ℝ) : translate (L : ℂ) (pt 0) = realPt L := by
  show pt ((0 : ℂ) + L) = pt (L : ℂ)
  rw [zero_add]

theorem segment_trace {L : ℝ} :
    (linePiece 0 L).trace = realPt '' ((fun u : ℝ => u * L) '' Icc (0 : ℝ) 1) := by
  rw [linePiece_eq_ofRaw, N19_2.trace_ofRaw]
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨(u : ℝ) * L, ⟨u, u.2, rfl⟩, ?_⟩
    show realPt ((u : ℝ) * L) = realPt (0 + (u : ℝ) * (L - 0))
    rw [sub_zero, zero_add]
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    show realPt (0 + u * (L - 0)) = realPt (u * L)
    rw [sub_zero, zero_add]

theorem segment_image {L : ℝ} (hL : 0 < L) : (fun u : ℝ => u * L) '' Icc (0 : ℝ) 1 = Icc 0 L := by
  rw [Set.image_mul_right_Icc zero_le_one hL.le, zero_mul, one_mul]

theorem alongRay_right_trace :
    (alongRay .right).trace = realPt '' Ici 0 ∪ {pole} := by
  rw [trace_eq_ends_union_openTrace, alongRay_start, alongRay_finish, alongRay_openTrace]
  have h : Side.right.physicalRay = realPt '' Ioi (0 : ℝ) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, by simpa [Side.ray, Side.sign] using hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, by simpa [Side.ray, Side.sign] using hx, rfl⟩
  rw [h, ← Ioi_insert (a := (0 : ℝ)), image_insert_eq]
  have h0 : realPt 0 = pt 0 := by simp [realPt]
  rw [h0]
  ext z
  simp only [mem_union, mem_singleton_iff, mem_insert_iff]
  tauto

/-- **The ray is the segment to `L` followed by the ray shifted by `L`.** -/
theorem segment_join_shift {L : ℝ} (hL : 0 < L) :
    (linePiece 0 L).join ((alongRay .right).map (translate (L : ℂ))) = alongRay .right := by
  have htc : Continuous (translate (L : ℂ)) := N5_2.continuous_translate _
  set A := linePiece 0 L with hAdef
  set B := (alongRay .right).map (translate (L : ℂ)) with hBdef
  have hA : A.Simple := linePiece_simple hL.ne
  have hB : B.Simple := N59_2.map_simple (alongRay_simple .right) htc
    (N5_2L.translate_injective _)
  have hAfin : A.finish = realPt L := linePiece_finish 0 L
  have hAst : A.start = pt 0 := by
    rw [hAdef, linePiece_start]; simp [realPt]
  have hBst : B.start = realPt L := by
    rw [hBdef, N6_3OpeningSegment.map_start htc, alongRay_start, translate_zero]
  have hBfin : B.finish = pole := by
    rw [hBdef, N6_3PieceCoupling.map_finish _ htc, alongRay_finish, translate_pole']
  have hBtr : B.trace = realPt '' Ici L ∪ {pole} := by
    rw [hBdef, N7_1C.trace_map _ htc, alongRay_right_trace, image_union, image_singleton,
      translate_pole']
    congr 1
    rw [image_image]
    have h1 : (fun x => translate (L : ℂ) (realPt x)) = fun x => realPt (x + L) :=
      funext fun x => translate_realPt L x
    have h2 : (fun x : ℝ => x + L) '' Ici 0 = Ici L := by
      rw [Set.image_add_const_Ici, zero_add]
    rw [h1, ← h2, image_image]
  have hAtr : A.trace = realPt '' Icc 0 L := by
    rw [hAdef, segment_trace, segment_image hL]
  have hinj : Function.Injective realPt := fun a b h => by
    have := OnePoint.coe_injective h
    exact_mod_cast this
  have hdis : A.trace ∩ B.trace = {A.finish} := by
    rw [hAtr, hBtr, hAfin]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩ | h⟩
      · obtain rfl := hinj hxy
        rw [le_antisymm hx.2 hy]
        rfl
      · exact absurd h (OnePoint.coe_ne_infty _)
    · rintro rfl
      exact ⟨⟨L, ⟨hL.le, le_rfl⟩, rfl⟩, Or.inl ⟨L, self_mem_Ici, rfl⟩⟩
  have hj := N7_3Geometry.join_reparam hA hB (by rw [hAfin, hBst]) hdis
  refine eq_of_simple_trace_ends hj.1 (alongRay_simple .right) ?_ ?_ ?_
  · rw [hj.2.1, hAst, alongRay_start]
  · rw [hj.2.2.1, hBfin, alongRay_finish]
  · rw [hj.2.2.2.1, hAtr, hBtr, alongRay_right_trace, ← union_assoc, ← image_union,
      Icc_union_Ici_eq_Ici hL.le]

end IGBlueprint.Lib.N8_4
