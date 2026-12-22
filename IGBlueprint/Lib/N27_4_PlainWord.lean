import IGBlueprint.Lib.N27_4_SlotDefs

/-! A plain word at a thin launch matches the bare word (Node 27.4, card 173). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem thin_match {N : Nest} (hN : N.valid) {r k : ℝ} {Y : Launch}
    (hy : ThinLaunch N r Y) {w : Word} (hw : PlainWord k r w) :
    let B := Launch.mk w Y.embed Y.arg
    B.valid N ∧ Y.matchesOn N k B := by
  intro B
  obtain ⟨⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩, w1, w2, w3⟩ := hy
  refine ⟨⟨hw.1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩, fun x hx => ?_⟩
  have hu := w2 x ⟨hx.1.le, hx.2.le⟩
  have hin : points N.outer.inside ⊆ H := fun z hz => N37_3.inside_le_hWin hN.2.2.1 hz
  have hlim := (w3 x hx).mono_left (nhdsWithin_mono _ hin)
  have hzero : ∀ v : Word, (0 : ℝ) ∈ v.marks := fun v => mem_insert _ _
  have hbare : ∀ u : ℝ, u ≠ 0 → u ∉ Word.bare.marks := by
    rintro u h0 (h | ⟨i, -⟩ | ⟨i, -⟩)
    · exact h0 h
    · exact i.elim0
    · exact i.elim0
  have hbh : ∀ u : ℝ, Word.bare.heights k u = if u < 0 then -lam k else lam k := by
    intro u
    haveI : IsEmpty (Fin Word.bare.left.length) := inferInstanceAs (IsEmpty (Fin 0))
    haveI : IsEmpty (Fin Word.bare.right.length) := inferInstanceAs (IsEmpty (Fin 0))
    by_cases h : u < 0 <;> simp [Word.heights, InteractingSLE.forceBoundaryData, h, lam] <;> rfl
  refine ⟨?_, ⟨0, hlim, hlim⟩, fun hnm => ?_⟩
  · rw [w1]
    change Y.wall x ∈ Word.bare.marks ↔ Y.wall x ∈ w.marks
    by_cases h0 : Y.wall x = 0
    · rw [h0]
      exact iff_of_true (hzero _) (hzero _)
    · exact iff_of_false (hbare _ h0) (hw.2 _ hu h0).1
  · rw [w1] at hnm ⊢
    change Word.bare.heights k (Y.wall x) = w.heights k (Y.wall x)
    have h0 : Y.wall x ≠ 0 := fun h => hnm (by rw [h]; exact hzero _)
    rw [hbh, (hw.2 _ hu h0).2]

end IGBlueprint.Lib.N27_4
