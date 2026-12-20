import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.Lib.N3_2Orders

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- The constant two-ray normalization of a gap, in the second path's field. -/
def gapWord (s : Side) (b : ℝ) : Word :=
  s.select (Word.adjacent b (-2)) (Word.adjacent (-2) b)

theorem gapWord_ordered (s : Side) (b : ℝ) : (gapWord s b).ordered := by
  cases s <;> exact N3_2.ordered_adj _ _

private theorem gapWord_marks (s : Side) (b : ℝ) : (gapWord s b).marks ⊆ ({0} : Set ℝ) := by
  cases s <;> simp [gapWord,Side.select,Word.marks,InteractingSLE.forceJumpSet,Word.adjacent,Word.xL,Word.xR]

/-- The boundary law in a non-genuine subdivision is the constant two-ray
gap field; the force marks outside that base do not enter the mean. -/
theorem gap_field_law {k b : ℝ} {c y : Curve} {p q : Pocket} {v u : Word}
    (hu : u.legal) (hread : p.readsWord v u b)
    (hq : q.ofChord (p.branch y)) (hs : q.side = p.side.opp)
    {P : Measure HField} [IsProbabilityMeasure P] (hP : PocketFields k u (p.branch y) P) :
    HasLawOn P (q.inPocket k) ((gapWord q.side b).field k) := by
  have hG := hP.1 q ⟨hq,Or.inr (Or.inl hu)⟩
  have hm := N4_1.mean_spec' k (gapWord q.side b)
  have hS : (gapWord q.side b).marks ⊆ q.changes u := (gapWord_marks _ _).trans
    (by intro x hx; rw [mem_singleton_iff.1 hx]; exact mem_insert _ _)
  have he : EqOn ((gapWord q.side b).heights k) (q.pocketHeights u k) (q.changes u)ᶜ := by
    intro x hx
    have hxn : x ≠ 0 := fun h => hx (h ▸ mem_insert _ _)
    have hgapmark (s : Side) : ∀ i, (gapWord s b).xL i ≠ x := by
      intro i hi
      exact hxn (mem_singleton_iff.1 (gapWord_marks s b (Or.inr (Or.inl ⟨i,hi⟩))))
    have hbase (hx' : x ∈ q.side.ray) : q.atReal x ∈ q.side.ray := (N4_5ZE.base_pt hq hx').2
    have hm' (hx' : x ∈ q.side.ray) : q.atReal x ∉ u.marks :=
      fun h => hx (mem_insert_of_mem _ ⟨hx',h⟩)
    unfold Pocket.pocketHeights
    by_cases hx' : x ∈ q.side.ray
    · rw [if_pos hx']
      have hy := hbase hx'
      cases hside : q.side
      · have hneg : x < 0 := by simpa [hside,Side.ray,Side.sign] using hx'
        have hyneg : q.atReal x < 0 := by simpa [hside,Side.ray,Side.sign] using hy
        rw [heights_left (gapWord_ordered .left b) k hneg (hgapmark .left),
          heights_left hu.1 k hyneg (fun i h => hm' hx' (Or.inr (Or.inl ⟨i,h⟩)))]
        have hc := hread.2.1 |q.atReal x| (abs_nonneg _)
        rw [←hs,hside] at hc
        rw [hc]
        change -lam k*(1+(gapWord .left b).cum .left |x|) = _
        rw [show gapWord .left b = Word.adjacent b (-2) from rfl,N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)]
        simp [Side.select]
      · have hpos : 0 ≤ x := le_of_lt (by simpa [hside,Side.ray,Side.sign] using hx')
        have hypos : 0 ≤ q.atReal x := le_of_lt (by simpa [hside,Side.ray,Side.sign] using hy)
        rw [heights_right (gapWord_ordered .right b) k hpos,heights_right hu.1 k hypos]
        have hc := hread.2.1 (q.atReal x) hypos
        rw [←hs,hside] at hc
        rw [hc]
        change lam k*(1+(gapWord .right b).cum .right x) = _
        rw [show gapWord .right b = Word.adjacent (-2) b from rfl,N3_2.cum_adjacent_side _ _ _ hpos]
        simp [Side.select]
    · rw [if_neg hx']
      cases hside : q.side
      · have hpos : 0 ≤ x := by
          by_contra h
          exact hx' (by simpa [hside,Side.ray,Side.sign] using lt_of_not_ge h)
        rw [heights_right (gapWord_ordered .left b) k hpos]
        change lam k*(1+(gapWord .left b).cum .right x) = -1*lam k
        rw [show gapWord .left b = Word.adjacent b (-2) from rfl,N3_2.cum_adjacent_side _ _ _ hpos]
        simp [Side.select] <;> ring
      · have hn : x < 0 := by
          by_contra h
          exact hx' (by simp [hside,Side.ray,Side.sign,lt_of_le_of_ne (le_of_not_gt h) hxn.symm])
        rw [heights_left (gapWord_ordered .right b) k hn (hgapmark .right)]
        change -lam k*(1+(gapWord .right b).cum .left |x|) = 1*lam k
        rw [show gapWord .right b = Word.adjacent (-2) b from rfl,N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)]
        simp [Side.select] <;> ring
  have hm' : InteractingSLE.IsBoundedHarmonicExtension (q.pocketHeights u k) (q.changes u)
      ((gapWord q.side b).mean k) :=
    ⟨hm.1,hm.2.1,fun x hx => by rw [←he hx]; exact hm.2.2 x (fun hm => hx (hS hm))⟩
  exact ⟨hG.1.aemeasurable,N4_1.map_eq_gffLaw' (N4_1.locInt_mean' k _) ⟨inferInstance,hG.1,hG.2 _ hm'⟩⟩

/-- The left-order and right-order gap means differ by exactly the original
height shift. -/
theorem gap_field_shift {k d : ℝ} (hk : 0 < k) :
    (gapWord .right (d/lam k-2)).field k =
      ((gapWord .left (d/lam k-2)).field k).map (fun H => shift H d) := by
  have hlam := lam_pos hk
  have hDiff : DiffBy k (-d) (gapWord .left (d/lam k-2)) (gapWord .right (d/lam k-2)) := by
    intro x hx
    by_cases hneg : x < 0
    · rw [heights_left (gapWord_ordered _ _) k hneg (fun i h => hx (Or.inl (Or.inr (Or.inl ⟨i,h⟩)))),
        heights_left (gapWord_ordered _ _) k hneg (fun i h => hx (Or.inr (Or.inr (Or.inl ⟨i,h⟩))))]
      change -lam k*(1+(Word.adjacent (d/lam k-2) (-2)).cum .left |x|) =
        -lam k*(1+(Word.adjacent (-2) (d/lam k-2)).cum .left |x|)+(-d)
      rw [N3_2.cum_adjacent_side _ _ _ (abs_nonneg _),N3_2.cum_adjacent_side _ _ _ (abs_nonneg _)]
      simp [Side.select]
      field_simp [hlam.ne'] <;> ring
    · rw [heights_right (gapWord_ordered _ _) k (le_of_not_gt hneg),
        heights_right (gapWord_ordered _ _) k (le_of_not_gt hneg)]
      change lam k*(1+(Word.adjacent (d/lam k-2) (-2)).cum .right x) =
        lam k*(1+(Word.adjacent (-2) (d/lam k-2)).cum .right x)+(-d)
      rw [N3_2.cum_adjacent_side _ _ _ (le_of_not_gt hneg),N3_2.cum_adjacent_side _ _ _ (le_of_not_gt hneg)]
      simp [Side.select]
      field_simp [hlam.ne'] <;> ring
  simpa only [neg_neg] using field_shift_of_diffBy hDiff

end IGBlueprint.Lib.N5_3
