import IGBlueprint.Lib.N15_8FinReach
import IGBlueprint.Lib.N8_4FinSplit
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N42_1FinMWord

/-!
# Node 9.4: a word seen with the target `1`

`tgt k w`: the word of the field of `w` in the coordinate `x ↦ x/(1-x)`, which sends the point `1` to the
pole and the pole to `-1`. `turned_tgt`: the two words correspond. `tgt_ready`: the new word is ready.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N15_8Fin

variable {k : ℝ} {w : Word}

/-- The total weight of one side. -/
def tot (w : Word) (s : Side) : ℝ := ((w.atSide s).map Prod.snd).sum

/-- The new place of a mark. -/
def chg (m : ℝ × ℝ) : ℝ × ℝ := (m.1 / (1 - m.1), m.2)

/-- The word with the target `1`. -/
def tgt (k : ℝ) (w : Word) : Word :=
  ⟨w.left.map chg ++ (-1, k - 6 - tot w .left - tot w .right) ::
      ((w.right.filter fun m => decide (1 < m.1)).map chg).reverse,
    (w.right.filter fun m => decide (m.1 < 1)).map chg⟩

theorem chg_low {y : ℝ} (h : y < 1) : -1 < y / (1 - y) := by
  rw [lt_div_iff₀ (by linarith)]; linarith

theorem chg_high {y : ℝ} (h : 1 < y) : y / (1 - y) < -1 := by
  rw [div_lt_iff_of_neg (by linarith)]; linarith

theorem back_chg {y : ℝ} (h : y ≠ 1) : 1 - (y / (1 - y) + 1)⁻¹ = y := by
  have h1 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have e : y / (1 - y) + 1 = (1 - y)⁻¹ := by field_simp; ring
  rw [e, inv_inv]; ring

theorem chg_back {x : ℝ} (h : x ≠ -1) : (1 - (x + 1)⁻¹) / (1 - (1 - (x + 1)⁻¹)) = x := by
  have h1 : x + 1 ≠ 0 := fun h2 => h (by linarith)
  have e : 1 - (1 - (x + 1)⁻¹) = (x + 1)⁻¹ := by ring
  rw [e]; field_simp; ring

/-- The change keeps the order below `1`. -/
theorem chg_mono {x y : ℝ} (hx : x < 1) (hy : y < 1) : x / (1 - x) ≤ y / (1 - y) ↔ x ≤ y := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- The change keeps the order above `1`. -/
theorem chg_mono' {x y : ℝ} (hx : 1 < x) (hy : 1 < y) : x / (1 - x) ≤ y / (1 - y) ↔ x ≤ y := by
  rw [← neg_div_neg_eq, ← neg_div_neg_eq y, div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

theorem sum_filter (l : Marks) (P : ℝ × ℝ → Prop) (f : ℝ × ℝ → ℝ) :
    ((l.filter fun m => decide (P m)).map f).sum = (l.map fun m => if P m then f m else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a
    · simp [h, ih]
    · simp [h, ih]

theorem sum_split (l : Marks) (P : ℝ × ℝ → Prop) :
    (l.map Prod.snd).sum = (l.map fun m => if P m then m.2 else 0).sum +
      (l.map fun m => if P m then 0 else m.2).sum := by
  rw [← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  split_ifs <;> simp

theorem mem_tgt_left (m : ℝ × ℝ) : m ∈ (tgt k w).left ↔ (∃ a ∈ w.left, chg a = m) ∨
    m = (-1, k - 6 - tot w .left - tot w .right) ∨ ∃ a ∈ w.right, 1 < a.1 ∧ chg a = m := by
  simp [tgt, and_assoc]

theorem mem_tgt_right (m : ℝ × ℝ) : m ∈ (tgt k w).right ↔ ∃ a ∈ w.right, a.1 < 1 ∧ chg a = m := by
  simp [tgt, and_assoc]

theorem left_le (hw : w.ordered) {m : ℝ × ℝ} (hm : m ∈ w.left) : m.1 ≤ 0 := by
  have := ((N8_4Fin.ordered_iff w).1 hw .left).2 m hm
  simp only [Side.sign, neg_mul, one_mul] at this
  linarith

theorem right_ge (hw : w.ordered) {m : ℝ × ℝ} (hm : m ∈ w.right) : 0 ≤ m.1 := by
  have := ((N8_4Fin.ordered_iff w).1 hw .right).2 m hm
  simpa only [Side.sign, one_mul] using this

theorem tgt_ordered (hw : w.ordered) : (tgt k w).ordered := by
  have h := (N8_4Fin.ordered_iff w).1 hw
  rw [N8_4Fin.ordered_iff]
  intro s
  cases s with
  | right =>
    constructor
    · show ((w.right.filter fun m => decide (m.1 < 1)).map chg).Pairwise _
      rw [List.pairwise_map]
      refine ((h .right).1.filter _).imp_of_mem fun {a b} ha hb hab => ?_
      have h1 : a.1 < 1 := by simpa using (List.mem_filter.1 ha).2
      have h2 : b.1 < 1 := by simpa using (List.mem_filter.1 hb).2
      simp only [Side.sign, one_mul] at hab ⊢
      exact (chg_mono h1 h2).2 hab
    · intro m hm
      obtain ⟨a, ha, h1, rfl⟩ := (mem_tgt_right m).1 hm
      simp only [Side.sign, one_mul]
      exact div_nonneg (right_ge hw ha) (by linarith)
  | left =>
    constructor
    · show (w.left.map chg ++ (-1, k - 6 - tot w .left - tot w .right) ::
        ((w.right.filter fun m => decide (1 < m.1)).map chg).reverse).Pairwise _
      simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff]
      rw [List.pairwise_append, List.pairwise_cons, List.pairwise_reverse, List.pairwise_map,
        List.pairwise_map]
      refine ⟨?_, ⟨fun a ha => ?_, ?_⟩, fun a ha b hb => ?_⟩
      · refine (h .left).1.imp_of_mem fun {a b} ha hb hab => ?_
        simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff] at hab
        exact (chg_mono (by linarith [left_le hw hb]) (by linarith [left_le hw ha])).2 hab
      · rw [List.mem_reverse, List.mem_map] at ha
        obtain ⟨b, hb, rfl⟩ := ha
        exact (chg_high (by simpa using (List.mem_filter.1 hb).2)).le
      · refine ((h .right).1.filter _).imp_of_mem fun {a b} ha hb hab => ?_
        have h1 : 1 < a.1 := by simpa using (List.mem_filter.1 ha).2
        have h2 : 1 < b.1 := by simpa using (List.mem_filter.1 hb).2
        simp only [Side.sign, one_mul] at hab
        exact (chg_mono' h1 h2).2 hab
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        have h1 : -1 < (chg c).1 := chg_low (by linarith [left_le hw hc])
        rw [List.mem_cons, List.mem_reverse, List.mem_map] at hb
        rcases hb with rfl | ⟨d, hd, rfl⟩
        · exact h1.le
        · exact ((chg_high (by simpa using (List.mem_filter.1 hd).2)).trans h1).le
    · intro m hm
      simp only [Side.sign, neg_mul, one_mul, Left.nonneg_neg_iff]
      rcases (mem_tgt_left m).1 hm with ⟨a, ha, rfl⟩ | rfl | ⟨a, -, ha, rfl⟩
      · exact div_nonpos_of_nonpos_of_nonneg (left_le hw ha) (by linarith [left_le hw ha])
      · norm_num
      · exact (chg_high ha).le.trans (by norm_num)

/-! ### The boundary values -/

theorem tgt_left_sum (P : ℝ → Prop) :
    ((tgt k w).left.map fun m => if P m.1 then m.2 else 0).sum =
      (w.left.map fun m => if P (m.1 / (1 - m.1)) then m.2 else 0).sum +
      ((if P (-1) then k - 6 - tot w .left - tot w .right else 0) +
        (w.right.map fun m => if 1 < m.1 then (if P (m.1 / (1 - m.1)) then m.2 else 0) else 0).sum) := by
  show ((w.left.map chg ++ (-1, k - 6 - tot w .left - tot w .right) ::
      ((w.right.filter fun m => decide (1 < m.1)).map chg).reverse).map fun m => if P m.1 then m.2 else 0).sum = _
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_reverse, List.sum_reverse,
    List.map_map, List.map_map, sum_filter w.right (fun m => 1 < m.1)]
  rfl

theorem tgt_right_sum (P : ℝ → Prop) : ((tgt k w).right.map fun m => if P m.1 then m.2 else 0).sum =
    (w.right.map fun m => if m.1 < 1 then (if P (m.1 / (1 - m.1)) then m.2 else 0) else 0).sum := by
  show (((w.right.filter fun m => decide (m.1 < 1)).map chg).map fun m => if P m.1 then m.2 else 0).sum = _
  rw [List.map_map, sum_filter w.right (fun m => m.1 < 1)]
  rfl

theorem sum_congr' {l : Marks} {f g : ℝ × ℝ → ℝ} (h : ∀ m ∈ l, f m = g m) :
    (l.map f).sum = (l.map g).sum := congrArg List.sum (List.map_congr_left h)

theorem period_lam (hk : 0 < k) : 2 * π * chi k = lam k * (4 - k) := by
  have h := N4_3.period_div_lam hk
  have hl := (N4_3.lam_pos hk).ne'
  rw [div_eq_iff hl] at h
  rw [show 2 * π * chi k = period k from rfl, h]; ring

/-- **The two words correspond.** -/
theorem turned_tgt (hk : 0 < k) (hw : w.ordered) : Turned k w (tgt k w) := by
  refine ⟨fun x hx => ?_, fun x hx1 hx => ?_⟩
  · rw [N7_1H.mem_marks] at hx
    push Not at hx
    obtain ⟨hx0, hxL, hxR⟩ := hx
    have h1 : x ≠ -1 := fun h => hxL _ ((mem_tgt_left _).2 (.inr (.inl rfl))) h.symm
    have hne : x + 1 ≠ 0 := fun h2 => h1 (by linarith)
    set y := 1 - (x + 1)⁻¹ with hy
    have hy1 : y ≠ 1 := fun h => inv_ne_zero hne (by linarith)
    have hyx : y / (1 - y) = x := chg_back h1
    refine ⟨h1, fun h => ?_, ?_⟩
    · rcases (N7_1H.mem_marks w y).1 h with h | ⟨m, hm, h⟩ | ⟨m, hm, h⟩
      · rw [h] at hyx; simp at hyx; exact hx0 hyx.symm
      · exact hxL _ ((mem_tgt_left _).2 (.inl ⟨m, hm, rfl⟩)) (by show m.1 / (1 - m.1) = x; rw [h, hyx])
      · rcases lt_or_gt_of_ne hy1 with h2 | h2
        · exact hxR _ ((mem_tgt_right _).2 ⟨m, hm, by rw [h]; exact h2, rfl⟩)
            (by show m.1 / (1 - m.1) = x; rw [h, hyx])
        · exact hxL _ ((mem_tgt_left _).2 (.inr (.inr ⟨m, hm, by rw [h]; exact h2, rfl⟩)))
            (by show m.1 / (1 - m.1) = x; rw [h, hyx])
    · rw [N7_1H.heights_eq, N7_1H.heights_eq, show π / √k = lam k from rfl]
      rcases lt_trichotomy x (-1) with h | h | h
      · have hy2 : 1 < y := by have := inv_lt_zero.2 (show x + 1 < 0 by linarith); linarith
        rw [ite_eq_left (show x < 0 by linarith), ite_eq_right (show ¬ y < 0 by linarith), ite_eq_left h,
          tgt_left_sum (fun y => x < y), ite_eq_left h, period_lam hk]
        have e1 : (w.left.map fun m => if x < m.1 / (1 - m.1) then m.2 else 0).sum = tot w .left :=
          sum_congr' fun m hm => ite_eq_left (h.trans (chg_low (by linarith [left_le hw hm])))
        have e2 : (w.right.map fun m => if 1 < m.1 then (if x < m.1 / (1 - m.1) then m.2 else 0) else 0).sum
            = (w.right.map fun m => if m.1 ≤ y then 0 else m.2).sum := by
          refine sum_congr' fun m hm => ?_
          by_cases h2 : 1 < m.1
          · have h3 := chg_mono' h2 hy2
            rw [hyx] at h3
            rw [ite_eq_left h2]
            by_cases h4 : m.1 ≤ y
            · rw [ite_eq_left h4, ite_eq_right (not_lt.2 (h3.2 h4))]
            · rw [ite_eq_right h4, ite_eq_left (not_le.1 fun h5 => h4 (h3.1 h5))]
          · rw [ite_eq_right h2, ite_eq_left (by linarith)]
        have e3 : tot w .right = _ := sum_split w.right (fun m => m.1 ≤ y)
        rw [e1, e2, e3]
        ring
      · exact absurd h h1
      · have hy2 : y < 1 := by have := inv_pos.2 (show 0 < x + 1 by linarith); linarith
        have hz : ∀ m : ℝ × ℝ, m.1 < 1 → (m.1 / (1 - m.1) ≤ x ↔ m.1 ≤ y) := fun m hm => by
          have := chg_mono hm hy2; rwa [hyx] at this
        have hxy : x < 0 ↔ y < 0 := by
          have h2 : x + 1 ≤ 1 ∨ 1 < x + 1 := le_or_gt _ _
          have h3 : 0 < x + 1 := by linarith
          have h4 : y = x / (x + 1) := by rw [hy]; field_simp; ring
          rw [h4, div_neg_iff]
          constructor
          · exact fun h5 => .inr ⟨h5, h3⟩
          · rintro (h5 | h5)
            · linarith [h5.2]
            · exact h5.1
        rw [ite_eq_right (not_lt.2 h.le), add_zero]
        by_cases h0 : x < 0
        · rw [ite_eq_left h0, ite_eq_left (hxy.1 h0), tgt_left_sum (fun y => x < y), ite_eq_right (not_lt.2 h.le)]
          have e1 : (w.left.map fun m => if x < m.1 / (1 - m.1) then m.2 else 0).sum =
              (w.left.map fun m => if y < m.1 then m.2 else 0).sum := by
            refine sum_congr' fun m hm => ?_
            have h3 := hz m (by linarith [left_le hw hm])
            by_cases h4 : m.1 ≤ y
            · rw [ite_eq_right (not_lt.2 h4), ite_eq_right (not_lt.2 (h3.2 h4))]
            · rw [ite_eq_left (not_le.1 h4), ite_eq_left (not_le.1 fun h5 => h4 (h3.1 h5))]
          have e2 : (w.right.map fun m => if 1 < m.1 then (if x < m.1 / (1 - m.1) then m.2 else 0) else 0).sum
              = 0 := by
            refine List.sum_eq_zero fun a ha => ?_
            obtain ⟨m, -, rfl⟩ := List.mem_map.1 ha
            by_cases h2 : 1 < m.1
            · simp only [ite_eq_left h2, ite_eq_right (not_lt.2 ((chg_high h2).trans h).le)]
            · simp only [ite_eq_right h2]
          rw [e1, e2, add_zero, add_zero]
        · rw [ite_eq_right h0, ite_eq_right fun h5 => h0 (hxy.2 h5), tgt_right_sum (fun y => y ≤ x)]
          congr 2
          refine sum_congr' fun m hm => ?_
          by_cases h2 : m.1 < 1
          · rw [ite_eq_left h2]
            simp only [hz m h2]
          · rw [ite_eq_right h2, ite_eq_right (by linarith)]
  · rw [N7_1H.mem_marks] at hx ⊢
    rcases hx with rfl | ⟨m, hm, h⟩ | ⟨m, hm, h⟩
    · left; norm_num
    · rcases (mem_tgt_left m).1 hm with ⟨a, ha, rfl⟩ | rfl | ⟨a, -, ha, rfl⟩
      · refine .inr (.inl ⟨a, ha, ?_⟩)
        rw [← h]
        exact (back_chg (by linarith [left_le hw ha])).symm
      · exact absurd h.symm hx1.ne'
      · have := chg_high ha
        rw [show a.1 / (1 - a.1) = x from h] at this
        linarith
    · obtain ⟨a, ha, h1, rfl⟩ := (mem_tgt_right m).1 hm
      refine .inr (.inr ⟨a, ha, ?_⟩)
      rw [← h]
      exact (back_chg h1.ne).symm

/-- The new word is ready. -/
theorem tgt_ready (hw : w.ready) : (tgt k w).ready := by
  rw [N42_1Fin.ready_iff] at hw ⊢
  refine ⟨tgt_ordered hw.1, fun s => lt_of_lt_of_eq (hw.2 s) ?_⟩
  rw [N14_1.cum_list', N14_1.cum_list']
  have hz : ∀ m : ℝ × ℝ, m.1 ≠ 1 → (|m.1 / (1 - m.1)| ≤ 0 ↔ |m.1| ≤ 0) := fun m hm => by
    have : (1 - m.1) ≠ 0 := sub_ne_zero.2 (Ne.symm hm)
    simp [div_eq_zero_iff, this]
  cases s with
  | left =>
    show _ = ((tgt k w).left.map _).sum
    rw [tgt_left_sum (fun y => |y| ≤ 0), ite_eq_right (by norm_num)]
    have e2 : (w.right.map fun m => if 1 < m.1 then (if |m.1 / (1 - m.1)| ≤ 0 then m.2 else 0) else 0).sum
        = 0 := by
      refine List.sum_eq_zero fun a ha => ?_
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 ha
      by_cases h2 : 1 < m.1
      · have h3 : ¬ |m.1| ≤ 0 := by rw [abs_of_pos (by linarith)]; linarith
        simp only [ite_eq_left h2, hz m h2.ne', ite_eq_right h3]
      · simp only [ite_eq_right h2]
    rw [e2, add_zero, add_zero]
    exact sum_congr' fun m hm => by simp only [hz m (by linarith [left_le hw.1 hm])]
  | right =>
    show _ = ((tgt k w).right.map _).sum
    rw [tgt_right_sum (fun y => |y| ≤ 0)]
    refine sum_congr' fun m hm => ?_
    by_cases h2 : m.1 < 1
    · simp only [ite_eq_left h2, hz m h2.ne]
    · have h3 : ¬ |m.1| ≤ 0 := by rw [abs_of_nonneg (by linarith)]; linarith
      simp only [ite_eq_right h2, ite_eq_right h3]

end IGBlueprint.Lib.N9_4Fin
