import IGBlueprint.Lib.S2_N11_4StageChart
import IGBlueprint.Lib.N8_2DropZeroArc
import IGBlueprint.Lib.N7_1Heights

/-! # Node 11.4, shutting a gate: the word of the shut chord

`exists_moved`: a word is moved by a monotone map `h` on an order connected set `S` of positions which contains `0`; the marks off `S` are dropped, marks with one
image are put together, and marks of no weight are dropped. The cumulative weights of the new word are cumulative weights of the old one (or `0`), and at a position
which is alone over its image they are equal. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqa
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- A word with the first weights of a ready word is ready. -/
theorem ready_same {v w : Word} (hv : v.ready) (hw : w.ordered) (h : ∀ s, w.cum s 0 = v.cum s 0) : w.ready := by
  refine ⟨hw, fun h1 => hv.2 ?_⟩
  rw [N8_2Arc.threshold_iff_cum] at h1 ⊢
  rwa [h, h] at h1

theorem sg_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

theorem sg_back (s : Side) (x : ℝ) : s.sign * (s.sign * x) = x := by rw [← mul_assoc, sg_sq, one_mul]

theorem abs_sg {s : Side} {x : ℝ} (h : 0 ≤ s.sign * x) : |x| = s.sign * x := by
  rw [← abs_of_nonneg h, abs_mul]
  cases s <;> simp [Side.sign]

/-- The marks at one position are put together, in the order of the side, and marks of no weight are dropped. -/
theorem exists_merge (s : Side) (l : Marks) : ∃ l' : Marks, l'.Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) ∧
    (∀ a ∈ l', a.2 ≠ 0 ∧ ∃ m ∈ l, m.1 = a.1) ∧ l'.length ≤ l.length ∧
    ∀ F : ℝ → ℝ, (l'.map fun m => F m.1 * m.2).sum = (l.map fun m => F m.1 * m.2).sum := by
  classical
  let T : Finset ℝ := (l.map Prod.fst).toFinset.filter fun p => netAt l p ≠ 0
  let U : Finset ℝ := T.image fun p => s.sign * p
  have hinj : ∀ x ∈ T, ∀ y ∈ T, s.sign * x = s.sign * y → x = y := fun x _ y _ e => by rw [← sg_back s x, e, sg_back]
  refine ⟨(U.sort (· ≤ ·)).map fun q => (s.sign * q, netAt l (s.sign * q)), ?_, ?_, ?_, ?_⟩
  · refine List.pairwise_map.2 ((Finset.sortedLT_sort U).pairwise.imp fun {a b} h => ?_)
    show s.sign * (s.sign * a) < s.sign * (s.sign * b)
    rwa [sg_back, sg_back]
  · intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ((Finset.mem_sort _).1 hq)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨m, hm, e⟩ := List.mem_map.1 (List.mem_toFinset.1 h1)
    refine ⟨?_, m, hm, ?_⟩
    · show netAt l (s.sign * (s.sign * p)) ≠ 0
      rwa [sg_back]
    · show m.1 = s.sign * (s.sign * p)
      rw [sg_back, e]
  · rw [List.length_map, Finset.length_sort]
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans ?_))
    rw [List.length_map]
  · intro F
    rw [sum_netAt F l, List.map_map]
    have e1 : ∀ G : ℝ → ℝ, ((U.sort (· ≤ ·)).map G).sum = ∑ q ∈ U, G q := fun G => by
      rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq U (· ≤ ·), Multiset.map_coe, Multiset.sum_coe]
    rw [e1, Finset.sum_image hinj]
    have e2 : ∀ p ∈ T, ((fun m : ℝ × ℝ => F m.1 * m.2) ∘ fun q => (s.sign * q, netAt l (s.sign * q))) (s.sign * p) = F p * netAt l p := fun p _ => by
      simp only [Function.comp, sg_back]
    rw [Finset.sum_congr rfl e2]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => ?_
    have : netAt l p = 0 := by
      by_contra h
      exact hn (Finset.mem_filter.2 ⟨hp, h⟩)
    rw [this, mul_zero]

variable {S : Set ℝ} {h : ℝ → ℝ}

/-- One side. -/
theorem side_moved (s : Side) (l : Marks) (S : Set ℝ) (h : ℝ → ℝ) : ∃ l' : Marks, l'.Pairwise (fun a b => s.sign * a.1 < s.sign * b.1) ∧
    (∀ a ∈ l', a.2 ≠ 0 ∧ ∃ m ∈ l, m.1 ∈ S ∧ h m.1 = a.1) ∧ l'.length ≤ l.length ∧
    ∀ F : ℝ → ℝ, (l'.map fun m => F m.1 * m.2).sum = (l.map fun m => (open Classical in if m.1 ∈ S then F (h m.1) else 0) * m.2).sum := by
  classical
  obtain ⟨l', h1, h2, h3, h4⟩ := exists_merge s ((l.filter fun m => m.1 ∈ S).map fun m => (h m.1, m.2))
  refine ⟨l', h1, fun a ha => ⟨(h2 a ha).1, ?_⟩, h3.trans ?_, fun F => (h4 F).trans ?_⟩
  · obtain ⟨m, hm, e⟩ := (h2 a ha).2
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    obtain ⟨h5, h6⟩ := List.mem_filter.1 hm'
    exact ⟨m', h5, by simpa using h6, e⟩
  · rw [List.length_map]; exact List.length_filter_le _ _
  · rw [List.map_map]
    clear h1 h2 h3 h4
    induction l with
    | nil => rfl
    | cons a t ih =>
      by_cases ha : a.1 ∈ S
      · rw [List.filter_cons_of_pos (by simpa using ha), List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, ite_eq_left ha]; rfl
      · rw [List.filter_cons_of_neg (by simpa using ha), ih, List.map_cons, List.sum_cons, ite_eq_right ha, zero_mul, zero_add]

theorem ordered_iff (w : Word) : w.ordered ↔ ∀ s, (w.atSide s).Pairwise (fun a b => s.sign * a.1 ≤ s.sign * b.1) ∧ ∀ a ∈ w.atSide s, 0 ≤ s.sign * a.1 := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ s
    cases s
    · refine ⟨List.pairwise_iff_get.2 fun i j hij => ?_, fun a ha => ?_⟩
      · have : (w.left.get j).1 ≤ (w.left.get i).1 := h1 hij.le
        show (-1 : ℝ) * (w.left.get i).1 ≤ -1 * (w.left.get j).1
        linarith
      · obtain ⟨i, rfl⟩ := List.get_of_mem ha
        have : (w.left.get i).1 ≤ 0 := h2 i
        show (0 : ℝ) ≤ -1 * (w.left.get i).1
        linarith
    · refine ⟨List.pairwise_iff_get.2 fun i j hij => ?_, fun a ha => ?_⟩
      · have : (w.right.get i).1 ≤ (w.right.get j).1 := h3 hij.le
        show (1 : ℝ) * (w.right.get i).1 ≤ 1 * (w.right.get j).1
        linarith
      · obtain ⟨i, rfl⟩ := List.get_of_mem ha
        have : 0 ≤ (w.right.get i).1 := h4 i
        show (0 : ℝ) ≤ 1 * (w.right.get i).1
        linarith
  · intro H
    have L := H .left
    have R := H .right
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · rcases hij.lt_or_eq with hlt | rfl
      · have : (-1 : ℝ) * (w.left.get i).1 ≤ -1 * (w.left.get j).1 := List.pairwise_iff_get.1 L.1 i j hlt
        show (w.left.get j).1 ≤ (w.left.get i).1
        linarith
      · exact le_rfl
    · have : (0 : ℝ) ≤ -1 * (w.left.get i).1 := L.2 _ (List.get_mem _ _)
      show (w.left.get i).1 ≤ 0
      linarith
    · rcases hij.lt_or_eq with hlt | rfl
      · have : (1 : ℝ) * (w.right.get i).1 ≤ 1 * (w.right.get j).1 := List.pairwise_iff_get.1 R.1 i j hlt
        show (w.right.get i).1 ≤ (w.right.get j).1
        linarith
      · exact le_rfl
    · have : (0 : ℝ) ≤ 1 * (w.right.get i).1 := R.2 _ (List.get_mem _ _)
      show 0 ≤ (w.right.get i).1
      linarith

theorem mem_marks' {w : Word} {v : ℝ} : v ∈ w.marks ↔ v = 0 ∨ ∃ s, ∃ m ∈ w.atSide s, m.1 = v := by
  rw [N7_1H.mem_marks]
  constructor
  · rintro (h | h | h)
    · exact .inl h
    · exact .inr ⟨.left, h⟩
    · exact .inr ⟨.right, h⟩
  · rintro (h | ⟨s, h⟩)
    · exact .inl h
    · cases s
      · exact .inr (.inl h)
      · exact .inr (.inr h)

/-- **The moved word.** -/
theorem exists_moved {w : Word} (hw : w.ready) (hS : S.OrdConnected) (s0 : (0 : ℝ) ∈ S) (hm : MonotoneOn h S) (h0 : h 0 = 0)
    (hz : ∀ u ∈ S, h u = 0 → u = 0) : ∃ w' : Word, w'.ready ∧
      (∀ s, (w'.atSide s).Pairwise (fun a b => |a.1| < |b.1|) ∧ ∀ a ∈ w'.atSide s, a.2 ≠ 0) ∧
      (∀ s, (w'.atSide s).length ≤ (w.atSide s).length) ∧
      (∀ s r, w'.cum s r = 0 ∨ ∃ r', 0 ≤ r' ∧ w'.cum s r = w.cum s r') ∧
      (∀ v ∈ w'.marks, v ≠ 0 → ∃ u ∈ w.marks, u ≠ 0 ∧ u ∈ S ∧ h u = v) ∧
      ∀ s, ∀ y ∈ S, y ∈ s.ray → (∀ u ∈ S, h u = h y → u = y) → h y ∈ s.ray ∧ w'.cum s |h y| = w.cum s |y| := by
  classical
  have ho := (ordered_iff w).1 hw.1
  choose L a1 a2 a3 a4 using fun s => side_moved s (w.atSide s) S h
  let w' : Word := ⟨L .left, L .right⟩
  have hL : ∀ s, w'.atSide s = L s := fun s => by cases s <;> rfl
  -- the sign is kept
  have pos : ∀ s : Side, ∀ u ∈ S, 0 ≤ s.sign * u → 0 ≤ s.sign * h u := fun s u hu h1 => by
    cases s
    · have h2 : u ≤ 0 := by have : (0 : ℝ) ≤ -1 * u := h1; linarith
      have h3 := hm hu s0 h2
      show (0 : ℝ) ≤ -1 * h u
      linarith
    · have h2 : 0 ≤ u := by have : (0 : ℝ) ≤ 1 * u := h1; linarith
      have h3 := hm s0 hu h2
      show (0 : ℝ) ≤ 1 * h u
      linarith
  have mono : ∀ s : Side, ∀ u ∈ S, ∀ v ∈ S, s.sign * u ≤ s.sign * v → s.sign * h u ≤ s.sign * h v := fun s u hu v hv h1 => by
    cases s
    · have h2 : v ≤ u := by have : (-1 : ℝ) * u ≤ -1 * v := h1; linarith
      have h3 := hm hv hu h2
      show (-1 : ℝ) * h u ≤ -1 * h v
      linarith
    · have h2 : u ≤ v := by have : (1 : ℝ) * u ≤ 1 * v := h1; linarith
      have h3 := hm hu hv h2
      show (1 : ℝ) * h u ≤ 1 * h v
      linarith
  have down : ∀ s : Side, ∀ u ∈ S, ∀ v : ℝ, 0 ≤ s.sign * v → s.sign * v ≤ s.sign * u → v ∈ S := fun s u hu v h1 h2 => by
    cases s
    · have h3 : v ≤ 0 := by have : (0 : ℝ) ≤ -1 * v := h1; linarith
      have h4 : u ≤ v := by have : (-1 : ℝ) * v ≤ -1 * u := h2; linarith
      exact hS.out hu s0 ⟨h4, h3⟩
    · have h3 : 0 ≤ v := by have : (0 : ℝ) ≤ 1 * v := h1; linarith
      have h4 : v ≤ u := by have : (1 : ℝ) * v ≤ 1 * u := h2; linarith
      exact hS.out s0 hu ⟨h3, h4⟩
  have ord' : w'.ordered := (ordered_iff w').2 fun s => by
    rw [hL]
    refine ⟨(a1 s).imp fun h => h.le, fun a ha => ?_⟩
    obtain ⟨-, m, h1, h2, h3⟩ := a2 s a ha
    rw [← h3]; exact pos s _ h2 ((ho s).2 m h1)
  have cum' : ∀ s r, w'.cum s r = ((w.atSide s).map fun m => if m.1 ∈ S ∧ s.sign * h m.1 ≤ r then m.2 else 0).sum := fun s r => by
    rw [N7_3Fin.cum_eq ord', hL]
    have h1 := a4 s fun p => if s.sign * p ≤ r then 1 else 0
    simp only [ite_mul, one_mul, zero_mul] at h1
    rw [h1]
    refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
    by_cases h2 : m.1 ∈ S <;> by_cases h3 : s.sign * h m.1 ≤ r <;> simp [h2, h3]
  -- the comparison of the two sums
  have key : ∀ s, ∀ y ∈ S, 0 ≤ s.sign * y → ∀ r, (∀ m ∈ w.atSide s, m.1 ∈ S → (s.sign * h m.1 ≤ r ↔ s.sign * m.1 ≤ s.sign * y)) →
      w'.cum s r = w.cum s (s.sign * y) := fun s y hy _ r H => by
    rw [cum', N7_3Fin.cum_eq hw.1]
    refine congrArg List.sum (List.map_congr_left fun m hm' => ?_)
    refine if_congr ⟨fun h1 => (H m hm' h1.1).1 h1.2, fun h1 => ?_⟩ rfl rfl
    have h2 := down s y hy m.1 ((ho s).2 m hm') h1
    exact ⟨h2, (H m hm' h2).2 h1⟩
  have read : ∀ s, ∀ y ∈ S, 0 ≤ s.sign * y → (∀ u ∈ S, h u = h y → u = y) → w'.cum s |h y| = w.cum s |y| := fun s y hy h1 H => by
    rw [abs_sg h1, abs_sg (pos s y hy h1)]
    refine key s y hy h1 _ fun m hm' hmS => ⟨fun h2 => ?_, fun h2 => mono s _ hmS _ hy h2⟩
    by_contra h3
    have h4 := mono s _ hy _ hmS (not_le.1 h3).le
    have h5 : h m.1 = h y := by rw [← sg_back s (h m.1), ← sg_back s (h y), le_antisymm h2 h4]
    rw [H _ hmS h5] at h3
    exact h3 le_rfl
  refine ⟨w', ready_same hw ord' fun s => ?_, fun s => ?_, fun s => by rw [hL]; exact a3 s, fun s r => ?_, fun v hv hv0 => ?_, fun s y hy hys H => ⟨?_, read s y hy (le_of_lt hys) H⟩⟩
  · have h1 := read s 0 s0 (by rw [mul_zero]) fun u hu e => hz u hu (e.trans h0)
    rwa [h0, abs_zero] at h1
  · rw [hL]
    have h1 : ∀ a ∈ L s, 0 ≤ s.sign * a.1 := by have := ((ordered_iff w').1 ord' s).2; rwa [hL] at this
    refine ⟨(a1 s).imp_of_mem fun {a b} ha hb h2 => ?_, fun a ha => (a2 s a ha).1⟩
    rw [abs_sg (h1 a ha), abs_sg (h1 b hb)]; exact h2
  · let P := ((w.atSide s).map Prod.fst).toFinset.filter fun u => u ∈ S ∧ s.sign * h u ≤ r
    have hP : ∀ u, u ∈ P ↔ (∃ m ∈ w.atSide s, m.1 = u) ∧ u ∈ S ∧ s.sign * h u ≤ r := fun u => by
      simp only [P, Finset.mem_filter, List.mem_toFinset, List.mem_map]
    rcases P.eq_empty_or_nonempty with he | hne
    · left
      rw [cum']
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨m, h1, rfl⟩ := List.mem_map.1 hx
      refine ite_eq_right fun h2 => ?_
      have : m.1 ∈ P := (hP _).2 ⟨⟨m, h1, rfl⟩, h2⟩
      rw [he] at this
      exact absurd this (Finset.notMem_empty _)
    · right
      obtain ⟨u, hu, hmax⟩ := P.exists_max_image (fun u => s.sign * u) hne
      obtain ⟨⟨m₀, h1, e⟩, h2, h3⟩ := (hP u).1 hu
      have h4 : 0 ≤ s.sign * u := e ▸ (ho s).2 m₀ h1
      exact ⟨_, h4, key s u h2 h4 r fun m h5 h6 => ⟨fun h7 => hmax _ ((hP _).2 ⟨⟨m, h5, rfl⟩, h6, h7⟩), fun h7 => (mono s _ h6 _ h2 h7).trans h3⟩⟩
  · rcases mem_marks'.1 hv with h1 | ⟨s, a, ha, rfl⟩
    · exact absurd h1 hv0
    · rw [hL] at ha
      obtain ⟨-, m, h1, h2, h3⟩ := a2 s a ha
      exact ⟨m.1, mem_marks'.2 (.inr ⟨s, m, h1, rfl⟩), fun e => hv0 (by rw [← h3, e, h0]), h2, h3⟩
  · refine lt_of_le_of_ne (pos s y hy (le_of_lt hys)) fun e => ?_
    have h1 : h y = 0 := by rw [← sg_back s (h y), ← e, mul_zero]
    have h2 : (0 : ℝ) < s.sign * y := hys
    rw [hz y hy h1, mul_zero] at h2
    exact lt_irrefl _ h2

/-- Between two positions with no mark and without `0` the cumulative weight does not change. -/
theorem cum_const {w : Word} (hw : w.ordered) {s : Side} {a b : ℝ} (ha : a ∈ s.ray) (h : ∀ v ∈ uIcc a b, v ∉ w.marks) :
    b ∈ s.ray ∧ w.cum s |a| = w.cum s |b| := by
  have h0 : (0 : ℝ) ∉ uIcc a b := fun h1 => h 0 h1 (mem_marks'.2 (.inl rfl))
  have ha' : 0 < s.sign * a := ha
  have hb' : 0 < s.sign * b := by
    by_contra h1
    refine h0 ?_
    rw [mem_uIcc]
    cases s
    · have h2 : (0 : ℝ) < -1 * a := ha'
      have h3 : ¬ (0 : ℝ) < -1 * b := h1
      exact .inl ⟨by linarith, by linarith⟩
    · have h2 : (0 : ℝ) < 1 * a := ha'
      have h3 : ¬ (0 : ℝ) < 1 * b := h1
      exact .inr ⟨by linarith, by linarith⟩
  refine ⟨hb', ?_⟩
  rw [abs_sg ha'.le, abs_sg hb'.le, N7_3Fin.cum_eq hw, N7_3Fin.cum_eq hw]
  refine congrArg List.sum (List.map_congr_left fun m hm => if_congr ?_ rfl rfl)
  have h1 : m.1 ∉ uIcc a b := fun h1 => h _ h1 (mem_marks'.2 (.inr ⟨s, m, hm, rfl⟩))
  have h2 : ¬ (a ≤ m.1 ∧ m.1 ≤ b) := fun h2 => h1 (mem_uIcc.2 (.inl h2))
  have h3 : ¬ (b ≤ m.1 ∧ m.1 ≤ a) := fun h2 => h1 (mem_uIcc.2 (.inr h2))
  cases s
  · show (-1 : ℝ) * m.1 ≤ -1 * a ↔ (-1 : ℝ) * m.1 ≤ -1 * b
    constructor <;> intro h4 <;> by_contra h5
    · exact h2 ⟨by linarith, by linarith⟩
    · exact h3 ⟨by linarith, by linarith⟩
  · show (1 : ℝ) * m.1 ≤ 1 * a ↔ (1 : ℝ) * m.1 ≤ 1 * b
    constructor <;> intro h4 <;> by_contra h5
    · exact h3 ⟨by linarith, by linarith⟩
    · exact h2 ⟨by linarith, by linarith⟩

end IGBlueprint.Lib.N11_4Sqa
