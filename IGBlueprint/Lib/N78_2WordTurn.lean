import IGBlueprint.Lib.N15_8FinTarget
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N5_2FinL
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N14_1Cum

/-! # Words turned from one target to the other

Adding marks of weight zero changes neither the chordal law nor the boundary heights.
With enough such marks two words whose heights correspond off a countable set are `Turned`. -/

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.QTurn
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N15_8Fin

/-- `w` with further marks of weight zero at the points of `S`. -/
noncomputable def addZeros (w : Word) (S : Finset ℝ) : Word :=
  ⟨(w.left ++ (S.filter (· < 0)).toList.map fun x => (x, (0 : ℝ))).mergeSort
      fun a b => decide (b.1 ≤ a.1),
   (w.right ++ (S.filter (0 ≤ ·)).toList.map fun x => (x, (0 : ℝ))).mergeSort
      fun a b => decide (a.1 ≤ b.1)⟩

variable {w : Word} {S : Finset ℝ}

theorem sum_left (f : ℝ × ℝ → ℝ) (hf : ∀ x, f (x, 0) = 0) :
    ((addZeros w S).left.map f).sum = (w.left.map f).sum := by
  unfold addZeros
  rw [((List.mergeSort_perm _ _).map f).sum_eq, List.map_append, List.sum_append]
  refine (congrArg _ (List.sum_eq_zero fun x hx => ?_)).trans (add_zero _)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hp
  exact hf y

theorem sum_right (f : ℝ × ℝ → ℝ) (hf : ∀ x, f (x, 0) = 0) :
    ((addZeros w S).right.map f).sum = (w.right.map f).sum := by
  unfold addZeros
  rw [((List.mergeSort_perm _ _).map f).sum_eq, List.map_append, List.sum_append]
  refine (congrArg _ (List.sum_eq_zero fun x hx => ?_)).trans (add_zero _)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hp
  exact hf y

theorem cum_addZeros (s : Side) (r : ℝ) : (addZeros w S).cum s r = w.cum s r := by
  rw [N61_1.cum_eq, N61_1.cum_eq]
  cases s
  · exact sum_left (fun p => if |p.1| ≤ r then p.2 else 0) (by simp)
  · exact sum_right (fun p => if |p.1| ≤ r then p.2 else 0) (by simp)

theorem heights_addZeros (k : ℝ) : (addZeros w S).heights k = w.heights k := by
  funext x
  rw [N7_1H.heights_eq, N7_1H.heights_eq]
  split_ifs
  · rw [sum_left (fun m => if x < m.1 then m.2 else 0) (by simp)]
  · rw [sum_right (fun m => if m.1 ≤ x then m.2 else 0) (by simp)]

theorem mem_left (m : ℝ × ℝ) :
    m ∈ (addZeros w S).left ↔ m ∈ w.left ∨ (m.1 ∈ S ∧ m.1 < 0) ∧ m.2 = 0 := by
  unfold addZeros
  simp only [List.mem_mergeSort, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_filter]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨m.1, h.1, Prod.ext rfl h.2.symm⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨hy, rfl⟩

theorem mem_right (m : ℝ × ℝ) :
    m ∈ (addZeros w S).right ↔ m ∈ w.right ∨ (m.1 ∈ S ∧ 0 ≤ m.1) ∧ m.2 = 0 := by
  unfold addZeros
  simp only [List.mem_mergeSort, List.mem_append, List.mem_map, Finset.mem_toList,
    Finset.mem_filter]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨m.1, h.1, Prod.ext rfl h.2.symm⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨hy, rfl⟩

theorem marks_addZeros (x : ℝ) : x ∈ (addZeros w S).marks ↔ x ∈ w.marks ∨ x ∈ S := by
  rw [N7_1H.mem_marks, N7_1H.mem_marks]
  constructor
  · rintro (h | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact Or.inl (Or.inl h)
    · rcases (mem_left m).1 hm with h | h
      · exact Or.inl (Or.inr (Or.inl ⟨m, h, rfl⟩))
      · exact Or.inr h.1.1
    · rcases (mem_right m).1 hm with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨m, h, rfl⟩))
      · exact Or.inr h.1.1
  · rintro ((h | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨m, (mem_left m).2 (Or.inl hm), rfl⟩)
    · exact Or.inr (Or.inr ⟨m, (mem_right m).2 (Or.inl hm), rfl⟩)
    · rcases lt_or_ge x 0 with h0 | h0
      · exact Or.inr (Or.inl ⟨(x, 0), (mem_left _).2 (Or.inr ⟨⟨h, h0⟩, rfl⟩), rfl⟩)
      · exact Or.inr (Or.inr ⟨(x, 0), (mem_right _).2 (Or.inr ⟨⟨h, h0⟩, rfl⟩), rfl⟩)

theorem ordered_addZeros (hw : w.ordered) : (addZeros w S).ordered := by
  have hL : ∀ m ∈ (addZeros w S).left, m.1 ≤ 0 := fun m hm => by
    rcases (mem_left m).1 hm with h | h
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
      rw [← hi]; exact hw.2.1 i
    · exact h.1.2.le
  have hR : ∀ m ∈ (addZeros w S).right, 0 ≤ m.1 := fun m hm => by
    rcases (mem_right m).1 hm with h | h
    · obtain ⟨i, hi⟩ := List.mem_iff_get.1 h
      rw [← hi]; exact hw.2.2.2 i
    · exact h.1.2
  have pL : (addZeros w S).left.Pairwise fun a b => b.1 ≤ a.1 := by
    refine (List.pairwise_mergeSort (le := fun (a b : ℝ × ℝ) => decide (b.1 ≤ a.1))
      (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp fun h => of_decide_eq_true h
    · exact decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab))
    · simpa using le_total b.1 a.1
  have pR : (addZeros w S).right.Pairwise fun a b => a.1 ≤ b.1 := by
    refine (List.pairwise_mergeSort (le := fun (a b : ℝ × ℝ) => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => ?_) (fun a b => ?_) _).imp fun h => of_decide_eq_true h
    · exact decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc))
    · simpa using le_total a.1 b.1
  refine ⟨fun i j hij => ?_, fun i => hL _ (List.get_mem _ i), fun i j hij => ?_,
    fun i => hR _ (List.get_mem _ i)⟩
  · rcases hij.lt_or_eq with h | h
    · exact List.pairwise_iff_get.1 pL i j h
    · rw [h]
  · rcases hij.lt_or_eq with h | h
    · exact List.pairwise_iff_get.1 pR i j h
    · rw [h]

/-- A ready word has both weights at the origin above the threshold. -/
theorem cum_zero_of_ready (hw : w.ready) (s : Side) : -2 < w.cum s 0 := by
  by_contra h
  push Not at h
  apply hw.2
  cases s
  · refine Or.inl ?_
    rw [Finset.sum_filter]
    refine le_of_eq_of_le ?_ h
    show _ = (∑ i : Fin w.left.length, if |(w.left.get i).1| ≤ 0 then (w.left.get i).2 else 0)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.xL i = 0
    · have ha : |(w.left.get i).1| ≤ 0 := by
        show |w.xL i| ≤ 0
        rw [hi, abs_zero]
      exact (ite_eq_left hi).trans (ite_eq_left ha).symm
    · have ha : ¬ |(w.left.get i).1| ≤ 0 := fun h' => hi (abs_nonpos_iff.1 h')
      exact (ite_eq_right hi).trans (ite_eq_right ha).symm
  · refine Or.inr ?_
    rw [Finset.sum_filter]
    refine le_of_eq_of_le ?_ h
    show _ = (∑ i : Fin w.right.length, if |(w.right.get i).1| ≤ 0 then (w.right.get i).2 else 0)
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w.xR i = 0
    · have ha : |(w.right.get i).1| ≤ 0 := by
        show |w.xR i| ≤ 0
        rw [hi, abs_zero]
      exact (ite_eq_left hi).trans (ite_eq_left ha).symm
    · have ha : ¬ |(w.right.get i).1| ≤ 0 := fun h' => hi (abs_nonpos_iff.1 h')
      exact (ite_eq_right hi).trans (ite_eq_right ha).symm

theorem ready_addZeros (hw : w.ready) : (addZeros w S).ready :=
  N5_2Fin.ready_of_cum (ordered_addZeros hw.1) fun s => by
    rw [cum_addZeros]; exact cum_zero_of_ready hw s

theorem chordal_addZeros {k : ℝ} (hk : 0 < k) (hw : w.ordered) :
    chordal k (addZeros w S) = chordal k w :=
  N14_1.chordal_eq_of_cum hk (ordered_addZeros hw) hw fun s r _ => cum_addZeros s r

/-- The heights of a word are constant near a point which is not a mark. -/
theorem heights_const (w : Word) (k : ℝ) {x : ℝ} (hx : x ∉ w.marks) :
    ∀ᶠ y in 𝓝 x, w.heights k y = w.heights k x := by
  have h0 : x ≠ 0 := fun h => hx ((N7_1H.mem_marks w x).2 (Or.inl h))
  have key : ∀ a : ℝ, a ≠ x → ∀ᶠ y in 𝓝 x, (y < a ↔ x < a) ∧ (a ≤ y ↔ a ≤ x) := by
    intro a ha
    rcases lt_or_gt_of_ne ha with h | h
    · filter_upwards [eventually_gt_nhds h] with y hy
      exact ⟨iff_of_false hy.not_gt h.not_gt, iff_of_true hy.le h.le⟩
    · filter_upwards [eventually_lt_nhds h] with y hy
      exact ⟨iff_of_true hy h, iff_of_false hy.not_ge h.not_ge⟩
  have hL : ∀ᶠ y in 𝓝 x, ∀ m ∈ {m | m ∈ w.left}, (y < m.1 ↔ x < m.1) := by
    refine (w.left.finite_toSet.eventually_all).2 fun m hm => ?_
    refine (key m.1 fun h => hx ?_).mono fun _ h => h.1
    exact (N7_1H.mem_marks w x).2 (Or.inr (Or.inl ⟨m, hm, h⟩))
  have hR : ∀ᶠ y in 𝓝 x, ∀ m ∈ {m | m ∈ w.right}, (m.1 ≤ y ↔ m.1 ≤ x) := by
    refine (w.right.finite_toSet.eventually_all).2 fun m hm => ?_
    refine (key m.1 fun h => hx ?_).mono fun _ h => h.2
    exact (N7_1H.mem_marks w x).2 (Or.inr (Or.inr ⟨m, hm, h⟩))
  filter_upwards [key 0 h0.symm, hL, hR] with y hy hyL hyR
  have eL : (w.left.map fun m => if y < m.1 then m.2 else 0)
      = w.left.map fun m => if x < m.1 then m.2 else 0 :=
    List.map_congr_left fun m hm => by simp only [hyL m hm]
  have eR : (w.right.map fun m => if m.1 ≤ y then m.2 else 0)
      = w.right.map fun m => if m.1 ≤ x then m.2 else 0 :=
    List.map_congr_left fun m hm => by simp only [hyR m hm]
  rw [N7_1H.heights_eq, N7_1H.heights_eq, eL, eR]
  simp only [hy.1]

/-- **Two words whose heights correspond off a countable set can be taken to be `Turned`.** -/
theorem turned_of {k : ℝ} {v : Word} (hw : w.ready) (hv : v.ready) {B : Set ℝ} (hB : B.Countable)
    (hd : ∀ x : ℝ, x ∉ B → v.heights k x
      = w.heights k (1 - (x + 1)⁻¹) + if x < -1 then 2 * π * chi k else 0) :
    ∃ w₁ v₁ : Word, w₁.ready ∧ v₁.ready ∧ Turned k w₁ v₁ ∧
      (0 < k → chordal k w₁ = chordal k w ∧ chordal k v₁ = chordal k v) ∧
      ∀ s r, w₁.cum s r = w.cum s r := by
  classical
  have fw := N7_1H.finite_marks w
  have fv := N7_1H.finite_marks v
  have fA : ((fun x : ℝ => 1 - (x + 1)⁻¹) '' (v.marks ∩ Ioi (-1))).Finite :=
    (fv.inter_of_left _).image _
  set w₁ := addZeros w fA.toFinset with hw₁
  have f₁ := N7_1H.finite_marks w₁
  have fC : (insert (-1) ((fun y : ℝ => (1 - y)⁻¹ - 1) '' (w₁.marks \ {1}))).Finite :=
    ((f₁.subset sdiff_subset).image _).insert _
  set v₁ := addZeros v fC.toFinset with hv₁
  have hinv : ∀ x : ℝ, (1 - (1 - (x + 1)⁻¹))⁻¹ - 1 = x := fun x => by
    rw [sub_sub_cancel, inv_inv]; ring
  have hne1 : ∀ x : ℝ, x ≠ -1 → 1 - (x + 1)⁻¹ ≠ 1 := fun x hx h => by
    have h' : (x + 1)⁻¹ = 0 := by linarith
    exact hx (by have := inv_eq_zero.1 h'; linarith)
  have hmem : ∀ x : ℝ, x ∉ v₁.marks → x ∉ v.marks ∧ x ≠ -1 ∧ 1 - (x + 1)⁻¹ ∉ w₁.marks := by
    intro x hx
    rw [hv₁, marks_addZeros, not_or, Finite.mem_toFinset, mem_insert_iff, not_or] at hx
    refine ⟨hx.1, hx.2.1, fun h => hx.2.2 ⟨_, ⟨h, hne1 x hx.2.1⟩, hinv x⟩⟩
  refine ⟨w₁, v₁, ready_addZeros hw, ready_addZeros hv, ⟨fun x hx => ?_, fun x hx h => ?_⟩,
    fun hk => ⟨chordal_addZeros hk hw.1, chordal_addZeros hk hv.1⟩,
    fun s r => cum_addZeros s r⟩
  · obtain ⟨hxv, hx1, hxw⟩ := hmem x hx
    refine ⟨hx1, hxw, ?_⟩
    have hxw' : 1 - (x + 1)⁻¹ ∉ w.marks := fun h => hxw ((marks_addZeros _).2 (Or.inl h))
    have ev : v₁.heights k = v.heights k := heights_addZeros k
    have ew : w₁.heights k = w.heights k := heights_addZeros k
    rw [ev, ew]
    have hc : ContinuousAt (fun y : ℝ => 1 - (y + 1)⁻¹) x :=
      continuousAt_const.sub ((continuousAt_id.add continuousAt_const).inv₀
        fun h : x + 1 = 0 => hx1 (by linarith))
    have hi : ∀ᶠ y in 𝓝 x, (y < -1 ↔ x < -1) := by
      rcases lt_or_gt_of_ne hx1 with h | h
      · exact (eventually_lt_nhds h).mono fun y hy => iff_of_true hy h
      · exact (eventually_gt_nhds h).mono fun y hy => iff_of_false hy.not_gt h.not_gt
    have hall := (heights_const v k hxv).and
      ((hc.eventually (heights_const w k hxw')).and hi)
    obtain ⟨y, ⟨h1, h2, h3⟩, hyB⟩ := mem_closure_iff_nhds.1 (hB.dense_compl ℝ x) _ hall
    rw [← h1, ← h2, hd y hyB]
    simp only [h3]
  · rw [hv₁, marks_addZeros, Finite.mem_toFinset, mem_insert_iff] at h
    rw [hw₁, marks_addZeros, Finite.mem_toFinset]
    rcases h with h | h | ⟨y, hy, h⟩
    · exact Or.inr ⟨x, ⟨h, hx⟩, rfl⟩
    · exact absurd h (ne_of_gt hx)
    · have e : 1 - (x + 1)⁻¹ = y := by
        rw [← h, sub_add_cancel, inv_inv]; ring
      rw [e]
      have := hy.1
      rw [hw₁, marks_addZeros, Finite.mem_toFinset] at this
      exact this

end IGBlueprint.QTurn
