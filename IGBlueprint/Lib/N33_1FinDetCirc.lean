import IGBlueprint.Lib.N33_1FinDefs
import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N29_4

/-!
# Node 33.1: the circular word

`circularStep`: seen from an interior point, the filling word is a legal circular word of total `K - 6` and strength `0`.
Below the closing force the partial sums are partial sums of the right word, above it they are `K - 6` minus a partial
sum of the left word, and conversely for the sums from the other end.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real Classical

namespace IGBlueprint.Lib.N33_1FinDet

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin

/-- The sum of the weights of the marks satisfying `P`. -/
def pSum (l : Marks) (P : ℝ → Prop) : ℝ := (l.map fun p => if P p.1 then p.2 else 0).sum

theorem pSum_congr {l : Marks} {P Q : ℝ → Prop} (h : ∀ p ∈ l, P p.1 ↔ Q p.1) : pSum l P = pSum l Q := by
  unfold pSum
  congr 1
  exact List.map_congr_left fun p hp => if_congr (h p hp) rfl rfl

theorem pSum_add_not (l : Marks) (P : ℝ → Prop) : pSum l P + pSum l (fun x => ¬P x) = pSum l fun _ => True := by
  induction l with
  | nil => simp [pSum]
  | cons p l ih =>
    simp only [pSum, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : P p.1 <;> simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false] at ih ⊢ <;> linarith

theorem pSum_none {l : Marks} {P : ℝ → Prop} (h : ∀ p ∈ l, ¬P p.1) : pSum l P = 0 := by
  rw [pSum_congr (Q := fun _ => False) fun p hp => iff_false_intro (h p hp)]
  simp [pSum]

/-- A sum over the marks up to some distance is a partial sum of the word. -/
theorem pSum_lower {w : Word} {s : Side} {P : ℝ → Prop}
    (h : ∀ p ∈ w.atSide s, ∀ q ∈ w.atSide s, |p.1| ≤ |q.1| → P q.1 → P p.1) :
    pSum (w.atSide s) P = 0 ∨ ∃ r, 0 ≤ r ∧ pSum (w.atSide s) P = w.cum s r := by
  by_cases hne : ∃ p ∈ w.atSide s, P p.1
  · right
    have h1 : ((w.atSide s).toFinset.filter fun p => P p.1).Nonempty := by
      obtain ⟨p, hp, hP⟩ := hne
      exact ⟨p, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hp, hP⟩⟩
    obtain ⟨q, hq, hm⟩ := Finset.exists_max_image _ (fun p => |p.1|) h1
    rw [Finset.mem_filter, List.mem_toFinset] at hq
    refine ⟨|q.1|, abs_nonneg _, ?_⟩
    rw [N61_1.cum_eq]
    refine pSum_congr (Q := fun x => |x| ≤ |q.1|) fun p hp => ⟨fun hP => hm p (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hp, hP⟩),
      fun hle => h p hp q hq.1 hle hq.2⟩
  · left
    push Not at hne
    exact pSum_none hne

theorem pSum_true (w : Word) (s : Side) : pSum (w.atSide s) (fun _ => True) = w.total s := by
  unfold pSum Word.total
  simp only [ite_true, List.get_eq_getElem]
  exact (Fin.sum_univ_fun_getElem (w.atSide s) (fun p => p.2)).symm

/-- The angle of a real point, seen from `u`. -/
def loc (u : ℂ) (x : ℝ) : ℝ := 2 * (u - x).arg

theorem loc_mem {u : ℂ} (hu : u ∈ H) (x : ℝ) : loc u x ∈ Ico 0 (2 * π) := by
  have h : 0 < (u - x).im := by simpa using (show 0 < u.im from hu)
  have := N29_4.arg_mem_of_im_pos h
  exact ⟨by unfold loc; linarith [this.1], by unfold loc; linarith [this.2]⟩

theorem loc_mono {u : ℂ} (hu : u ∈ H) : Monotone (loc u) := by
  intro x y hxy
  have h0 : 0 < u.im := hu
  have h1 : ∀ x : ℝ, 0 < (u - x).im := fun x => by simpa using h0
  have h2 := N29_4.arg_sub_arg (h1 y) (h1 x)
  have h3 : 0 ≤ ((u - y) / (u - x)).arg := by
    rw [Complex.arg_nonneg_iff, Complex.div_im]
    have h4 : 0 < Complex.normSq (u - x) := Complex.normSq_pos.2 fun h => by
      have := h1 x; rw [h] at this; exact lt_irrefl _ this
    rw [← sub_div]
    refine div_nonneg ?_ h4.le
    simp only [Complex.sub_im, Complex.sub_re, Complex.ofReal_im, Complex.ofReal_re, sub_zero]
    nlinarith
  unfold loc
  linarith

section Data

variable (w : Word) (K : ℝ) (u : ℂ)

/-- The sum of the weights at the gaps satisfying `P`. -/
theorem circ_sum (P : ℝ → Prop) :
    (∑ i : (w.circular K u).Idx, if P ((w.circular K u).gap i) then (w.circular K u).ρ i else 0) =
      pSum (w.atSide .right) (fun x => P (loc u x - loc u 0)) + (if P (2 * π - loc u 0) then w.balance K else 0) +
        pSum (w.atSide .left) (fun x => P (loc u x + 2 * π - loc u 0)) := by
  have h1 : (∑ i : (w.circular K u).Idx, if P ((w.circular K u).gap i) then (w.circular K u).ρ i else 0) =
      ((w.circular K u).data.map fun d => if P (d.1 + 2 * π * (d.2.2 : ℝ) - (w.circular K u).w) then d.2.1 else 0).sum :=
    Fin.sum_univ_fun_getElem (w.circular K u).data
      (fun d => if P (d.1 + 2 * π * (d.2.2 : ℝ) - (w.circular K u).w) then d.2.1 else 0)
  rw [h1]
  simp only [Word.circular, List.map_append, List.sum_append, List.map_reverse, List.sum_reverse, List.map_map, List.map_cons,
    List.sum_cons, List.map_nil, List.sum_nil, Function.comp_def, Int.cast_zero, mul_zero, add_zero, ite_self, zero_add,
    fullTurn]
  rfl

theorem circ_total : (w.circular K u).total = K - 6 := by
  have h := circ_sum w K u fun _ => True
  simp only [ite_true] at h
  show ∑ i, (w.circular K u).ρ i = _
  rw [h, pSum_true, pSum_true, Word.balance]; ring

theorem circ_strength (hK : 0 < K) : (w.circular K u).strength K = 0 := by
  unfold CircleWord.strength
  rw [circ_total]
  have h1 := Real.sqrt_pos.2 hK
  have h2 := Real.mul_self_sqrt hK.le
  show 2 / √K - √K / 2 + _ = 0
  field_simp
  nlinarith

end Data

section Legal

variable {w : Word} {K : ℝ} {u : ℂ}

theorem nonpos_left (hw : w.ordered) {p : ℝ × ℝ} (hp : p ∈ w.left) : p.1 ≤ 0 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp; exact hw.2.1 i

theorem nonneg_right (hw : w.ordered) {p : ℝ × ℝ} (hp : p ∈ w.right) : 0 ≤ p.1 := by
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hp; exact hw.2.2.2 i

theorem circ_ordered (hw : w.ordered) (hu : u ∈ H) : (w.circular K u).ordered := by
  have hm := loc_mono hu
  have h0 := loc_mem hu
  have hl : ((0, 0) :: w.left).Pairwise fun a b : ℝ × ℝ => b.1 ≤ a.1 := by
    refine List.pairwise_cons.2 ⟨fun p hp => nonpos_left hw hp, ?_⟩
    exact List.pairwise_iff_get.2 fun i j hij => hw.1 hij.le
  have hr : ((0, 0) :: w.right).Pairwise fun a b : ℝ × ℝ => a.1 ≤ b.1 := by
    refine List.pairwise_cons.2 ⟨fun p hp => nonneg_right hw hp, ?_⟩
    exact List.pairwise_iff_get.2 fun i j hij => hw.2.2.1 hij.le
  have hl0 : ∀ p ∈ (0, 0) :: w.left, p.1 ≤ 0 := fun p hp => by
    rcases List.mem_cons.1 hp with rfl | h
    exacts [le_rfl, nonpos_left hw h]
  have hr0 : ∀ p ∈ (0, 0) :: w.right, 0 ≤ p.1 := fun p hp => by
    rcases List.mem_cons.1 hp with rfl | h
    exacts [le_rfl, nonneg_right hw h]
  constructor
  · have hp : (w.circular K u).data.Pairwise fun a b : ℝ × ℝ × ℤ =>
        a.1 + 2 * π * (a.2.2 : ℝ) - (w.circular K u).w ≤ b.1 + 2 * π * (b.2.2 : ℝ) - (w.circular K u).w := by
      show (_ ++ [_] ++ _ : List (ℝ × ℝ × ℤ)).Pairwise _
      rw [List.append_assoc, List.pairwise_append]
      refine ⟨List.pairwise_map.2 (hr.imp fun h => ?_), ?_, ?_⟩
      · have := hm h; unfold loc at this
        simp only [Int.cast_zero]; linarith
      · refine List.pairwise_cons.2 ⟨?_, List.pairwise_map.2 (List.pairwise_reverse.2 (hl.imp fun h => ?_))⟩
        · intro b hb
          obtain ⟨p, -, rfl⟩ := List.mem_map.1 hb
          have := (h0 p.1).1; unfold loc at this
          simp only [Int.cast_zero, fullTurn]; linarith
        · have := hm h; unfold loc at this
          simp only [Int.cast_zero]; linarith
      · intro a ha b hb
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
        have h1 := (h0 p.1).2; unfold loc at h1
        rcases List.mem_cons.1 hb with rfl | hb
        · simp only [Int.cast_zero, fullTurn]; linarith
        · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
          have h2 := (h0 q.1).1; unfold loc at h2
          simp only [Int.cast_zero, fullTurn]; linarith
    intro i j hij
    rcases hij.eq_or_lt with rfl | hij
    · exact le_rfl
    · exact List.pairwise_iff_get.1 hp i j hij
  · intro i
    have hi : (w.circular K u).data.get i ∈ (_ ++ [_] ++ _ : List (ℝ × ℝ × ℤ)) := List.get_mem _ i
    have h00 := h0 0
    show ((w.circular K u).data.get i).1 + 2 * π * (((w.circular K u).data.get i).2.2 : ℝ) - loc u 0 ∈ _
    generalize (w.circular K u).data.get i = d at hi ⊢
    rcases List.mem_append.1 hi with hi | hi
    · rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
        have h1 := h0 p.1
        have h2 := hm (hr0 p hp)
        show loc u p.1 + 2 * π * ((0 : ℤ) : ℝ) - loc u 0 ∈ _
        rw [Int.cast_zero, mul_zero, add_zero]
        exact ⟨sub_nonneg.2 h2, by linarith [h1.2, h00.1]⟩
      · obtain rfl := List.mem_singleton.1 hi
        show 2 * π + 2 * π * ((0 : ℤ) : ℝ) - loc u 0 ∈ _
        rw [Int.cast_zero, mul_zero, add_zero]
        exact ⟨by linarith [h00.2], by linarith [h00.1]⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
      have h1 := h0 p.1
      have h2 := hm (hl0 p (List.mem_reverse.1 hp))
      show loc u p.1 + 2 * π + 2 * π * ((0 : ℤ) : ℝ) - loc u 0 ∈ _
      rw [Int.cast_zero, mul_zero, add_zero]
      exact ⟨by linarith [h1.1, h00.2], by linarith⟩

/-- The bounds of a partial sum of a filling word. -/
theorem pSum_bounds (hK : 8 ≤ K) (hw : w.filling K) {s : Side} {P : ℝ → Prop}
    (h : ∀ p ∈ w.atSide s, ∀ q ∈ w.atSide s, |p.1| ≤ |q.1| → P q.1 → P p.1) :
    -2 < pSum (w.atSide s) P ∧ pSum (w.atSide s) P ≤ K / 2 - 4 := by
  rcases pSum_lower h with h | ⟨r, hr, h⟩
  · rw [h]; exact ⟨by norm_num, by linarith⟩
  · rw [h]; exact ⟨hw.1.2 s r hr, hw.2 s r hr⟩

theorem right_lower (hw : w.ordered) {P : ℝ → Prop} (hP : ∀ x y, x ≤ y → P y → P x) :
    ∀ p ∈ w.atSide .right, ∀ q ∈ w.atSide .right, |p.1| ≤ |q.1| → P q.1 → P p.1 := by
  intro p hp q hq h
  rw [N61_1.atSide_right] at hp hq
  rw [abs_of_nonneg (nonneg_right hw hp), abs_of_nonneg (nonneg_right hw hq)] at h
  exact hP _ _ h

theorem left_lower (hw : w.ordered) {P : ℝ → Prop} (hP : ∀ x y, y ≤ x → P y → P x) :
    ∀ p ∈ w.atSide .left, ∀ q ∈ w.atSide .left, |p.1| ≤ |q.1| → P q.1 → P p.1 := by
  intro p hp q hq h
  rw [N61_1.atSide_left] at hp hq
  rw [abs_of_nonpos (nonpos_left hw hp), abs_of_nonpos (nonpos_left hw hq)] at h
  exact hP _ _ (by linarith)

theorem circ_legal (hK : 8 ≤ K) (hw : w.filling K) (hu : u ∈ H) : (w.circular K u).legal := by
  refine ⟨circ_ordered hw.1.1 hu, fun x _ => ?_⟩
  have hm := loc_mono hu
  have h0 := loc_mem hu
  have ho := hw.1.1
  constructor
  · rw [circ_sum w K u fun y => y ≤ x]
    by_cases hx : 2 * π - loc u 0 ≤ x
    · rw [ite_eq_left hx, pSum_congr (Q := fun _ => True) fun p _ => iff_true_intro (by linarith [(h0 p.1).2]), pSum_true]
      have h1 := pSum_add_not (w.atSide .left) fun y => loc u y + 2 * π - loc u 0 ≤ x
      have h3 : ∀ a b : ℝ, b ≤ a → ¬loc u b + 2 * π - loc u 0 ≤ x → ¬loc u a + 2 * π - loc u 0 ≤ x :=
        fun a b hab h h' => h (by linarith [hm hab])
      have h2 := pSum_bounds (P := fun y => ¬loc u y + 2 * π - loc u 0 ≤ x) hK hw
        (left_lower (P := fun y => ¬loc u y + 2 * π - loc u 0 ≤ x) ho h3)
      rw [pSum_true] at h1
      unfold Word.balance
      linarith [h2.2]
    · rw [ite_eq_right hx, pSum_none (l := w.atSide .left) fun p _ h => hx (by linarith [(h0 p.1).1]), add_zero, add_zero]
      have h3 : ∀ a b : ℝ, a ≤ b → loc u b - loc u 0 ≤ x → loc u a - loc u 0 ≤ x :=
        fun a b hab h => by linarith [hm hab]
      exact (pSum_bounds (P := fun y => loc u y - loc u 0 ≤ x) hK hw
        (right_lower (P := fun y => loc u y - loc u 0 ≤ x) ho h3)).1
  · rw [circ_sum w K u fun y => x ≤ y]
    by_cases hx : x ≤ 2 * π - loc u 0
    · rw [ite_eq_left hx, pSum_congr (l := w.atSide .left) (Q := fun _ => True) fun p _ =>
        iff_true_intro (by linarith [(h0 p.1).1]), pSum_true]
      have h1 := pSum_add_not (w.atSide .right) fun y => x ≤ loc u y - loc u 0
      have h3 : ∀ a b : ℝ, a ≤ b → ¬x ≤ loc u b - loc u 0 → ¬x ≤ loc u a - loc u 0 :=
        fun a b hab h h' => h (by linarith [hm hab])
      have h2 := pSum_bounds (P := fun y => ¬x ≤ loc u y - loc u 0) hK hw
        (right_lower (P := fun y => ¬x ≤ loc u y - loc u 0) ho h3)
      rw [pSum_true] at h1
      unfold Word.balance
      linarith [h2.2]
    · rw [ite_eq_right hx, pSum_none (l := w.atSide .right) fun p _ h => hx (by linarith [(h0 p.1).2]), zero_add, zero_add]
      have h3 : ∀ a b : ℝ, b ≤ a → x ≤ loc u b + 2 * π - loc u 0 → x ≤ loc u a + 2 * π - loc u 0 :=
        fun a b hab h => by linarith [hm hab]
      exact (pSum_bounds (P := fun y => x ≤ loc u y + 2 * π - loc u 0) hK hw
        (left_lower (P := fun y => x ≤ loc u y + 2 * π - loc u 0) ho h3)).1

end Legal

/-- **Step 3: the circular word.** -/
theorem _root_.IGBlueprint.Lib.N33_1Fin.circularStep : CircularStep := fun {K w} hK hw u hu =>
  ⟨circ_legal hK hw hu, circ_total w K u, circ_strength w K u (by linarith)⟩

end IGBlueprint.Lib.N33_1FinDet
