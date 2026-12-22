import IGBlueprint.Targets
import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N14_1Cum

/-!
# Node 35.3: weights of the marks of a word

* `wt`: the weight of the marks whose position satisfies a condition.
* `wt_down`: the weight of an initial group of marks is zero or a cumulative sum.
* `wt_left`, `wt_right`: on a branching word these weights lie between `-2` and `K-4`.
* `ordered_of`, `left_pairwise`, `right_pairwise`: the order of the marks on lists.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real Classical

namespace IGBlueprint.Lib.N35_3

theorem ite_iff {c d : Prop} {hc : Decidable c} {hd : Decidable d} (h : c ↔ d) (x y : ℝ) :
    @ite ℝ c hc x y = @ite ℝ d hd x y := by
  have h1 : c = d := propext h
  subst h1
  rw [Subsingleton.elim hc hd]

theorem ite_yes {c : Prop} {hc : Decidable c} (h : c) (x y : ℝ) : @ite ℝ c hc x y = x := by
  simp [h]

theorem ite_no {c : Prop} {hc : Decidable c} (h : ¬c) (x y : ℝ) : @ite ℝ c hc x y = y := by
  simp [h]

/-- The weight of the marks whose position satisfies `p`. -/
def wt (l : Marks) (p : ℝ → Prop) : ℝ := (l.map fun m => if p m.1 then m.2 else 0).sum

theorem wt_cons (m : ℝ × ℝ) (l : Marks) (p : ℝ → Prop) :
    wt (m :: l) p = (if p m.1 then m.2 else 0) + wt l p := by
  unfold wt
  rw [List.map_cons, List.sum_cons]

theorem wt_zero_cons (l : Marks) (p : ℝ → Prop) : wt ((0,0) :: l) p = wt l p := by
  rw [wt_cons, ite_self, zero_add]

theorem wt_congr {l : Marks} {p q : ℝ → Prop} (h : ∀ m ∈ l, (p m.1 ↔ q m.1)) :
    wt l p = wt l q := by
  unfold wt
  refine congrArg List.sum ?_
  exact List.map_congr_left fun m hm => ite_iff (h m hm) _ _

theorem wt_append (l l' : Marks) (p : ℝ → Prop) : wt (l ++ l') p = wt l p + wt l' p := by
  unfold wt
  rw [List.map_append, List.sum_append]

theorem wt_reverse (l : Marks) (p : ℝ → Prop) : wt l.reverse p = wt l p := by
  unfold wt
  rw [List.map_reverse, List.sum_reverse]

theorem wt_map (f : ℝ → ℝ) (l : Marks) (p : ℝ → Prop) :
    wt (l.map fun m => (f m.1, m.2)) p = wt l fun x => p (f x) := by
  unfold wt
  rw [List.map_map]
  rfl

theorem wt_filter (l : Marks) (q : ℝ × ℝ → Bool) (q' p : ℝ → Prop)
    (h : ∀ m, q m = true ↔ q' m.1) : wt (l.filter q) p = wt l fun x => q' x ∧ p x := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    rw [wt_cons]
    by_cases hq : q m = true
    · rw [List.filter_cons_of_pos hq, wt_cons, ih]
      congr 1
      exact ite_iff ⟨fun hp => ⟨(h m).1 hq, hp⟩, fun hp => hp.2⟩ _ _
    · rw [List.filter_cons_of_neg hq, ih, ite_no fun hc => hq ((h m).2 hc.1), zero_add]

theorem wt_false {l : Marks} {p : ℝ → Prop} (h : ∀ m ∈ l, ¬p m.1) : wt l p = 0 := by
  unfold wt
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
  exact ite_no (h m hm) _ _

theorem wt_true {l : Marks} {p : ℝ → Prop} (h : ∀ m ∈ l, p m.1) :
    wt l p = (l.map Prod.snd).sum := by
  unfold wt
  refine congrArg List.sum ?_
  exact List.map_congr_left fun m hm => ite_yes (h m hm) _ _

theorem wt_not (l : Marks) (p : ℝ → Prop) :
    wt l p + wt l (fun x => ¬p x) = (l.map Prod.snd).sum := by
  induction l with
  | nil => simp [wt]
  | cons m l ih =>
    rw [wt_cons, wt_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases hp : p m.1
    · rw [ite_yes hp, ite_no (not_not.2 hp)]
      ring
    · rw [ite_no hp, ite_yes hp]
      ring

theorem cum_wt (w : Word) (s : Side) (r : ℝ) :
    w.cum s r = wt (w.atSide s) fun x => |x| ≤ r := by
  rw [N14_1.cum_list']
  unfold wt
  exact congrArg List.sum (List.map_congr_left fun m _ => ite_iff Iff.rfl _ _)

/-- The weight of an initial group of marks is zero or a cumulative sum. -/
theorem wt_down (w : Word) (s : Side) (p : ℝ → Prop)
    (hp : ∀ m ∈ w.atSide s, ∀ m' ∈ w.atSide s, p m.1 → |m'.1| ≤ |m.1| → p m'.1) :
    wt (w.atSide s) p = 0 ∨ ∃ r, 0 ≤ r ∧ wt (w.atSide s) p = w.cum s r := by
  by_cases h : ∃ m ∈ w.atSide s, p m.1
  · right
    obtain ⟨m0, hm0, hp0⟩ := h
    have hne : ((w.atSide s).toFinset.filter fun m => p m.1).Nonempty :=
      ⟨m0, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hm0, hp0⟩⟩
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun m : ℝ × ℝ => |m.1|) hne
    rw [Finset.mem_filter, List.mem_toFinset] at hm
    refine ⟨|m.1|, abs_nonneg _, ?_⟩
    rw [cum_wt]
    exact wt_congr fun m' hm' =>
      ⟨fun hq => hmax m' (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hm', hq⟩),
        fun hq => hp m hm.1 m' hm' hm.2 hq⟩
  · left
    push Not at h
    exact wt_false h

theorem wt_bounds {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) (s : Side)
    (p : ℝ → Prop)
    (hp : ∀ m ∈ w.atSide s, ∀ m' ∈ w.atSide s, p m.1 → |m'.1| ≤ |m.1| → p m'.1) :
    -2 < wt (w.atSide s) p ∧ wt (w.atSide s) p < K-4 := by
  rcases wt_down w s p hp with h | ⟨r, hr, h⟩
  · rw [h]
    constructor <;> linarith
  · rw [h]
    exact ⟨hw.1.2 s r hr, hw.2 s r hr⟩

theorem wt_right {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) (p : ℝ → Prop)
    (hp : ∀ x y, 0 ≤ x → x ≤ y → p y → p x) :
    -2 < wt w.right p ∧ wt w.right p < K-4 := by
  refine wt_bounds hK hw .right p fun m hm m' hm' h1 h2 => ?_
  have a1 := N14_1.right_nonneg hw.1.1 hm
  have a2 := N14_1.right_nonneg hw.1.1 hm'
  rw [abs_of_nonneg a1, abs_of_nonneg a2] at h2
  exact hp _ _ a2 h2 h1

theorem wt_left {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) (p : ℝ → Prop)
    (hp : ∀ x y, x ≤ 0 → y ≤ x → p y → p x) :
    -2 < wt w.left p ∧ wt w.left p < K-4 := by
  refine wt_bounds hK hw .left p fun m hm m' hm' h1 h2 => ?_
  have a1 := N14_1.left_nonpos hw.1.1 hm
  have a2 := N14_1.left_nonpos hw.1.1 hm'
  rw [abs_of_nonpos a1, abs_of_nonpos a2] at h2
  exact hp _ _ a2 (by linarith) h1

theorem ordered_of {w : Word} (h1 : w.left.Pairwise fun a b => b.1 ≤ a.1)
    (h2 : ∀ m ∈ w.left, m.1 ≤ 0) (h3 : w.right.Pairwise fun a b => a.1 ≤ b.1)
    (h4 : ∀ m ∈ w.right, 0 ≤ m.1) : w.ordered := by
  refine ⟨fun i j hij => ?_, fun i => h2 _ (List.get_mem _ i), fun i j hij => ?_,
    fun i => h4 _ (List.get_mem _ i)⟩
  · rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.1 h1 i j hlt
  · rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_get.1 h3 i j hlt

theorem left_pairwise {w : Word} (hw : w.ordered) :
    w.left.Pairwise fun a b => b.1 ≤ a.1 :=
  List.pairwise_iff_get.2 fun _ _ hij => hw.1 hij.le

theorem right_pairwise {w : Word} (hw : w.ordered) :
    w.right.Pairwise fun a b => a.1 ≤ b.1 :=
  List.pairwise_iff_get.2 fun _ _ hij => hw.2.2.1 hij.le

end IGBlueprint.Lib.N35_3
