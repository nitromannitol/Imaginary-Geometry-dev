import IGBlueprint.Lib.N8_4FinMir
import IGBlueprint.Lib.N8_1FinKey

/-!
# Node 8.4: opening a neutral window at one point

`Gw`: a word with two cancelling marks inserted on one side at a point, moved so that the two marks open a
short window. `split_cp`: the chords of `w` are coupled with those of words that are `w`, moved, off a
short neutral window which the chords of `w` avoid.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (spots mem_spots heights_cum not_spot sign_ne lam_pos)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

theorem ordered_iff (w : Word) : w.ordered ↔ ∀ s, (w.atSide s).Pairwise
    (fun a b => s.sign * a.1 ≤ s.sign * b.1) ∧ ∀ m ∈ w.atSide s, 0 ≤ s.sign * m.1 := by
  constructor
  · intro hw s
    refine ⟨?_, N7_3Fin.signs hw s⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    cases s
    · have := hw.1 (show (⟨i, hi⟩ : Fin w.left.length) ≤ ⟨j, hj⟩ from hij.le)
      simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff]
      exact this
    · have := hw.2.2.1 (show (⟨i, hi⟩ : Fin w.right.length) ≤ ⟨j, hj⟩ from hij.le)
      simp only [Side.sign, one_mul]
      exact this
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · rcases eq_or_lt_of_le hij with rfl | h1
      · exact le_rfl
      · have := List.pairwise_iff_getElem.1 (h .left).1 i.1 j.1 i.2 j.2 h1
        simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff] at this
        exact this
    · have := (h .left).2 _ (List.get_mem w.left i)
      simp only [Side.sign, neg_mul, one_mul] at this
      exact neg_nonneg.1 this
    · rcases eq_or_lt_of_le hij with rfl | h1
      · exact le_rfl
      · have := List.pairwise_iff_getElem.1 (h .right).1 i.1 j.1 i.2 j.2 h1
        simp only [Side.sign, one_mul] at this
        exact this
    · have := (h .right).2 _ (List.get_mem w.right i)
      simp only [Side.sign, one_mul] at this
      exact this

/-- The marks before and after a point. -/
def lo (σ : Side) (y : ℝ) (l : Marks) : Marks := l.filter fun m => decide (σ.sign * m.1 < σ.sign * y)
def hi (σ : Side) (y : ℝ) (l : Marks) : Marks := l.filter fun m => !decide (σ.sign * m.1 < σ.sign * y)

/-- The labels of the marks with the two inserted marks. -/
def lb (σ : Side) (y β : ℝ) (w : Word) (s : Side) : List ((ℝ ⊕ Bool) × ℝ) :=
  if s = σ then (lo σ y (w.atSide s)).map (fun m => (.inl m.1, m.2)) ++ (.inr false, β) :: (.inr true, -β) ::
    (hi σ y (w.atSide s)).map (fun m => (.inl m.1, m.2))
  else (w.atSide s).map fun m => (.inl m.1, m.2)

/-- The places of the labels. -/
def pl (T : ℝ → ℝ) (n t : ℝ) : ℝ ⊕ Bool → ℝ
  | .inl m => T m
  | .inr false => n
  | .inr true => t

def Gw (σ : Side) (y β : ℝ) (w : Word) (T : ℝ → ℝ) (n t : ℝ) : Word :=
  ⟨(lb σ y β w .left).map fun e => (pl T n t e.1, e.2), (lb σ y β w .right).map fun e => (pl T n t e.1, e.2)⟩

variable {k : ℝ} {σ : Side} {y β : ℝ} {w : Word}

theorem Gw_side (T : ℝ → ℝ) (n t : ℝ) (s : Side) :
    (Gw σ y β w T n t).atSide s = (lb σ y β w s).map fun e => (pl T n t e.1, e.2) := by
  cases s <;> rfl

theorem lb_mem {s : Side} {m b : ℝ} : (Sum.inl m, b) ∈ lb σ y β w s ↔ (m, b) ∈ w.atSide s := by
  have h1 : ∀ l : Marks, (Sum.inl m, b) ∈ l.map (fun m : ℝ × ℝ => ((.inl m.1 : ℝ ⊕ Bool), m.2)) ↔
      (m, b) ∈ l := fun l => by
    simp only [List.mem_map, Prod.mk.injEq, Sum.inl.injEq, Prod.exists]
    constructor
    · rintro ⟨_, _, h, rfl, rfl⟩; exact h
    · exact fun h => ⟨_, _, h, rfl, rfl⟩
  unfold lb
  split_ifs
  · simp only [List.mem_append, List.mem_cons, h1, Prod.mk.injEq, reduceCtorEq, false_and, false_or]
    unfold lo hi
    simp only [List.mem_filter, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [← and_or_left]
    exact and_iff_left (em _)
  · exact h1 _

theorem Gw_cum {T : ℝ ≃o ℝ} (n t : ℝ) (s : Side) (r : ℝ) :
    (Gw σ y β w T n t).cum s r = (mvW T w).cum s r +
      if s = σ then (if |n| ≤ r then β else 0) - (if |t| ≤ r then β else 0) else 0 := by
  rw [N14_1.cum_list', N14_1.cum_list', Gw_side, mvW_atSide, mvM, List.map_map, List.map_map]
  by_cases h : s = σ
  · subst h
    unfold lb
    simp only [ite_true, List.map_append, List.map_cons, List.map_map, List.sum_append, List.sum_cons,
      Function.comp_def, pl]
    have key : ∀ l : Marks, ((lo s y l).map fun m => if |T m.1| ≤ r then m.2 else 0).sum +
        ((hi s y l).map fun m => if |T m.1| ≤ r then m.2 else 0).sum =
        (l.map fun m => if |T m.1| ≤ r then m.2 else 0).sum := by
      intro l
      unfold lo hi
      induction l with
      | nil => simp
      | cons a l ih =>
        by_cases ha : s.sign * a.1 < s.sign * y
        · simp only [List.filter_cons, ha, decide_true, ite_true, Bool.not_true, Bool.false_eq_true,
            ite_false, List.map_cons, List.sum_cons]
          rw [← ih]; ring
        · simp only [List.filter_cons, ha, decide_false, ite_true, Bool.not_false, Bool.false_eq_true,
            ite_false, List.map_cons, List.sum_cons]
          rw [← ih]; ring
    rw [← key (w.atSide s)]
    split_ifs <;> ring
  · unfold lb
    simp only [ite_eq_right h, List.map_map, Function.comp_def, pl, add_zero]

/-- The word with the opened window is ordered. -/
theorem Gw_ordered (hw : w.ordered) {T : ℝ ≃o ℝ} (h0 : T 0 = 0) {n t : ℝ} (hn : 0 ≤ σ.sign * n)
    (hnt : σ.sign * n ≤ σ.sign * t) (h1 : ∀ m ∈ lo σ y (w.atSide σ), σ.sign * T m.1 ≤ σ.sign * n)
    (h2 : ∀ m ∈ hi σ y (w.atSide σ), σ.sign * t ≤ σ.sign * T m.1) : (Gw σ y β w T n t).ordered := by
  have hm := (ordered_iff _).1 (mvW_ordered (T := T) h0 hw)
  rw [ordered_iff]
  intro s
  rw [Gw_side]
  have hs := hm s
  rw [mvW_atSide, mvM] at hs
  by_cases h : s = σ
  · subst h
    unfold lb
    simp only [ite_true, List.map_append, List.map_cons, List.map_map, Function.comp_def, pl]
    have hsl : ∀ {p : ℝ × ℝ → Bool}, (((w.atSide s).filter p).map fun m => (T m.1, m.2)).Pairwise
        fun a b => s.sign * a.1 ≤ s.sign * b.1 := fun {p} =>
      hs.1.sublist ((List.filter_sublist (p := p) (l := w.atSide s)).map _)
    refine ⟨List.pairwise_append.2 ⟨hsl, List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, hsl⟩⟩, ?_⟩, ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hnt
      · obtain ⟨m, hm', rfl⟩ := List.mem_map.1 ha
        exact hnt.trans (h2 m hm')
    · intro a ha
      obtain ⟨m, hm', rfl⟩ := List.mem_map.1 ha
      exact h2 m hm'
    · intro a ha b hb
      obtain ⟨m, hm', rfl⟩ := List.mem_map.1 ha
      rcases List.mem_cons.1 hb with rfl | hb
      · exact h1 m hm'
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (h1 m hm').trans hnt
      · obtain ⟨m', hm'', rfl⟩ := List.mem_map.1 hb
        exact (h1 m hm').trans (hnt.trans (h2 m' hm''))
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨m, hm', rfl⟩ := List.mem_map.1 ha
        exact hs.2 _ (List.mem_map.2 ⟨m, (List.mem_filter.1 hm').1, rfl⟩)
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hn
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hn.trans hnt
      · obtain ⟨m, hm', rfl⟩ := List.mem_map.1 ha
        exact hs.2 _ (List.mem_map.2 ⟨m, (List.mem_filter.1 hm').1, rfl⟩)
  · unfold lb
    simp only [ite_eq_right h, List.map_map, Function.comp_def, pl]
    exact hs

theorem Gw_position {T : ℝ → ℝ} (h0 : T 0 = 0) (n t : ℝ) (s : Side) (i : ℕ) :
    position (Gw σ y β w T n t) s i = pl T n t ((lb σ y β w s).getD i (.inl 0, 0)).1 := by
  unfold position
  rw [Gw_side]
  rcases lt_or_ge i (lb σ y β w s).length with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using h), List.getD_eq_default _ _ h]
    exact h0.symm

end IGBlueprint.Lib.N8_4Fin
