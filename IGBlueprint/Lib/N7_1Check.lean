import IGBlueprint.Lib.N7_1Heights
import IGBlueprint.Lib.N6_3Init

/-!
# Node 7.1: the reversed word of a legal word is legal

`w.check` puts the mark `-x⁻¹` for each nonzero mark `x` of the other side, with the opposite
weight, behind a mark at `0` carrying the whole weight of that side. Its cumulative at radius `r`
is the cumulative of `w` on the marks with `x = 0` or `r < |x|⁻¹`, which is a cumulative of `w` at
a suitable radius `s` (`exists_cut`). So legality passes to `w.check` (`legal_check`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N7_1K

open IGBlueprint IGBlueprint.Lib

/-! ### Order through pairwise relations -/

theorem antitone_iff (l : Marks) :
    Antitone (fun i : Fin l.length => (l.get i).1) ↔ l.Pairwise (fun a b => b.1 ≤ a.1) := by
  rw [List.pairwise_iff_get]
  constructor
  · intro h i j hij
    exact h hij.le
  · intro h i j hij
    rcases hij.lt_or_eq with h' | rfl
    · exact h i j h'
    · exact le_rfl

theorem monotone_iff (l : Marks) :
    Monotone (fun i : Fin l.length => (l.get i).1) ↔ l.Pairwise (fun a b => a.1 ≤ b.1) := by
  rw [List.pairwise_iff_get]
  constructor
  · intro h i j hij
    exact h hij.le
  · intro h i j hij
    rcases hij.lt_or_eq with h' | rfl
    · exact h i j h'
    · exact le_rfl

theorem forall_get (l : Marks) (p : ℝ → Prop) :
    (∀ i : Fin l.length, p (l.get i).1) ↔ ∀ m ∈ l, p m.1 := by
  constructor
  · intro h m hm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hm
    exact h i
  · intro h i
    exact h _ (List.get_mem l i)

theorem ordered_iff (w : Word) : w.ordered ↔
    (w.left.Pairwise (fun a b => b.1 ≤ a.1) ∧ ∀ m ∈ w.left, m.1 ≤ 0) ∧
      (w.right.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ m ∈ w.right, 0 ≤ m.1) := by
  unfold Word.ordered InteractingSLE.IsOrderedForceWord
  constructor
  · rintro ⟨a, b, c, d⟩
    exact ⟨⟨(antitone_iff _).1 a, (forall_get w.left (· ≤ 0)).1 b⟩, (monotone_iff _).1 c,
      (forall_get w.right (0 ≤ ·)).1 d⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨(antitone_iff _).2 a, (forall_get w.left (· ≤ 0)).2 b, (monotone_iff _).2 c,
      (forall_get w.right (0 ≤ ·)).2 d⟩

/-! ### The reversed word is ordered -/

theorem check_left (w : Word) (hR : w.right.Pairwise (fun a b => a.1 ≤ b.1))
    (hR0 : ∀ m ∈ w.right, 0 ≤ m.1) :
    (w.checkSide .right).Pairwise (fun a b => b.1 ≤ a.1) ∧ ∀ m ∈ w.checkSide .right, m.1 ≤ 0 := by
  have hpos : ∀ m ∈ (w.atSide .right).filter (fun m => m.1 ≠ 0), 0 < m.1 := fun m hm => by
    rw [List.mem_filter] at hm
    exact lt_of_le_of_ne (hR0 m hm.1) (Ne.symm (of_decide_eq_true hm.2))
  have hmem : ∀ m ∈ (((w.atSide .right).filter (fun m => m.1 ≠ 0)).reverse.map
      fun m => (-(m.1)⁻¹, -m.2)), m.1 ≤ 0 := fun m hm => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_reverse] at ha
    exact neg_nonpos.2 (inv_nonneg.2 (hpos a ha).le)
  have hpw : (((w.atSide .right).filter (fun m => m.1 ≠ 0)).reverse.map
      fun m => (-(m.1)⁻¹, -m.2)).Pairwise (fun a b => b.1 ≤ a.1) := by
    rw [List.pairwise_map, List.pairwise_reverse]
    refine ((hR.filter _).imp_of_mem fun {a b} ha hb hab => ?_)
    exact neg_le_neg (inv_anti₀ (hpos a ha) hab)
  refine ⟨List.pairwise_cons.2 ⟨fun b hb => hmem b hb, hpw⟩, fun m hm => ?_⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact le_rfl
  · exact hmem m hm

theorem check_right (w : Word) (hL : w.left.Pairwise (fun a b => b.1 ≤ a.1))
    (hL0 : ∀ m ∈ w.left, m.1 ≤ 0) :
    (w.checkSide .left).Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ m ∈ w.checkSide .left, 0 ≤ m.1 := by
  have hneg : ∀ m ∈ (w.atSide .left).filter (fun m => m.1 ≠ 0), m.1 < 0 := fun m hm => by
    rw [List.mem_filter] at hm
    exact lt_of_le_of_ne (hL0 m hm.1) (of_decide_eq_true hm.2)
  have hmem : ∀ m ∈ (((w.atSide .left).filter (fun m => m.1 ≠ 0)).reverse.map
      fun m => (-(m.1)⁻¹, -m.2)), 0 ≤ m.1 := fun m hm => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    rw [List.mem_reverse] at ha
    exact neg_nonneg.2 (inv_nonpos.2 (hneg a ha).le)
  have hpw : (((w.atSide .left).filter (fun m => m.1 ≠ 0)).reverse.map
      fun m => (-(m.1)⁻¹, -m.2)).Pairwise (fun a b => a.1 ≤ b.1) := by
    rw [List.pairwise_map, List.pairwise_reverse]
    refine ((hL.filter _).imp_of_mem fun {a b} ha hb hab => ?_)
    have ha' := hneg a ha
    have hb' := hneg b hb
    show -(b.1)⁻¹ ≤ -(a.1)⁻¹
    rw [neg_le_neg_iff, ← neg_le_neg_iff, ← inv_neg, ← inv_neg]
    exact inv_anti₀ (neg_pos.2 ha') (neg_le_neg hab)
  refine ⟨List.pairwise_cons.2 ⟨fun b hb => hmem b hb, hpw⟩, fun m hm => ?_⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact le_rfl
  · exact hmem m hm

theorem ordered_check {w : Word} (hw : w.ordered) : w.check.ordered := by
  rw [ordered_iff] at hw ⊢
  obtain ⟨⟨hL, hL0⟩, hR, hR0⟩ := hw
  exact ⟨check_left w hR hR0, check_right w hL hL0⟩

/-! ### The cumulatives of the reversed word -/

theorem cum_checkSide (w : Word) (t : Side) {r : ℝ} (hr : 0 ≤ r) :
    ((w.checkSide t).map fun p => if |p.1| ≤ r then p.2 else 0).sum =
      ((w.atSide t).map fun m => if m.1 = 0 ∨ r < |m.1|⁻¹ then m.2 else 0).sum := by
  unfold Word.checkSide
  rw [List.map_cons, List.sum_cons, N7_1H.sum_tail, abs_zero, if_pos hr,
    show w.total t = ((w.atSide t).map Prod.snd).sum from N7_1H.total_eq w t,
    ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  by_cases h0 : m.1 = 0
  · simp [h0]
  · have ha : |(-(m.1)⁻¹)| = |m.1|⁻¹ := by rw [abs_neg, abs_inv]
    simp only [ne_eq, h0, not_false_eq_true, if_true, ha, false_or]
    by_cases h : |m.1|⁻¹ ≤ r
    · rw [if_pos h, if_neg (not_lt.2 h)]
      ring
    · rw [if_neg h, if_pos (lt_of_not_ge h)]
      ring

/-- **A radius of `w` reading the marks seen by the reversed word at radius `r`.** -/
theorem exists_cut (l : Marks) {r : ℝ} (hr : 0 ≤ r) :
    ∃ s, 0 ≤ s ∧ ∀ m ∈ l, (|m.1| ≤ s ↔ m.1 = 0 ∨ r < |m.1|⁻¹) := by
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨(l.map fun m => |m.1|).sum, List.sum_nonneg fun x hx => ?_, fun m hm => ?_⟩
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _
    · have h1 : |m.1| ≤ (l.map fun m => |m.1|).sum :=
        List.single_le_sum (fun x hx => by
          obtain ⟨m, -, rfl⟩ := List.mem_map.1 hx
          exact abs_nonneg _) _ (List.mem_map.2 ⟨m, hm, rfl⟩)
      refine ⟨fun _ => ?_, fun _ => h1⟩
      by_cases h0 : m.1 = 0
      · exact Or.inl h0
      · exact Or.inr (inv_pos.2 (abs_pos.2 h0))
  · have hri : 0 < r⁻¹ := inv_pos.2 hr
    have hpos : ∀ᶠ s in 𝓝[<] r⁻¹, 0 < s :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hri) fun s hs => hs.1
    have hall : ∀ m ∈ l, ∀ᶠ s in 𝓝[<] r⁻¹, (|m.1| ≤ s ↔ m.1 = 0 ∨ r < |m.1|⁻¹) := by
      intro m _
      by_cases h0 : m.1 = 0
      · filter_upwards [hpos] with s hs
        simp [h0, hs.le]
      · have ha : 0 < |m.1| := abs_pos.2 h0
        have key : r < |m.1|⁻¹ ↔ |m.1| < r⁻¹ := lt_inv_comm₀ hr ha
        by_cases hlt : |m.1| < r⁻¹
        · filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
          simp only [h0, false_or, key, hlt, iff_true]
          exact hs.1.le
        · filter_upwards [self_mem_nhdsWithin] with s hs
          simp only [h0, false_or, key, hlt, iff_false, not_le]
          exact lt_of_lt_of_le hs (not_lt.1 hlt)
    have hev : ∀ᶠ s in 𝓝[<] r⁻¹, 0 < s ∧ ∀ m ∈ l, (|m.1| ≤ s ↔ m.1 = 0 ∨ r < |m.1|⁻¹) :=
      hpos.and ((Filter.eventually_all_finite l.finite_toSet).2 hall)
    obtain ⟨s, hs0, hs⟩ := hev.exists
    exact ⟨s, hs0.le, hs⟩

theorem cum_check (w : Word) (t : Side) {r : ℝ} (hr : 0 ≤ r) :
    ∃ s, 0 ≤ s ∧ w.check.cum t.opp r = w.cum t s := by
  obtain ⟨s, hs0, hs⟩ := exists_cut (w.atSide t) hr
  refine ⟨s, hs0, ?_⟩
  have e : w.check.atSide t.opp = w.checkSide t := by cases t <;> rfl
  rw [N6_3.cum_eq', N6_3.cum_eq', e, cum_checkSide w t hr]
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  by_cases h : |m.1| ≤ s
  · rw [if_pos h, if_pos ((hs m hm).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((hs m hm).2 h'))]

/-- **The reversed word of a legal word is legal.** -/
theorem legal_check {w : Word} (hw : w.legal) : w.check.legal := by
  refine ⟨ordered_check hw.1, fun t r hr => ?_⟩
  obtain ⟨s, hs0, e⟩ := cum_check w t.opp hr
  have ht : t.opp.opp = t := by cases t <;> rfl
  rw [ht] at e
  rw [e]
  exact hw.2 _ s hs0

end IGBlueprint.Lib.N7_1K
