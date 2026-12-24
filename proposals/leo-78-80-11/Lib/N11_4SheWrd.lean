import IGBlueprint.Lib.N11_4SqaWrd
import IGBlueprint.Lib.N61_1B

/-! # Node 11.4, the middle of a walk, `IdleStep`: the word of the fictitious chord

A pass along the wall `w` on the side `t` is looked at from the point `ρ` of the line. `exists_word`: a word which is ready, and which reads from the distance `δ` on:
on the side `t` the wall minus 2; on the other side up to `ρ` minus the wall, and from `ρ` on `avoid k`. -/

set_option autoImplicit false
open Set Filter Topology
open scoped Real

noncomputable section

namespace IGBlueprint.Lib.N11_4She
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqa

/-- The marks in the order of the side. -/
theorem exists_sorted (s : Side) (l : Marks) : ∃ l' : Marks, l'.Pairwise (fun a b => s.sign * a.1 ≤ s.sign * b.1) ∧ l'.Perm l := by
  refine ⟨l.mergeSort fun a b => decide (s.sign * a.1 ≤ s.sign * b.1), ?_, List.mergeSort_perm _ _⟩
  refine (List.pairwise_mergeSort (fun a b c h1 h2 => ?_) (fun a b => ?_) l).imp fun h => by simpa using h
  · simp only [decide_eq_true_eq] at *; exact h1.trans h2
  · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _

/-- A word from two lists of positions `> 0`. -/
theorem word_of (M : Side → Marks) (h : ∀ s, ∀ m ∈ M s, 0 < s.sign * m.1) : ∃ d : Word, d.ready ∧ (∀ s, (d.atSide s).length = (M s).length) ∧
    (∀ s r, d.cum s r = ((M s).map fun m => if s.sign * m.1 ≤ r then m.2 else 0).sum) ∧ ∀ v, v ∈ d.marks ↔ v = 0 ∨ ∃ s, ∃ m ∈ M s, m.1 = v := by
  choose L h1 h2 using fun s => exists_sorted s (M s)
  let d : Word := ⟨L .left, L .right⟩
  have hL : ∀ s, d.atSide s = L s := fun s => by cases s <;> rfl
  have ho : d.ordered := (ordered_iff d).2 fun s => by
    rw [hL]; exact ⟨h1 s, fun a ha => (h s a ((h2 s).mem_iff.1 ha)).le⟩
  have hc : ∀ s r, d.cum s r = ((M s).map fun m => if s.sign * m.1 ≤ r then m.2 else 0).sum := fun s r => by
    rw [N7_3Fin.cum_eq ho, hL]
    exact ((h2 s).map _).sum_eq
  refine ⟨d, N61_1.ready_of ho fun s => ?_, fun s => by rw [hL]; exact (h2 s).length_eq, hc, fun v => ?_⟩
  · rw [hc, List.sum_eq_zero]
    · norm_num
    · intro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact ite_eq_right (not_le.2 (h s m hm))
  · rw [mem_marks']
    refine or_congr_right (exists_congr fun s => ?_)
    rw [hL]
    exact exists_congr fun m => and_congr_left fun _ => (h2 s).mem_iff

/-! ### The wall as a sum over its list -/

theorem val_list (w : Wall) (r : ℝ) : w.val r = w.bottom + (w.steps.map fun m => if m.1 ≤ r then m.2 else 0).sum := by
  unfold Wall.val
  congr 1
  exact Fin.sum_univ_fun_getElem w.steps fun m => if m.1 ≤ r then m.2 else 0

/-- The value of the wall just before `r`. -/
def pre (w : Wall) (r : ℝ) : ℝ := w.bottom + (w.steps.map fun m => if m.1 < r then m.2 else 0).sum

theorem pre_eq {w : Wall} {r : ℝ} (h : ∀ m ∈ w.steps, m.1 ≠ r) : pre w r = w.val r := by
  rw [val_list, pre]
  congr 2
  exact List.map_congr_left fun m hm => if_congr ⟨le_of_lt, fun h1 => lt_of_le_of_ne h1 (h m hm)⟩ rfl rfl

theorem pre_val (w : Wall) {r : ℝ} (hr : 0 < r) : ∃ q, 0 ≤ q ∧ pre w r = w.val q := by
  have h : ∀ m ∈ w.steps, ∀ᶠ q in 𝓝[<] r, (m.1 ≤ q ↔ m.1 < r) := fun m _ => by
    rcases lt_or_ge m.1 r with h | h
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with q hq
      exact ⟨fun _ => h, fun _ => le_of_lt hq⟩
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact ⟨fun h1 => absurd (h1.trans_lt hq) (not_lt.2 h), fun h1 => absurd h1 (not_lt.2 h)⟩
  have h2 : ∀ᶠ q in 𝓝[<] r, ∀ m ∈ w.steps, (m.1 ≤ q ↔ m.1 < r) := (List.finite_toSet w.steps).eventually_all.2 h
  obtain ⟨q, hq, h0⟩ := (h2.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hr))).exists
  refine ⟨q, le_of_lt h0, ?_⟩
  rw [val_list, pre]
  congr 2
  exact List.map_congr_left fun m hm => if_congr (hq m hm).symm rfl rfl

/-! ### The word -/

/-- A sum over a filtered and moved list. -/
theorem sum_filter (l : Marks) (P : ℝ → Prop) [DecidablePred P] (g : ℝ → ℝ) (Q : ℝ → Prop) [DecidablePred Q] :
    (((l.filter fun m => P m.1).map fun m => (g m.1, m.2)).map fun m : ℝ × ℝ => if Q m.1 then m.2 else 0).sum =
      (l.map fun m => if P m.1 ∧ Q (g m.1) then m.2 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a.1
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [List.map_cons, List.sum_cons, ih, h, true_and]
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [List.map_cons, List.sum_cons, ih, h, false_and, ite_false, zero_add]

theorem sum_add (l : Marks) (F G H : ℝ → ℝ → ℝ) (h : ∀ m ∈ l, F m.1 m.2 + G m.1 m.2 = H m.1 m.2) :
    (l.map fun m => F m.1 m.2).sum + (l.map fun m => G m.1 m.2).sum = (l.map fun m => H m.1 m.2).sum := by
  rw [← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left h)

theorem abs_two {a b c B : ℝ} (hc : c = a - b) (ha : |a| ≤ B) (hb : |b| ≤ B) : |c| ≤ 2 * B := by
  rw [hc]
  have := abs_sub a b
  linarith

/-- **The word.** -/
theorem exists_word {w : Wall} (hw : w.valid) {n : ℕ} {B : ℝ} (hb : w.bounded n B) (k : ℝ) (t : Side) {ρ δ : ℝ} (h0 : 0 < δ) (h1 : δ < ρ) :
    ∃ d : Word, d.ready ∧ (∀ s, (d.atSide s).length ≤ n + 2) ∧ (∀ s r, 0 ≤ r → |d.cum s r| ≤ 2 * B + 2 + |avoid k|) ∧
      (∀ v ∈ d.marks, v ≠ 0 → v = t.sign * δ ∨ v = t.opp.sign * δ ∨ v = t.opp.sign * ρ ∨ ∃ i, v = t.sign * (w.pos i - ρ)) ∧
      t.opp.sign * ρ ∈ d.marks ∧ (∀ i, t.sign * (w.pos i - ρ) ∈ d.marks) ∧
      (∀ r, δ ≤ r → d.cum t r = w.val (ρ + r) - 2) ∧
      (∀ r, δ ≤ r → r < ρ → (∀ i, ρ - r ≠ w.pos i) → d.cum t.opp r = -w.val (ρ - r)) ∧ ∀ r, ρ ≤ r → d.cum t.opp r = avoid k := by
  have p0 : ∀ m ∈ w.steps, 0 < m.1 := ((N7_3Fin.valid_iff w).1 hw).2
  have ρ0 := h0.trans h1
  have so : t.opp.sign = -t.sign := by cases t <;> simp [Side.sign, Side.opp]
  have ne : t.opp ≠ t := by cases t <;> decide
  let L₁ : Marks := (t.sign * δ, w.val ρ - 2) :: (w.steps.filter fun m => ρ < m.1).map fun m => (t.sign * (m.1 - ρ), m.2)
  let L₂ : Marks := (t.opp.sign * δ, -pre w ρ) :: (t.opp.sign * ρ, avoid k + w.bottom) ::
    (w.steps.filter fun m => m.1 < ρ).map fun m => (t.opp.sign * (ρ - m.1), m.2)
  let M : Side → Marks := fun s => if s = t then L₁ else L₂
  have M1 : M t = L₁ := ite_eq_left rfl
  have M2 : M t.opp = L₂ := ite_eq_right ne
  have two : ∀ {P : Side → Prop}, P t → P t.opp → ∀ s, P s := fun h h' s => by
    by_cases e : s = t
    · exact e ▸ h
    · have : s = t.opp := by cases s <;> cases t <;> simp_all [Side.opp]
      exact this ▸ h'
  obtain ⟨d, d1, d2, d3, d4⟩ := word_of M (two (P := fun s => ∀ m ∈ M s, 0 < s.sign * m.1)
    (by
      rw [M1]
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · show 0 < t.sign * (t.sign * δ); rwa [sg_back]
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
        have := (List.mem_filter.1 hm').2
        show 0 < t.sign * (t.sign * (m'.1 - ρ)); rw [sg_back]
        exact sub_pos.2 (by simpa using this))
    (by
      rw [M2]
      intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · show 0 < t.opp.sign * (t.opp.sign * δ); rwa [sg_back]
      rcases List.mem_cons.1 hm with rfl | hm
      · show 0 < t.opp.sign * (t.opp.sign * ρ); rwa [sg_back]
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
        have := (List.mem_filter.1 hm').2
        show 0 < t.opp.sign * (t.opp.sign * (ρ - m'.1)); rw [sg_back]
        exact sub_pos.2 (by simpa using this)))
  -- the sums
  have c1 : ∀ r, d.cum t r = (if δ ≤ r then w.val ρ - 2 else 0) + (w.steps.map fun m => if ρ < m.1 ∧ m.1 - ρ ≤ r then m.2 else 0).sum := fun r => by
    rw [d3, M1]
    show ((fun m : ℝ × ℝ => if t.sign * m.1 ≤ r then m.2 else 0) (t.sign * δ, w.val ρ - 2) :: List.map _ _).sum = _
    rw [List.sum_cons]
    have h := sum_filter w.steps (fun x => ρ < x) (fun x => t.sign * (x - ρ)) (fun x => t.sign * x ≤ r)
    simp only [sg_back] at h ⊢
    exact congrArg _ h
  have c2 : ∀ r, d.cum t.opp r = (if δ ≤ r then -pre w ρ else 0) + ((if ρ ≤ r then avoid k + w.bottom else 0) +
      (w.steps.map fun m => if m.1 < ρ ∧ ρ - m.1 ≤ r then m.2 else 0).sum) := fun r => by
    rw [d3, M2]
    show ((fun m : ℝ × ℝ => if t.opp.sign * m.1 ≤ r then m.2 else 0) (t.opp.sign * δ, -pre w ρ) ::
      (fun m : ℝ × ℝ => if t.opp.sign * m.1 ≤ r then m.2 else 0) (t.opp.sign * ρ, avoid k + w.bottom) :: List.map _ _).sum = _
    rw [List.sum_cons, List.sum_cons]
    have h := sum_filter w.steps (fun x => x < ρ) (fun x => t.opp.sign * (ρ - x)) (fun x => t.opp.sign * x ≤ r)
    simp only [sg_back] at h ⊢
    exact congrArg _ (congrArg _ h)
  have s1 : ∀ r, 0 ≤ r → (w.steps.map fun m => if ρ < m.1 ∧ m.1 - ρ ≤ r then m.2 else 0).sum = w.val (ρ + r) - w.val ρ := fun r hr => by
    have h := sum_add w.steps (fun a b => if a ≤ ρ then b else 0) (fun a b => if ρ < a ∧ a - ρ ≤ r then b else 0) (fun a b => if a ≤ ρ + r then b else 0)
      fun m _ => by
        by_cases h1 : m.1 ≤ ρ
        · have h2 : m.1 ≤ ρ + r := by linarith
          simp [h1, h2, not_lt.2 h1]
        · have h3 : m.1 - ρ ≤ r ↔ m.1 ≤ ρ + r := by constructor <;> intro h <;> linarith
          simp [h1, not_le.1 h1, h3]
    rw [val_list, val_list]; linarith
  have s2 : ∀ r, 0 ≤ r → (w.steps.map fun m => if m.1 < ρ ∧ ρ - m.1 ≤ r then m.2 else 0).sum = pre w ρ - pre w (ρ - r) := fun r hr => by
    have h := sum_add w.steps (fun a b => if a < ρ - r then b else 0) (fun a b => if a < ρ ∧ ρ - a ≤ r then b else 0) (fun a b => if a < ρ then b else 0)
      fun m _ => by
        by_cases h1 : m.1 < ρ - r
        · have h2 : m.1 < ρ := by linarith
          have h3 : ¬ ρ - m.1 ≤ r := by linarith
          simp [h1, h2, h3]
        · have h3 : ρ - m.1 ≤ r := by linarith
          simp [h1, h3]
    unfold pre; linarith
  have e0 : ∀ r, ρ ≤ r → pre w (ρ - r) = w.bottom := fun r hr => by
    unfold pre
    rw [List.sum_eq_zero, add_zero]
    intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
    exact ite_eq_right (by linarith [p0 m hm])
  have r1 : ∀ r, δ ≤ r → d.cum t r = w.val (ρ + r) - 2 := fun r hr => by
    rw [c1, ite_eq_left hr, s1 r (h0.le.trans hr)]; ring
  have r2 : ∀ r, δ ≤ r → r < ρ → d.cum t.opp r = -pre w (ρ - r) := fun r hr hr' => by
    rw [c2, ite_eq_left hr, ite_eq_right (not_le.2 hr'), s2 r (h0.le.trans hr)]; ring
  have r3 : ∀ r, ρ ≤ r → d.cum t.opp r = avoid k := fun r hr => by
    rw [c2, ite_eq_left (h1.le.trans hr), ite_eq_left hr, s2 r (ρ0.le.trans hr), e0 r hr]; ring
  have bp : ∀ r, 0 < r → |pre w r| ≤ B := fun r hr => by
    obtain ⟨q, hq, e⟩ := pre_val w hr
    rw [e]; exact hb.2 q hq
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hb.2 0 le_rfl)
  have A0 := abs_nonneg (avoid k)
  refine ⟨d, d1, ?_, ?_, ?_, (d4 _).2 (.inr ⟨t.opp, _, by rw [M2]; exact List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩), fun i => (d4 _).2 ?_, r1, fun r hr hr' hi => ?_, r3⟩
  · refine two (P := fun s => (d.atSide s).length ≤ n + 2) ?_ ?_
    · rw [d2, M1]
      have := List.length_filter_le (fun m : ℝ × ℝ => decide (ρ < m.1)) w.steps
      have := hb.1
      simp only [L₁, List.length_cons, List.length_map]; omega
    · rw [d2, M2]
      have := List.length_filter_le (fun m : ℝ × ℝ => decide (m.1 < ρ)) w.steps
      have := hb.1
      simp only [L₂, List.length_cons, List.length_map]; omega
  · refine two (P := fun s => ∀ r, 0 ≤ r → |d.cum s r| ≤ 2 * B + 2 + |avoid k|) (fun r hr => ?_) fun r hr => ?_
    · rcases le_or_gt δ r with h | h
      · rw [r1 r h]
        have h2 := abs_le.1 (hb.2 (ρ + r) (by linarith))
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [c1, ite_eq_right (not_le.2 h), zero_add, s1 r hr]
        have := abs_two rfl (hb.2 (ρ + r) (by linarith)) (hb.2 ρ ρ0.le)
        linarith
    · rcases le_or_gt δ r with h | h
      · rcases lt_or_ge r ρ with h2 | h2
        · rw [r2 r h h2, abs_neg]
          have := bp (ρ - r) (by linarith)
          linarith
        · rw [r3 r h2]; linarith
      · rw [c2, ite_eq_right (not_le.2 h), ite_eq_right (by linarith), zero_add, zero_add, s2 r hr]
        have := abs_two rfl (bp ρ ρ0) (bp (ρ - r) (by linarith))
        linarith
  · intro v hv v0
    obtain ⟨s, hs⟩ := ((d4 v).1 hv).resolve_left v0
    revert hs
    refine two (P := fun s => (∃ m ∈ M s, m.1 = v) → _) ?_ ?_ s
    · rw [M1]
      rintro ⟨m, hm, rfl⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inl rfl
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
        obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_filter.1 hm').1
        exact .inr (.inr (.inr ⟨i, by show _ = t.sign * ((w.steps.get i).1 - ρ); rw [hi]⟩))
    · rw [M2]
      rintro ⟨m, hm, rfl⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (.inl rfl)
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (.inr (.inl rfl))
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
        obtain ⟨i, hi⟩ := List.get_of_mem (List.mem_filter.1 hm').1
        refine .inr (.inr (.inr ⟨i, ?_⟩))
        show _ = t.sign * ((w.steps.get i).1 - ρ)
        rw [hi, so]; ring
  · have hm : w.steps.get i ∈ w.steps := List.get_mem _ _
    rcases lt_trichotomy (w.pos i) ρ with h | h | h
    · refine .inr ⟨t.opp, (t.opp.sign * (ρ - w.pos i), w.diff i), ?_, by rw [so]; ring⟩
      rw [M2]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm, decide_eq_true h⟩, rfl⟩))
    · exact .inl (by rw [h, sub_self, mul_zero])
    · refine .inr ⟨t, (t.sign * (w.pos i - ρ), w.diff i), ?_, rfl⟩
      rw [M1]
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm, decide_eq_true h⟩, rfl⟩)
  · rw [r2 r hr hr', pre_eq]
    intro m hm e
    obtain ⟨i, h2⟩ := List.get_of_mem hm
    exact hi i (by show _ = (w.steps.get i).1; rw [h2, e])

end IGBlueprint.Lib.N11_4She
