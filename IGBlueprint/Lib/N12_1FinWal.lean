import IGBlueprint.Lib.N8_4FinDie

/-!
# Node 12.1: walls with given values

`exists_wall`: a step function with jumps in a finite set is the value of a wall. `md v y`: the wall
which agrees with `v` from `y` on and has the values `0` and `-1` replaced by `2` before `y`
(all nonpositive values are replaced).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N12_1Fin

open IGBlueprint
open IGBlueprint.Lib.N7_3Fin (valid_iff val_eq)

theorem val_const {u : Wall} {a b : ℝ} (hab : a ≤ b) (h : ∀ m ∈ u.steps, ¬ (a < m.1 ∧ m.1 ≤ b)) :
    u.val a = u.val b := by
  rw [val_eq, val_eq]
  congr 2
  refine List.map_congr_left fun m hm => if_congr ⟨fun h1 => h1.trans hab, fun h1 => ?_⟩ rfl rfl
  by_contra h2
  exact h m hm ⟨not_le.1 h2, h1⟩

theorem exists_wall (M : Finset ℝ) : (∀ m ∈ M, 0 < m) → ∀ f : ℝ → ℝ,
    (∀ a b, 0 ≤ a → a < b → (∀ m ∈ M, ¬ (a < m ∧ m ≤ b)) → f a = f b) →
    ∃ u : Wall, u.valid ∧ (∀ m ∈ u.steps, m.1 ∈ M) ∧ ∀ x, 0 ≤ x → u.val x = f x := by
  induction M using Finset.induction_on_max with
  | empty =>
    intro _ f hf
    refine ⟨Wall.constant (f 0), (valid_iff _).2 ⟨List.Pairwise.nil, by simp [Wall.constant]⟩,
      by simp [Wall.constant], fun x hx => ?_⟩
    rw [val_eq]
    simp only [Wall.constant, List.map_nil, List.sum_nil, add_zero]
    rcases hx.eq_or_lt with rfl | hx
    · rfl
    · exact hf 0 x le_rfl hx (by simp)
  | insert m M hmax ih =>
    intro hpos f hf
    have hm0 : 0 < m := hpos m (Finset.mem_insert_self _ _)
    obtain ⟨p, hp0, hpm, hpM⟩ : ∃ p, 0 ≤ p ∧ p < m ∧ ∀ m' ∈ M, m' ≤ p := by
      rcases M.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, le_rfl, hm0, by simp⟩
      · refine ⟨M.max' hne, ?_, hmax _ (M.max'_mem hne), fun m' h => M.le_max' _ h⟩
        exact (hpos _ (Finset.mem_insert_of_mem (M.max'_mem hne))).le
    have key : ∀ a b, 0 ≤ a → a ≤ b → b < m → (∀ m' ∈ M, ¬ (a < m' ∧ m' ≤ b)) → f a = f b := by
      intro a b ha hab hb h
      rcases hab.eq_or_lt with rfl | hab
      · rfl
      refine hf a b ha hab fun m' hm' h' => ?_
      rcases Finset.mem_insert.1 hm' with rfl | hm'
      · linarith [h'.2]
      · exact h m' hm' h'
    obtain ⟨u, hu, hu1, hu2⟩ := ih (fun m' h => hpos _ (Finset.mem_insert_of_mem h))
      (fun x => if x < m then f x else f p) (by
        intro a b ha hab h
        have hc : ∀ a, 0 ≤ a → a < m → (∀ m' ∈ M, m' ≤ a) → f a = f p := fun a ha ham h => by
          rcases le_total a p with h1 | h1
          · exact key a p ha h1 hpm fun m' hm' h' => by linarith [h m' hm', h'.1]
          · exact (key p a hp0 h1 ham fun m' hm' h' => by linarith [hpM m' hm', h'.1]).symm
        by_cases hb : b < m
        · simp only [hb, hab.trans hb, ite_true]
          exact key a b ha hab.le hb h
        · by_cases ha' : a < m
          · simp only [ha', hb, ite_true, ite_false]
            refine hc a ha ha' fun m' hm' => ?_
            by_contra h1
            exact h m' hm' ⟨not_le.1 h1, (hmax m' hm').le.trans (not_lt.1 hb)⟩
          · simp only [ha', hb, ite_false])
    rw [valid_iff] at hu
    refine ⟨⟨u.bottom, u.steps ++ [(m, f m - f p)]⟩, (valid_iff _).2 ⟨?_, ?_⟩, ?_, fun x hx => ?_⟩
    · refine List.pairwise_append.2 ⟨hu.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton.1 hb]
      exact hmax _ (hu1 a ha)
    · intro m' hm'
      rcases List.mem_append.1 hm' with h | h
      · exact hu.2 m' h
      · rw [List.mem_singleton.1 h]; exact hm0
    · intro m' hm'
      rcases List.mem_append.1 hm' with h | h
      · exact Finset.mem_insert_of_mem (hu1 m' h)
      · rw [List.mem_singleton.1 h]; exact Finset.mem_insert_self _ _
    · have h1 := hu2 x hx
      rw [val_eq] at h1 ⊢
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
        add_zero]
      rw [← add_assoc, h1]
      by_cases hxm : x < m
      · simp only [hxm, ite_true, ite_eq_right (not_le.2 hxm), add_zero]
      · have hmx := not_lt.1 hxm
        simp only [hxm, ite_false, ite_eq_left hmx]
        rw [add_sub_cancel]
        rcases hmx.eq_or_lt with rfl | hmx
        · rfl
        refine hf m x hm0.le hmx fun m' hm' h' => ?_
        rcases Finset.mem_insert.1 hm' with rfl | hm'
        · exact lt_irrefl _ h'.1
        · linarith [hmax m' hm', h'.1]

/-- Nonpositive values are replaced by `2`. -/
def lift2 (t : ℝ) : ℝ := if t ≤ 0 then 2 else t

theorem lift2_pos (t : ℝ) : 0 < lift2 t := by
  unfold lift2; split_ifs with h
  · norm_num
  · exact not_le.1 h

theorem lift2_eq {t : ℝ} (h : 0 < t) : lift2 t = t := ite_eq_right (not_le.2 h)

/-- The value of the modified wall. -/
def mdv (v : Wall) (y x : ℝ) : ℝ := if x < y then lift2 (v.val x) else v.val x

theorem exists_md {v : Wall} (hv : v.valid) {y : ℝ} (hy : 0 < y) :
    ∃ u : Wall, u.valid ∧ (∀ m ∈ u.steps, m.1 = y ∨ ∃ m' ∈ v.steps, m'.1 = m.1) ∧
      ∀ x, 0 ≤ x → u.val x = mdv v y x := by
  obtain ⟨u, h1, h2, h3⟩ := exists_wall (insert y (v.steps.map Prod.fst).toFinset) (fun m hm => by
      rcases Finset.mem_insert.1 hm with rfl | hm
      · exact hy
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hm)
        exact ((valid_iff v).1 hv).2 m' hm') (mdv v y) (fun a b ha hab h => by
      have h1 : v.val a = v.val b := val_const hab.le fun m hm h' =>
        h m.1 (Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩))) h'
      have h2 : a < y ↔ b < y := by
        refine ⟨fun h3 => ?_, fun h3 => hab.trans h3⟩
        by_contra h4
        exact h y (Finset.mem_insert_self _ _) ⟨h3, not_lt.1 h4⟩
      unfold mdv
      rw [h1]
      exact if_congr h2 rfl rfl)
  refine ⟨u, h1, fun m hm => ?_, h3⟩
  rcases Finset.mem_insert.1 (h2 m hm) with h | h
  · exact Or.inl h
  · obtain ⟨m', hm', h⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
    exact Or.inr ⟨m', hm', h⟩

/-- **The modified wall.** -/
def md (v : Wall) (y : ℝ) : Wall := if h : v.valid ∧ 0 < y then (exists_md h.1 h.2).choose else v

theorem md_spec {v : Wall} (hv : v.valid) {y : ℝ} (hy : 0 < y) :
    (md v y).valid ∧ (∀ m ∈ (md v y).steps, m.1 = y ∨ ∃ m' ∈ v.steps, m'.1 = m.1) ∧
      ∀ x, 0 ≤ x → (md v y).val x = mdv v y x := by
  unfold md
  rw [dite_eq_left ⟨hv, hy⟩]
  exact (exists_md hv hy).choose_spec

/-- The separated marks of the word of a pass. -/
theorem pw_marks {k : ℝ} (s : Side) {u : Wall} (hu : u.valid) {x : ℝ} (hx : x ∈ (passWord k s u).marks) :
    x = 0 ∨ ∃ m ∈ u.steps, x = s.sign * m.1 := by
  obtain ⟨h1, h2⟩ := N8_4Fin.pw_side (k := k) s hu
  have h3 : ∀ σ : Side, ∀ b, (x, b) ∈ (passWord k s u).atSide σ → x = 0 ∨ ∃ m ∈ u.steps, x = s.sign * m.1 := by
    intro σ b hb
    by_cases hσ : σ = s
    · subst hσ
      rw [h1] at hb
      rcases List.mem_cons.1 hb with h | h
      · exact Or.inl (congrArg Prod.fst h)
      · obtain ⟨m, hm, he⟩ := List.mem_map.1 h
        exact Or.inr ⟨m, hm, (congrArg Prod.fst he).symm⟩
    · have : σ = s.opp := by cases σ <;> cases s <;> first | rfl | exact absurd rfl hσ
      subst this
      rw [h2] at hb
      exact Or.inl (congrArg Prod.fst (List.mem_singleton.1 hb))
  rcases (N7_1H.mem_marks _ x).1 hx with h | ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · exact Or.inl h
  · exact h3 .left _ hm
  · exact h3 .right _ hm

end IGBlueprint.Lib.N12_1Fin
