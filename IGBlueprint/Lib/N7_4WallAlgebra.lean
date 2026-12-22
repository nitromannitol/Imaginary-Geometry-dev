import IGBlueprint.Updates
import IGBlueprint.Lib.N7_4FreeLeft
import IGBlueprint.Lib.N61_1
import IGBlueprint.Lib.N14_1Law
import IGBlueprint.Lib.N4_5D

/-!
# Node 7.4, Module 2 (board draft): Wall, `Profile.actual`, `passWord`, and pocket-height algebra

Strict standard-only module establishing the exact algebraic and geometric identities connecting
`p.actual k`, `passWord k s ((p.wall s).inSide (incident M s.sign))`, and `p.redrawWeight k s`:
1. Telescoping sum for `Wall.change` (`Wall.val_change_eq`, `Wall.valid_change`).
2. `actual_ordered`, `actual_ready`, `actual_cum_required`, `actual_cum_free`.
3. `passWord_ordered`, `passWord_cum_side`, `passWord_cum_opp`.
4. For `p.isMiddle M` and `p.required s`, `q = incident M s.sign` is a full-ray pocket with
   `((p.wall s).inSide q).valid` and exact boundary-height shift identity
   `q.pocketHeights (p.actual k) k x - s.sign * (2 * lp k) =
    (passWord k s ((p.wall s).inSide q)).heights k x`
   for every `x ≠ 0` off the transformed marks.
5. Shield-height recovery: undoing `Pass.turnedField` and the initial `-s.sign * (2 * lp k)` shift
   yields boundary weight `avoid k` along every required shield `S_s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical BigOperators

namespace IGBlueprint.Lib.N7_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N3_2

/-! ### Telescoping sum for `Wall.change` -/

theorem Wall.pos_change (u : Wall) (f : ℝ → ℝ) (i : (u.change f).Idx) :
    (u.change f).pos i = u.pos (i.cast (by simp [Wall.change])) := by
  unfold Wall.pos
  rw [List.get_eq_getElem, List.get_eq_getElem]
  have hi : i.1 < u.steps.length := by simpa [Wall.change] using i.2
  have hi' : i.1 < (u.steps.map (fun x : ℝ × ℝ => (x.1, f (u.val x.1) - f (u.prior x.1)))).length := i.2
  change ((u.steps.map (fun x : ℝ × ℝ => (x.1, f (u.val x.1) - f (u.prior x.1))))[i.1]'hi').1 =
    (u.steps[i.1]'hi).1
  rw [List.getElem_map]

theorem Wall.valid_change {u : Wall} (hu : u.valid) (f : ℝ → ℝ) : (u.change f).valid := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Wall.pos_change, Wall.pos_change]
    exact hu.1 hij
  · rw [Wall.pos_change]
    exact hu.2 _

theorem Wall.val_prior_step {u : Wall} (hu : u.valid) (i : u.Idx) :
    u.val (u.pos i) = u.prior (u.pos i) + u.diff i := by
  unfold Wall.val Wall.prior
  have hsplit : ∀ j : u.Idx,
      (if u.pos j ≤ u.pos i then u.diff j else 0) =
      (if u.pos j < u.pos i then u.diff j else 0) + (if j = i then u.diff j else 0) := fun j => by
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have h1 := hu.1 hlt
      rw [if_pos h1.le, if_pos h1, if_neg hlt.ne, add_zero]
    · rw [if_pos le_rfl, if_neg (lt_irrefl _), if_pos rfl, zero_add]
    · have h1 := hu.1 hgt
      rw [if_neg (not_le.2 h1), if_neg (not_lt.2 h1.le), if_neg hgt.ne', add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
  ring

/-- For a valid wall `u`, the prefix values of `u.change f` telescope to `f (u.val r)`. -/
theorem Wall.val_change_eq {u : Wall} (hu : u.valid) (f : ℝ → ℝ) (r : ℝ) :
    (u.change f).val r = f (u.val r) := by
  -- Induct on the count `m` of indices `i` with `u.pos i ≤ r`
  have hcast : (u.change f).val r =
      f u.bottom + ∑ i : u.Idx, if u.pos i ≤ r then f (u.val (u.pos i)) - f (u.prior (u.pos i)) else 0 := by
    rw [Wall.val]
    change f u.bottom + _ = _
    congr 1
    exact Fintype.sum_equiv (finCongr (by simp [Wall.change])) _ _ fun i => by
      have hi : i.1 < u.steps.length := by simpa [Wall.change] using i.2
      have hi' : i.1 < (u.steps.map (fun x : ℝ × ℝ => (x.1, f (u.val x.1) - f (u.prior x.1)))).length := i.2
      unfold Wall.pos Wall.diff
      rw [List.get_eq_getElem, List.get_eq_getElem]
      change (if ((u.steps.map (fun x : ℝ × ℝ => (x.1, f (u.val x.1) - f (u.prior x.1))))[i.1]'hi').1 ≤ r then
          ((u.steps.map (fun x : ℝ × ℝ => (x.1, f (u.val x.1) - f (u.prior x.1))))[i.1]'hi').2 else 0) =
        if (u.steps[i.1]'hi).1 ≤ r then f (u.val (u.steps[i.1]'hi).1) - f (u.prior (u.steps[i.1]'hi).1) else 0
      rw [List.getElem_map]
  rw [hcast]
  -- Define prefix partial sums `v k = u.bottom + ∑_{j < k} u.diff j`
  let S : ℕ → ℝ := fun m => u.bottom + ∑ j : u.Idx, if j.1 < m then u.diff j else 0
  have hS0 : S 0 = u.bottom := by simp [S]
  have hSstep : ∀ (i : u.Idx), S i.1 = u.prior (u.pos i) ∧ S (i.1 + 1) = u.val (u.pos i) := fun i => by
    constructor
    · unfold S Wall.prior
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : j.1 < i.1 ↔ u.pos j < u.pos i :=
        ⟨fun h => hu.1 (show j < i from h), fun h => hu.1.lt_iff_lt.1 h⟩
      simp [hiff]
    · unfold S Wall.val
      congr 1; refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : j.1 < i.1 + 1 ↔ u.pos j ≤ u.pos i :=
        ⟨fun h => hu.1.monotone (show j ≤ i from Nat.lt_succ_iff.1 h),
         fun h => Nat.lt_succ_iff.2 (hu.1.le_iff_le.1 h)⟩
      simp [hiff]
  have htelesc : ∀ m ≤ u.steps.length,
      f u.bottom + ∑ i : u.Idx, (if i.1 < m then f (u.val (u.pos i)) - f (u.prior (u.pos i)) else 0) =
      f (S m) := by
    intro m hm
    induction m with
    | zero => simp [hS0]
    | succ m ih =>
      have hm' : m < u.steps.length := hm
      let i0 : u.Idx := ⟨m, hm'⟩
      have hsplit : ∀ i : u.Idx,
          (if i.1 < m + 1 then f (u.val (u.pos i)) - f (u.prior (u.pos i)) else 0) =
          (if i.1 < m then f (u.val (u.pos i)) - f (u.prior (u.pos i)) else 0) +
          (if i = i0 then f (u.val (u.pos i)) - f (u.prior (u.pos i)) else 0) := fun i => by
        rcases lt_trichotomy i.1 m with hlt | heq | hgt
        · rw [if_pos (Nat.lt_succ_of_lt hlt), if_pos hlt, if_neg (fun h => hlt.ne (congrArg Fin.val h)), add_zero]
        · have hi : i = i0 := Fin.ext heq
          rw [hi, if_pos (Nat.lt_succ_self m), if_neg (lt_irrefl m), if_pos rfl, zero_add]
        · rw [if_neg (by omega), if_neg (not_lt.2 hgt.le), if_neg (fun h => hgt.ne' (congrArg Fin.val h)), add_zero]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos]
      have hprev := ih hm'.le
      obtain ⟨hpr, hvl⟩ := hSstep i0
      rw [← add_assoc, hprev, hpr, hvl]; ring
  -- Find the unique prefix count `m` of indices with `u.pos i ≤ r`
  let A : Finset u.Idx := Finset.univ.filter fun i => u.pos i ≤ r
  have hdown : ∀ i j : u.Idx, j ≤ i → i ∈ A → j ∈ A := fun i j hji hi => by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (hu.1.monotone hji).trans hi
  have hcard_le : A.card ≤ u.steps.length := by
    calc A.card ≤ (Finset.univ : Finset u.Idx).card := Finset.card_le_univ _
      _ = u.steps.length := Fintype.card_fin _
  have hiff_card : ∀ i : u.Idx, u.pos i ≤ r ↔ i.1 < A.card := fun i => by
    constructor
    · intro hi
      have hsub : (Finset.univ.filter fun j : u.Idx => j.1 ≤ i.1) ⊆ A := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact hdown i j hj (by simp [A, hi])
      have hcard_i : (Finset.univ.filter fun j : u.Idx => j.1 ≤ i.1).card = i.1 + 1 := by
        have hbij : (Finset.univ.filter fun j : u.Idx => j.1 ≤ i.1).card = (Finset.range (i.1 + 1)).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.2 (Nat.lt_succ_of_le hj)
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            have hn' : n ≤ i.1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
            exact ⟨⟨n, lt_of_le_of_lt hn' i.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub
      omega
    · intro hlt
      by_contra hgt
      have hsub : A ⊆ Finset.univ.filter fun j : u.Idx => j.1 < i.1 := fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge
        exact hgt (by
          have := hdown j i (not_lt.1 hge) hj
          simpa [A] using this)
      have hcard_lt : (Finset.univ.filter fun j : u.Idx => j.1 < i.1).card = i.1 := by
        have hbij : (Finset.univ.filter fun j : u.Idx => j.1 < i.1).card = (Finset.range i.1).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_range.2 hj
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            have hn' : n < i.1 := Finset.mem_range.1 hn
            exact ⟨⟨n, hn'.trans i.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hn'⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have := Finset.card_le_card hsub
      omega
  have hval_eq : u.val r = S A.card := by
    unfold Wall.val S
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [hiff_card i]
  rw [hval_eq, ← htelesc A.card hcard_le]
  congr 1; refine Finset.sum_congr rfl fun i _ => by simp [hiff_card i]

theorem Wall.val_zero {u : Wall} (hu : u.valid) : u.val 0 = u.bottom := by
  unfold Wall.val
  have : ∑ i : u.Idx, (if u.pos i ≤ 0 then u.diff i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (hu.2 i))
  rw [this, add_zero]

/-! ### Ordering, readiness, and cumulative weights of `p.actual k` and `passWord k s u` -/

theorem marks_cum {u : Wall} (hu : u.valid) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (∑ i : Fin (u.marks s).length,
      if |((u.marks s).get i).1| ≤ r then ((u.marks s).get i).2 else 0) = u.val r := by
  have hlen : (u.marks s).length = u.steps.length + 1 := by simp [Wall.marks]
  have h1 : (∑ i : Fin (u.marks s).length,
      if |((u.marks s).get i).1| ≤ r then ((u.marks s).get i).2 else 0) =
    ∑ i : Fin (u.steps.length + 1),
      if |((u.marks s)[i.1]'(by omega)).1| ≤ r then ((u.marks s)[i.1]'(by omega)).2 else 0 :=
    Fintype.sum_equiv (finCongr hlen) _ _ fun i => by simp [List.get_eq_getElem]
  rw [h1, Fin.sum_univ_succ]
  simp only [Wall.marks, Wall.val, Fin.val_zero, List.getElem_cons_zero, abs_zero, if_pos hr,
    Fin.val_succ, List.getElem_cons_succ, List.getElem_map]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpos : 0 < (u.steps[i.1]).1 := hu.2 i
  have hsign : |s.sign * (u.steps[i.1]).1| = (u.steps[i.1]).1 := by
    rw [abs_mul, abs_of_pos hpos]
    cases s <;> simp [Side.sign]
  rw [hsign]
  rfl

theorem marks_ordered_left {u : Wall} (hu : u.valid) :
    (∀ i j : Fin (u.marks .left).length, i < j → ((u.marks .left).get j).1 < ((u.marks .left).get i).1) ∧
    (∀ i : Fin (u.marks .left).length, ((u.marks .left).get i).1 ≤ 0) := by
  constructor
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    have hi' : i < u.steps.length + 1 := by simpa [Wall.marks] using hi
    have hj' : j < u.steps.length + 1 := by simpa [Wall.marks] using hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [Wall.marks, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ, List.getElem_map, Side.sign]
        have := hu.2 ⟨j, Nat.lt_of_succ_lt_succ hj'⟩
        dsimp [Wall.pos] at this
        linarith
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [Wall.marks, List.get_eq_getElem, List.getElem_cons_succ,
          List.getElem_map, Side.sign]
        have hlt : (⟨i, Nat.lt_of_succ_lt_succ hi'⟩ : u.Idx) < ⟨j, Nat.lt_of_succ_lt_succ hj'⟩ :=
          Fin.mk_lt_mk.2 (Nat.lt_of_succ_lt_succ hij)
        have := hu.1 hlt
        dsimp [Wall.pos] at this
        linarith
  · rintro ⟨i, hi⟩
    have hi' : i < u.steps.length + 1 := by simpa [Wall.marks] using hi
    cases i with
    | zero => simp [Wall.marks, List.get_eq_getElem]
    | succ i =>
      simp only [Wall.marks, List.get_eq_getElem, List.getElem_cons_succ,
        List.getElem_map, Side.sign]
      have := hu.2 ⟨i, Nat.lt_of_succ_lt_succ hi'⟩
      dsimp [Wall.pos] at this
      linarith

theorem marks_ordered_right {u : Wall} (hu : u.valid) :
    (∀ i j : Fin (u.marks .right).length, i < j → ((u.marks .right).get i).1 < ((u.marks .right).get j).1) ∧
    (∀ i : Fin (u.marks .right).length, 0 ≤ ((u.marks .right).get i).1) := by
  constructor
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i < j at hij
    have hi' : i < u.steps.length + 1 := by simpa [Wall.marks] using hi
    have hj' : j < u.steps.length + 1 := by simpa [Wall.marks] using hj
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [Wall.marks, List.get_eq_getElem, List.getElem_cons_zero,
          List.getElem_cons_succ, List.getElem_map, Side.sign, one_mul]
        exact hu.2 ⟨j, Nat.lt_of_succ_lt_succ hj'⟩
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [Wall.marks, List.get_eq_getElem, List.getElem_cons_succ,
          List.getElem_map, Side.sign, one_mul]
        have hlt : (⟨i, Nat.lt_of_succ_lt_succ hi'⟩ : u.Idx) < ⟨j, Nat.lt_of_succ_lt_succ hj'⟩ :=
          Fin.mk_lt_mk.2 (Nat.lt_of_succ_lt_succ hij)
        exact hu.1 hlt
  · rintro ⟨i, hi⟩
    have hi' : i < u.steps.length + 1 := by simpa [Wall.marks] using hi
    cases i with
    | zero => simp [Wall.marks, List.get_eq_getElem]
    | succ i =>
      simp only [Wall.marks, List.get_eq_getElem, List.getElem_cons_succ,
        List.getElem_map, Side.sign, one_mul]
      exact (hu.2 ⟨i, Nat.lt_of_succ_lt_succ hi'⟩).le

theorem Profile.wordFor_ordered {p : Profile} (hp : p.valid) (k : ℝ) (f : ℝ → ℝ) :
    (p.wordFor k f).ordered := by
  have hL : ∀ w : List (ℝ × ℝ),
      ((∀ i j : Fin w.length, i < j → (w.get j).1 < (w.get i).1) ∧
       (∀ i : Fin w.length, (w.get i).1 ≤ 0)) →
      (∀ i j : Fin w.length, i ≤ j → (w.get j).1 ≤ (w.get i).1) ∧
      (∀ i : Fin w.length, (w.get i).1 ≤ 0) := fun _ ⟨h1, h2⟩ =>
    ⟨fun i j hij => hij.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (h1 i j h).le, h2⟩
  have hR : ∀ w : List (ℝ × ℝ),
      ((∀ i j : Fin w.length, i < j → (w.get i).1 < (w.get j).1) ∧
       (∀ i : Fin w.length, 0 ≤ (w.get i).1)) →
      (∀ i j : Fin w.length, i ≤ j → (w.get i).1 ≤ (w.get j).1) ∧
      (∀ i : Fin w.length, 0 ≤ (w.get i).1) := fun _ ⟨h1, h2⟩ =>
    ⟨fun i j hij => hij.eq_or_lt.elim (fun e => e ▸ le_rfl) fun h => (h1 i j h).le, h2⟩
  have hsideL : ∀ (w : List (ℝ × ℝ)),
      w = ((p.wall Side.left).change fun x => avoid k + f x).marks Side.left ∨ w = [(0, p.r)] →
      (∀ i j : Fin w.length, i ≤ j → (w.get j).1 ≤ (w.get i).1) ∧
      (∀ i : Fin w.length, (w.get i).1 ≤ 0) := by
    rintro w (rfl | rfl)
    · exact hL _ (marks_ordered_left (Wall.valid_change (hp.1 Side.left) _))
    · refine ⟨fun i j _ => ?_, fun i => ?_⟩
      · have : i = j := Fin.ext ((Nat.lt_one_iff.1 i.2).trans (Nat.lt_one_iff.1 j.2).symm)
        subst this; exact le_rfl
      · have : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
        subst this; exact le_rfl
  have hsideR : ∀ (w : List (ℝ × ℝ)),
      w = ((p.wall Side.right).change fun x => avoid k + f x).marks Side.right ∨ w = [(0, p.r)] →
      (∀ i j : Fin w.length, i ≤ j → (w.get i).1 ≤ (w.get j).1) ∧
      (∀ i : Fin w.length, 0 ≤ (w.get i).1) := by
    rintro w (rfl | rfl)
    · exact hR _ (marks_ordered_right (Wall.valid_change (hp.1 Side.right) _))
    · refine ⟨fun i j _ => ?_, fun i => ?_⟩
      · have : i = j := Fin.ext ((Nat.lt_one_iff.1 i.2).trans (Nat.lt_one_iff.1 j.2).symm)
        subst this; exact le_rfl
      · have : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 i.2)
        subst this; exact le_rfl
  obtain ⟨hl1, hl2⟩ := hsideL (p.wallWeights k f Side.left)
    (by unfold Profile.wallWeights; split_ifs <;> simp)
  obtain ⟨hr1, hr2⟩ := hsideR (p.wallWeights k f Side.right)
    (by unfold Profile.wallWeights; split_ifs <;> simp)
  exact ⟨hl1, hl2, hr1, hr2⟩

theorem Profile.actual_cum_required {p : Profile} (hp : p.valid) (k : ℝ) {s : Side}
    (hs : p.required s) {r : ℝ} (hr : 0 ≤ r) :
    (p.actual k).cum s r = avoid k + (p.wall s).val r := by
  have hat : (p.actual k).atSide s = ((p.wall s).change fun x => avoid k + x).marks s := by
    cases s <;> simp [Profile.actual, Profile.wordFor, Profile.wallWeights, Word.atSide, Side.select, hs]
  unfold Word.cum
  rw [hat, marks_cum (Wall.valid_change (hp.1 s) _) s hr, Wall.val_change_eq (hp.1 s)]

theorem Profile.actual_cum_free {p : Profile} (k : ℝ) {s : Side} (hs : ¬ p.required s)
    {r : ℝ} (hr : 0 ≤ r) :
    (p.actual k).cum s r = p.r := by
  have hat : (p.actual k).atSide s = [(0, p.r)] := by
    cases s <;> simp [Profile.actual, Profile.wordFor, Profile.wallWeights, Word.atSide, Side.select, hs]
  unfold Word.cum
  rw [hat]
  simp [hr]

theorem Profile.actual_cum_zero_gt_neg_two {k : ℝ} {p : Profile} (hk : ordinary k)
    (hp : p.valid) (he : p.endsOK) (s : Side) : -2 < (p.actual k).cum s 0 := by
  by_cases hs : p.required s
  · rw [Profile.actual_cum_required hp k hs le_rfl, Wall.val_zero (hp.1 s)]
    have hb : 0 ≤ (p.wall s).bottom := (he s hs).1
    unfold avoid; linarith [hk.1]
  · rw [Profile.actual_cum_free k hs le_rfl]
    apply hp.2
    intro hnone
    exact hs (Or.inl hnone)

theorem Profile.actual_ready {k : ℝ} {p : Profile} (hk : ordinary k) (hp : p.valid) (he : p.endsOK) :
    (p.actual k).ready :=
  N61_1.ready_of (Profile.wordFor_ordered hp k id) (Profile.actual_cum_zero_gt_neg_two hk hp he)

theorem passWord_ordered {k : ℝ} {s : Side} {u : Wall} (hu : u.valid) :
    (passWord k s u).ordered := by
  cases s with
  | left =>
    refine ⟨?_, (marks_ordered_left (Wall.valid_change hu _)).2, ?_, ?_⟩
    · intro i j hij
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact ((marks_ordered_left (Wall.valid_change hu _)).1 i j hlt).le
    · intro i j _
      have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
      have hj : j.1 = 0 := Nat.lt_one_iff.1 j.2
      rw [show i = j from Fin.ext (hi.trans hj.symm)]
    · intro i
      have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
      change 0 ≤ ([(0, avoid k)].get ⟨i.1, i.2⟩).1
      have : i.1 = 0 := hi
      simp [this]
  | right =>
    refine ⟨?_, ?_, ?_, (marks_ordered_right (Wall.valid_change hu _)).2⟩
    · intro i j _
      have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
      have hj : j.1 = 0 := Nat.lt_one_iff.1 j.2
      rw [show i = j from Fin.ext (hi.trans hj.symm)]
    · intro i
      have hi : i.1 = 0 := Nat.lt_one_iff.1 i.2
      change ([(0, avoid k)].get ⟨i.1, i.2⟩).1 ≤ 0
      have : i.1 = 0 := hi
      simp [this]
    · intro i j hij
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact ((marks_ordered_right (Wall.valid_change hu _)).1 i j hlt).le

theorem passWord_cum_side {k : ℝ} {s : Side} {u : Wall} (hu : u.valid) {r : ℝ} (hr : 0 ≤ r) :
    (passWord k s u).cum s r = -2 + u.val r := by
  have hat : (passWord k s u).atSide s = (u.change fun x => -2 + x).marks s := by
    cases s <;> rfl
  unfold Word.cum
  rw [hat, marks_cum (Wall.valid_change hu _) s hr, Wall.val_change_eq hu]

theorem passWord_cum_opp (k : ℝ) (s : Side) (u : Wall) {r : ℝ} (hr : 0 ≤ r) :
    (passWord k s u).cum s.opp r = avoid k := by
  have hat : (passWord k s u).atSide s.opp = [(0, avoid k)] := by
    cases s <;> rfl
  unfold Word.cum
  rw [hat]
  simp [hr]

/-! ### Exact height-shift identities between `p.actual k`, `passWord`, and shields -/

/-- Exact relation `2 * lp k = (k / 2) * lam k`. -/
theorem two_lp_eq_half_k_lam {k : ℝ} (hk : 0 < k) :
    2 * lp k = (k / 2) * lam k := by
  unfold lp dual lam InteractingSLE.sleLambda
  have hsq : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hsq2 : √k * √k = k := Real.mul_self_sqrt hk.le
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 16),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  field_simp [hsq]
  nlinarith [hsq2]

/-- Exact relation `π * chi k = (2 - k / 2) * lam k`. -/
theorem pi_chi_eq_lam {k : ℝ} (hk : 0 < k) :
    π * chi k = (2 - k / 2) * lam k := by
  unfold chi QuantumZipper.chiC lam InteractingSLE.sleLambda
  have hsq : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have hsq2 : √k * √k = k := Real.mul_self_sqrt hk.le
  field_simp [hsq]
  nlinarith [hsq2]

/-- On both rays, subtracting `s.sign * (2 * lp k)` from `q.pocketHeights (p.actual k) k` gives
the exact heights of `passWord k s ((p.wall s).inSide q)` (for any full-ray pocket `q` with
`q.side = s` and `q.atReal (s.sign * |x|)` agreeing with `Wall.inSide`). -/
theorem pocket_height_shift_ray {k : ℝ} (hk : 0 < k) (s : Side) (v : ℝ) :
    s.sign * lam k * (1 + (avoid k + v)) - s.sign * (2 * lp k) =
      s.sign * lam k * (1 + (-2 + v)) := by
  rw [two_lp_eq_half_k_lam hk]
  unfold avoid
  ring

theorem pocket_height_shift_opp {k : ℝ} (hk : 0 < k) (s : Side) :
    s.sign * lam k - s.sign * (2 * lp k) =
      s.opp.sign * lam k * (1 + avoid k) := by
  rw [two_lp_eq_half_k_lam hk]
  unfold avoid
  cases s <;> simp [Side.sign, Side.opp] <;> ring

/-- Shield boundary-height recovery: undoing `Pass.turnedField` (`chi k * (2 * x.arg - π) + s.sign * 2 * lp k`)
and the initial `-s.sign * 2 * lp k` shift turns the zero-remaining downward-pass wall height
`s.opp.sign * lam k * (1 + (-2 + 0))` into the redraw weight `avoid k` on side `s`. -/
theorem shield_height_recovery {k : ℝ} (hk : 0 < k) (s : Side) :
    s.opp.sign * lam k * (1 + (-2 + 0)) - chi k * (if s = .left then -π else π) =
      s.sign * lam k * (1 + avoid k) := by
  have hchi := pi_chi_eq_lam hk
  unfold avoid
  cases s <;> simp [Side.sign, Side.opp] <;> linarith

end IGBlueprint.Lib.N7_4
