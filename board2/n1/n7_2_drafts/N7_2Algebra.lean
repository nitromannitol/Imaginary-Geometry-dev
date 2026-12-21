import IGBlueprint.Updates
import IGBlueprint.Lib.N5_2S
import IGBlueprint.Lib.N15_1Early

/-!
# Node 7.2, Module 1: Algebraic & Profile Combinatorics

Establishes the deterministic algebraic identities, `Wall` / `Profile` legality and reversal
properties, exact `Word.check` correspondence, one-shore factor `shoreF`, and the `atMostOne`
single-jump protected reduction (`singleProtectedWord` at the fixed point `x = 1`) for
`IGBlueprint.n7_2`.
-/

set_option autoImplicit false
noncomputable section

open Set Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_2Algebra

open IGBlueprint

/-! ### Exponent identities for `hExponent` and `reversalExponent` -/

theorem hExponent_avoid_add (k u : ℝ) :
    hExponent k (avoid k + u) = (u ^ 2 - (avoid k) ^ 2) / (4 * k) := by
  unfold hExponent avoid
  ring

theorem hExponent_avoid_abs (k u : ℝ) :
    hExponent k (avoid k + |u|) = hExponent k (avoid k + u) := by
  rw [hExponent_avoid_add, hExponent_avoid_add, sq_abs]

theorem hExponent_avoid_neg (k u : ℝ) :
    hExponent k (avoid k - u) = hExponent k (avoid k + u) := by
  rw [show avoid k - u = avoid k + (-u) by ring, hExponent_avoid_add, hExponent_avoid_add, neg_sq]

theorem hExponent_add_sub (k s b : ℝ) :
    hExponent k (s + b) - hExponent k s = hExponent k b + b * s / (2 * k) := by
  unfold hExponent
  ring

theorem hExponent_sub_neg (k b : ℝ) :
    hExponent k b - hExponent k (-b) = reversalExponent k (-b) := by
  unfold hExponent reversalExponent
  ring

theorem hExponent_zero (k : ℝ) : hExponent k 0 = 0 := by
  unfold hExponent; ring

/-! ### `Wall` combinatorics (`val`, `prior`, `change`, `reverse`, `flip`) -/

namespace Wall

theorem val_eq_sum (u : Wall) (r : ℝ) :
    u.val r = u.bottom + ∑ i : u.Idx, if u.pos i ≤ r then u.diff i else 0 := rfl

theorem prior_eq_sum (u : Wall) (r : ℝ) :
    u.prior r = u.bottom + ∑ i : u.Idx, if u.pos i < r then u.diff i else 0 := rfl

theorem val_sub_prior_pos {u : Wall} (hu : u.valid) (i : u.Idx) :
    u.val (u.pos i) - u.prior (u.pos i) = u.diff i := by
  unfold Wall.val Wall.prior
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · have h := hu.1 hlt
      simp [h.le, h]
    · have h := hu.1 hgt
      simp [not_le.2 h, not_lt.2 h.le]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem val_pos_eq_sum_le {u : Wall} (hu : u.valid) (i : u.Idx) :
    u.val (u.pos i) = u.bottom + ∑ j : u.Idx, if j ≤ i then u.diff j else 0 := by
  unfold Wall.val
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hu.1.le_iff_le]

theorem prior_pos_eq_sum_lt {u : Wall} (hu : u.valid) (i : u.Idx) :
    u.prior (u.pos i) = u.bottom + ∑ j : u.Idx, if j < i then u.diff j else 0 := by
  unfold Wall.prior
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hu.1.lt_iff_lt]

theorem val_of_lt_pos {u : Wall} {r : ℝ} (hr : ∀ i, r < u.pos i) :
    u.val r = u.bottom := by
  unfold Wall.val
  have : ∀ i : u.Idx, ¬ u.pos i ≤ r := fun i => not_le.2 (hr i)
  simp [this]

theorem val_of_ge_pos {u : Wall} {r : ℝ} (hr : ∀ i, u.pos i ≤ r) :
    u.val r = u.top := by
  unfold Wall.val Wall.top
  simp [hr]

theorem prior_of_le_pos {u : Wall} {r : ℝ} (hr : ∀ i, r ≤ u.pos i) :
    u.prior r = u.bottom := by
  unfold Wall.prior
  have : ∀ i : u.Idx, ¬ u.pos i < r := fun i => not_lt.2 (hr i)
  simp [this]

theorem val_change_pos_eq {u : Wall} (f : ℝ → ℝ) (i : (u.change f).Idx) :
    (u.change f).pos i = u.pos (Fin.cast (List.length_map ..) i) := by
  unfold Wall.pos
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp [Wall.change]
  rfl

theorem diff_change_eq (u : Wall) (f : ℝ → ℝ) (i : (u.change f).Idx) :
    (u.change f).diff i =
      f (u.val (u.pos (Fin.cast (List.length_map ..) i))) -
        f (u.prior (u.pos (Fin.cast (List.length_map ..) i))) := by
  unfold Wall.diff Wall.pos
  rw [List.get_eq_getElem, List.get_eq_getElem]
  simp [Wall.change]
  rfl

theorem valid_change {u : Wall} (hu : u.valid) (f : ℝ → ℝ) : (u.change f).valid := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [val_change_pos_eq, val_change_pos_eq]
    exact hu.1 (by exact hij)
  · rw [val_change_pos_eq]
    exact hu.2 _

/-- Telescoping sum of `u.change f` over `{j | j < k}`: equals `f (u.prior (u.pos k))` (or `f u.top` at `k = n`). -/
theorem sum_change_prefix {u : Wall} (hu : u.valid) (f : ℝ → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ u.steps.length),
      f u.bottom + ∑ j : u.Idx, (if (j : ℕ) < k then
          f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) =
        if hlt : k < u.steps.length then f (u.prior (u.pos ⟨k, hlt⟩)) else f u.top := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, add_zero]
    split_ifs with hlt
    · congr 1
      rw [prior_pos_eq_sum_lt hu ⟨0, hlt⟩]
      have h0 : ∀ j : u.Idx, ¬ j < ⟨0, hlt⟩ := fun j => not_lt.2 (Nat.zero_le _)
      simp [h0]
    · have hlen : u.steps.length = 0 := Nat.eq_zero_of_not_pos hlt
      congr 1
      unfold Wall.top
      have : IsEmpty u.Idx := by unfold Wall.Idx; rw [hlen]; infer_instance
      simp
  | succ k ih =>
    intro hk
    have hkl : k < u.steps.length := Nat.lt_of_succ_le hk
    have hih := ih (Nat.le_of_lt hkl)
    rw [dite_eq_left hkl] at hih
    have hsplit : ∑ j : u.Idx, (if (j : ℕ) < k + 1 then
        f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) =
      (∑ j : u.Idx, if (j : ℕ) < k then
        f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) +
      (f (u.val (u.pos ⟨k, hkl⟩)) - f (u.prior (u.pos ⟨k, hkl⟩))) := by
      have hstep : ∀ j : u.Idx,
          (if (j : ℕ) < k + 1 then f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) =
          (if (j : ℕ) < k then f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) +
          (if j = ⟨k, hkl⟩ then f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0) := by
        intro j
        by_cases hjk : (j : ℕ) < k
        · have h1 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hjk
          have h2 : j ≠ ⟨k, hkl⟩ := fun he => (ne_of_lt hjk) (congrArg Fin.val he)
          simp [hjk, h1, h2]
        · by_cases heq : (j : ℕ) = k
          · have h1 : (j : ℕ) < k + 1 := by omega
            have h2 : j = ⟨k, hkl⟩ := Fin.ext heq
            simp [hjk, h1, h2]
          · have h1 : ¬ (j : ℕ) < k + 1 := by omega
            have h2 : j ≠ ⟨k, hkl⟩ := fun he => heq (congrArg Fin.val he)
            simp [hjk, h1, h2]
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hsplit, ← add_assoc, hih, add_sub_cancel]
    split_ifs with hlt2
    · congr 1
      rw [val_pos_eq_sum_le hu ⟨k, hkl⟩, prior_pos_eq_sum_lt hu ⟨k + 1, hlt2⟩]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hiff : j ≤ ⟨k, hkl⟩ ↔ j < ⟨k + 1, hlt2⟩ := by
        show (j : ℕ) ≤ k ↔ (j : ℕ) < k + 1; omega
      simp [hiff]
    · have hlen : u.steps.length = k + 1 := by omega
      congr 1
      rw [val_pos_eq_sum_le hu ⟨k, hkl⟩]
      unfold Wall.top
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j ≤ ⟨k, hkl⟩ := by show (j : ℕ) ≤ k; omega
      simp [hj]

theorem val_change_eq {u : Wall} (hu : u.valid) (f : ℝ → ℝ) (r : ℝ) :
    (u.change f).val r = f (u.val r) := by
  -- Find the number `k` of indices with `u.pos j ≤ r`
  have hS : ∃ k ≤ u.steps.length, ∀ j : u.Idx, u.pos j ≤ r ↔ (j : ℕ) < k := by
    by_cases hne : ∃ j : u.Idx, r < u.pos j
    · let S := Finset.univ.filter fun j : u.Idx => r < u.pos j
      have hSne : S.Nonempty := let ⟨j, hj⟩ := hne; ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
      let j₀ := S.min' hSne
      have hj₀ : r < u.pos j₀ := (Finset.mem_filter.1 (Finset.min'_mem S hSne)).2
      refine ⟨j₀.1, j₀.2.le, fun j => ?_⟩
      constructor
      · intro hle
        by_contra hge
        have hj₀le : j₀ ≤ j := not_lt.1 hge
        exact not_lt.2 hle (hj₀.trans_le (hu.1.monotone hj₀le))
      · intro hlt
        by_contra hgt
        have hmem : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, not_le.1 hgt⟩
        have hle := Finset.min'_le S j hmem
        exact not_le.2 hlt hle
    · push_neg at hne
      exact ⟨u.steps.length, le_rfl, fun j => ⟨fun _ => j.2, fun _ => hne j⟩⟩
  obtain ⟨k, hk, hiff⟩ := hS
  have hlhs : (u.change f).val r =
      f u.bottom + ∑ j : u.Idx, if (j : ℕ) < k then
        f (u.val (u.pos j)) - f (u.prior (u.pos j)) else 0 := by
    unfold Wall.val
    show f u.bottom + _ = _
    congr 1
    refine Fintype.sum_equiv (finCongr (List.length_map ..)) _ _ fun i => ?_
    let i' : (u.change f).Idx := i
    change (if (u.change f).pos i' ≤ r then (u.change f).diff i' else 0) = _
    rw [val_change_pos_eq, diff_change_eq]
    simp only [hiff]
    rfl
  rw [hlhs, sum_change_prefix hu f k hk]
  split_ifs with hlt
  · congr 1
    rw [prior_pos_eq_sum_lt hu ⟨k, hlt⟩]
    unfold Wall.val
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlt_iff : j < ⟨k, hlt⟩ ↔ (j : ℕ) < k := Iff.rfl
    simp only [hiff j, hlt_iff]
  · congr 1
    have hlen : k = u.steps.length := le_antisymm hk (not_lt.1 hlt)
    rw [val_of_ge_pos fun j => (hiff j).2 (hlen ▸ j.2)]

theorem top_change_eq {u : Wall} (hu : u.valid) (f : ℝ → ℝ) :
    (u.change f).top = f u.top := by
  have h := sum_change_prefix hu f u.steps.length le_rfl
  rw [dite_eq_right (lt_irrefl _)] at h
  unfold Wall.top
  show f u.bottom + _ = f u.top
  rw [← h]
  congr 1
  refine Fintype.sum_equiv (finCongr (List.length_map ..)) _ _ fun i => ?_
  let i' : (u.change f).Idx := i
  change (u.change f).diff i' = _
  rw [diff_change_eq]
  have hi : (i : ℕ) < u.steps.length := by simpa [Wall.change] using i.2
  simp only [finCongr_apply, Fin.val_cast, hi, ↓reduceIte, i']

theorem valid_reverse {u : Wall} (hu : u.valid) : u.reverse.valid := by
  have hlen : u.reverse.steps.length = u.steps.length := by simp [Wall.reverse]
  have hpos : ∀ i : u.reverse.Idx, u.reverse.pos i = (u.pos (Fin.rev (Fin.cast hlen i)))⁻¹ := by
    intro i
    have hi : (i : ℕ) < u.steps.length := hlen ▸ i.2
    have hidx : u.steps.length - 1 - (i : ℕ) = u.steps.length - ((i : ℕ) + 1) := by omega
    unfold Wall.pos
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [Wall.reverse, List.getElem_map, List.getElem_reverse, Fin.val_rev, hidx]
    rfl
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [hpos i, hpos j]
    refine inv_strictAnti₀ (hu.2 _) (hu.1 ?_)
    exact Fin.rev_lt_rev.2 (by exact hij)
  · rw [hpos i]
    exact inv_pos.2 (hu.2 _)

theorem val_reverse_pos {u : Wall} (hu : u.valid) (i : u.reverse.Idx) :
    let j : u.Idx := Fin.rev (Fin.cast (by simp [Wall.reverse]) i)
    u.reverse.val (u.reverse.pos i) = u.prior (u.pos j) ∧
    u.reverse.prior (u.reverse.pos i) = u.val (u.pos j) := by
  intro j
  have hlen : u.reverse.steps.length = u.steps.length := by simp [Wall.reverse]
  have hdiff : ∀ i' : u.reverse.Idx, u.reverse.diff i' = -u.diff (Fin.rev (Fin.cast hlen i')) := by
    intro i'
    have hi' : (i' : ℕ) < u.steps.length := hlen ▸ i'.2
    have hidx : u.steps.length - 1 - (i' : ℕ) = u.steps.length - ((i' : ℕ) + 1) := by omega
    unfold Wall.diff
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [Wall.reverse, List.getElem_map, List.getElem_reverse, Fin.val_rev, hidx]
    rfl
  have hrev := valid_reverse hu
  rw [val_pos_eq_sum_le hrev i, prior_pos_eq_sum_lt hrev i,
    prior_pos_eq_sum_lt hu j, val_pos_eq_sum_le hu j]
  change u.top + _ = _ ∧ u.top + _ = _
  unfold Wall.top
  have hsum1 : ∑ i' : u.reverse.Idx, (if i' ≤ i then u.reverse.diff i' else 0) =
      -∑ k : u.Idx, (if j ≤ k then u.diff k else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv ((finCongr hlen).trans Fin.revPerm) _ _ fun i' => ?_
    rw [hdiff i']
    have hle : i' ≤ i ↔ j ≤ Fin.rev (Fin.cast hlen i') := by
      show (i' : ℕ) ≤ (i : ℕ) ↔ (Fin.rev (Fin.cast hlen i) : ℕ) ≤ (Fin.rev (Fin.cast hlen i') : ℕ)
      simp [Fin.val_rev]; omega
    by_cases h : i' ≤ i
    · simp [h, hle.1 h]
    · simp [h, show ¬ j ≤ Fin.rev (Fin.cast hlen i') from fun hc => h (hle.2 hc)]
  have hsum2 : ∑ i' : u.reverse.Idx, (if i' < i then u.reverse.diff i' else 0) =
      -∑ k : u.Idx, (if j < k then u.diff k else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv ((finCongr hlen).trans Fin.revPerm) _ _ fun i' => ?_
    rw [hdiff i']
    have hlt : i' < i ↔ j < Fin.rev (Fin.cast hlen i') := by
      show (i' : ℕ) < (i : ℕ) ↔ (Fin.rev (Fin.cast hlen i) : ℕ) < (Fin.rev (Fin.cast hlen i') : ℕ)
      simp [Fin.val_rev]; omega
    by_cases h : i' < i
    · simp [h, hlt.1 h]
    · simp [h, show ¬ j < Fin.rev (Fin.cast hlen i') from fun hc => h (hlt.2 hc)]
  rw [hsum1, hsum2]
  have hsplit1 : ∑ k : u.Idx, u.diff k =
      (∑ k : u.Idx, if k < j then u.diff k else 0) +
      (∑ k : u.Idx, if j ≤ k then u.diff k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k < j
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  have hsplit2 : ∑ k : u.Idx, u.diff k =
      (∑ k : u.Idx, if k ≤ j then u.diff k else 0) +
      (∑ k : u.Idx, if j < k then u.diff k else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k ≤ j
    · simp [h, not_lt.2 h]
    · simp [h, not_le.1 h]
  constructor <;> linarith

theorem valid_flip {u : Wall} (hu : u.valid) : u.flip.valid :=
  valid_change (valid_reverse hu) _

theorem top_reverse_eq (u : Wall) : u.reverse.top = u.bottom := by
  unfold Wall.reverse Wall.top
  have hlen : (u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).length = u.steps.length := by simp
  have hsum : ∑ i : Fin (u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).length,
      ((u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).get i).2 = -∑ i : u.Idx, u.diff i := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv ((finCongr hlen).trans Fin.revPerm) _ _ fun i => ?_
    have hi : (i : ℕ) < u.steps.length := hlen ▸ i.2
    simp only [Wall.diff, List.get_eq_getElem, List.getElem_map, List.getElem_reverse,
      Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
    have hidx : u.steps.length - 1 - (i : ℕ) = u.steps.length - ((i : ℕ) + 1) := by omega
    simp only [hidx]
  change u.bottom + ∑ i : u.Idx, u.diff i +
    ∑ i : Fin (u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).length,
      ((u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).get i).2 = u.bottom
  rw [hsum]; ring

theorem top_flip_eq {u : Wall} (hu : u.valid) : u.flip.top = -u.bottom := by
  unfold Wall.flip
  rw [top_change_eq (valid_reverse hu), top_reverse_eq]

theorem bottom_flip_eq (u : Wall) : u.flip.bottom = -u.top := rfl

theorem flip_steps_eq {u : Wall} (hu : u.valid) :
    u.flip.steps = u.steps.reverse.map fun x => (x.1⁻¹, x.2) := by
  have hlen : u.flip.steps.length = u.steps.length := by simp [Wall.flip, Wall.change, Wall.reverse]
  refine List.ext_get (by simpa using hlen) fun n h1 h2 => ?_
  have hn : n < u.reverse.steps.length := by simpa [Wall.flip, Wall.change] using h1
  have hrev_len : u.reverse.steps.length = u.steps.length := by simp [Wall.reverse]
  let i : u.reverse.Idx := ⟨n, hn⟩
  let j : u.Idx := Fin.rev (Fin.cast hrev_len i)
  have hv := val_reverse_pos hu i
  have hn_u : n < u.steps.length := hrev_len ▸ hn
  have hpos_i : u.reverse.pos i = (u.pos j)⁻¹ := by
    have hidx : u.steps.length - 1 - n = u.steps.length - (n + 1) := by omega
    unfold Wall.pos
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [Wall.reverse, List.getElem_map, List.getElem_reverse, j, i, Fin.val_rev, hidx]
    rfl
  have h1' : u.flip.steps.get ⟨n, h1⟩ =
      (u.reverse.pos i, -(u.reverse.val (u.reverse.pos i)) - -(u.reverse.prior (u.reverse.pos i))) := by
    simp [Wall.flip, Wall.change, Wall.pos, i, List.get_eq_getElem]
  have h2' : (u.steps.reverse.map fun x => (x.1⁻¹, x.2)).get ⟨n, h2⟩ =
      ((u.pos j)⁻¹, u.diff j) := by
    have hidx : u.steps.length - 1 - n = u.steps.length - (n + 1) := by omega
    unfold Wall.pos Wall.diff
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_reverse, j, i, Fin.val_rev, hidx]
    rfl
  rw [h1', h2', hv.1, hv.2, hpos_i]
  ext
  · rfl
  · have hsub := val_sub_prior_pos hu j
    dsimp only; linarith

theorem flip_change_abs_steps_eq {u : Wall} (hu : u.valid) (k : ℝ) :
    (u.flip.change fun x => avoid k + |x|).steps =
      (u.change fun x => avoid k + |x|).steps.reverse.map fun x => (x.1⁻¹, -x.2) := by
  have hlen1 : (u.flip.change fun x => avoid k + |x|).steps.length = u.steps.length := by
    simp [Wall.flip, Wall.change, Wall.reverse]
  have hlen2 : ((u.change fun x => avoid k + |x|).steps.reverse.map fun x => (x.1⁻¹, -x.2)).length =
      u.steps.length := by simp [Wall.change]
  refine List.ext_get (by rw [hlen1, hlen2]) fun n h1 h2 => ?_
  have hn_rev : n < u.reverse.steps.length := by simpa [Wall.flip, Wall.change] using h1
  have hrev_len : u.reverse.steps.length = u.steps.length := by simp [Wall.reverse]
  let i : u.reverse.Idx := ⟨n, hn_rev⟩
  let j : u.Idx := Fin.rev (Fin.cast hrev_len i)
  have hflip_len : u.flip.steps.length = u.steps.length := by simp [Wall.flip, Wall.change, Wall.reverse]
  let i' : u.flip.Idx := ⟨n, by omega⟩
  have hpos_i' : u.flip.pos i' = u.reverse.pos i := by
    simp [Wall.flip, Wall.change, Wall.pos, i', i, List.get_eq_getElem]
  have hn_u : n < u.steps.length := hrev_len ▸ hn_rev
  have hpos_i : u.reverse.pos i = (u.pos j)⁻¹ := by
    have hidx : u.steps.length - 1 - n = u.steps.length - (n + 1) := by omega
    unfold Wall.pos
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [Wall.reverse, List.getElem_map, List.getElem_reverse, j, i, Fin.val_rev, hidx]
    rfl
  have hval_flip : u.flip.val (u.flip.pos i') = -u.prior (u.pos j) := by
    rw [hpos_i']
    change (u.reverse.change (fun x => -x)).val (u.reverse.pos i) = _
    rw [val_change_eq (valid_reverse hu), (val_reverse_pos hu i).1]
  have hprior_flip : u.flip.prior (u.flip.pos i') = -u.val (u.pos j) := by
    have hsub := val_sub_prior_pos (valid_flip hu) i'
    have hdiff_i' : u.flip.diff i' = u.diff j := by
      have h := congrArg (fun l : List (ℝ × ℝ) => l[n]?) (flip_steps_eq hu)
      have hL' : u.flip.steps[n]? = some (u.flip.steps[n]'(by omega)) :=
        List.getElem?_eq_getElem (by omega)
      have hR' : (u.steps.reverse.map fun x => (x.1⁻¹, x.2))[n]? =
          some ((u.steps.reverse.map fun x => (x.1⁻¹, x.2))[n]'(by simpa using hn_u)) :=
        List.getElem?_eq_getElem (by simpa using hn_u)
      rw [hL', hR', Option.some.injEq] at h
      have h2'' := congrArg Prod.snd h
      change (u.flip.steps[n]'(by omega)).2 = u.diff j
      rw [h2'']
      have hidx : u.steps.length - 1 - n = u.steps.length - (n + 1) := by omega
      unfold Wall.diff
      rw [List.get_eq_getElem]
      simp only [List.getElem_map, List.getElem_reverse, j, i, Fin.val_rev, hidx]
      rfl
    have hsub_u := val_sub_prior_pos hu j
    linarith
  have hL : (u.flip.change fun x => avoid k + |x|).steps.get ⟨n, h1⟩ =
      ((u.pos j)⁻¹, (avoid k + |u.flip.val (u.flip.pos i')|) - (avoid k + |u.flip.prior (u.flip.pos i')|)) := by
    have hpos_eq : u.flip.pos i' = (u.pos j)⁻¹ := hpos_i'.trans hpos_i
    simp only [Wall.change, List.get_eq_getElem, List.getElem_map]
    exact Prod.ext (by simpa [Wall.pos, List.get_eq_getElem, i'] using hpos_eq)
      (by simp [Wall.pos, List.get_eq_getElem, i'])
  have hR : ((u.change fun x => avoid k + |x|).steps.reverse.map fun x => (x.1⁻¹, -x.2)).get ⟨n, h2⟩ =
      ((u.pos j)⁻¹, -((avoid k + |u.val (u.pos j)|) - (avoid k + |u.prior (u.pos j)|))) := by
    have hidx : u.steps.length - 1 - n = u.steps.length - (n + 1) := by omega
    unfold Wall.pos
    rw [List.get_eq_getElem, List.get_eq_getElem]
    simp only [Wall.change, List.getElem_map, List.getElem_reverse,
      j, i, Fin.val_rev, List.length_map, hidx]
    rfl
  rw [hL, hR, hval_flip, hprior_flip, abs_neg, abs_neg]
  ext
  · rfl
  · dsimp only; ring

end Wall

/-! ### `Profile` legality, endpoints, and exact `turned_protectedWord_eq_check` -/

theorem Side.opp_opp (s : Side) : s.opp.opp = s := by
  cases s <;> rfl

theorem Side.opp_sign (s : Side) : s.opp.sign = -s.sign := by
  cases s <;> simp [Side.opp, Side.sign]

theorem Side.sign_sq (s : Side) : s.sign * s.sign = 1 := by
  cases s <;> norm_num [Side.sign]

theorem Side.abs_sign (s : Side) : |s.sign| = 1 := by
  cases s <;> norm_num [Side.sign]

namespace Profile

theorem required_turned (p : Profile) (s : Side) :
    p.turned.required s ↔ p.required s.opp := by
  unfold Profile.required Profile.turned
  cases ho : p.one with
  | none => simp
  | some s₀ =>
    cases s <;> cases s₀ <;> simp [Side.opp]

theorem turned_valid {p : Profile} (hp : p.valid) : p.turned.valid := by
  refine ⟨fun s => Wall.valid_flip (hp.1 s.opp), fun h => ?_⟩
  apply hp.2
  intro hnone
  apply h
  simp [Profile.turned, hnone]

/-- `Word.cum` of `Wall.marks u s` equals `u.val r` for every `r ≥ 0` when `u.valid`. -/
theorem cum_marks_eq_val {u : Wall} (hu : u.valid) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    let l := u.marks s
    (∑ i : Fin l.length, if |(l.get i).1| ≤ r then (l.get i).2 else 0) = u.val r := by
  intro l
  have hlen : l.length = u.steps.length + 1 := by simp [l, Wall.marks]
  rw [Fintype.sum_equiv (finCongr hlen) _ (fun i : Fin (u.steps.length + 1) =>
      if |(l.get (Fin.cast hlen.symm i)).1| ≤ r then (l.get (Fin.cast hlen.symm i)).2 else 0)
      (fun i => by simp)]
  rw [Fin.sum_univ_succ]
  have hhead : (if |(l.get (Fin.cast hlen.symm 0)).1| ≤ r then
      (l.get (Fin.cast hlen.symm 0)).2 else 0) = u.bottom := by
    change (if |(0 : ℝ)| ≤ r then u.bottom else 0) = u.bottom
    simp [hr]
  rw [hhead]
  unfold Wall.val
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hget : l.get (Fin.cast hlen.symm i.succ) = (s.sign * u.pos i, u.diff i) := by
    unfold Wall.pos Wall.diff
    change ((0, u.bottom) :: u.steps.map fun x => (s.sign * x.1, x.2))[(i : ℕ) + 1] =
      (s.sign * u.steps[(i : ℕ)].1, u.steps[(i : ℕ)].2)
    simp
  rw [hget, abs_mul, Side.abs_sign, one_mul, abs_of_pos (hu.2 i)]

theorem total_marks_eq_top (u : Wall) (s : Side) :
    let l := u.marks s
    (∑ i : Fin l.length, (l.get i).2) = u.top := by
  intro l
  have hlen : l.length = u.steps.length + 1 := by simp [l, Wall.marks]
  rw [Fintype.sum_equiv (finCongr hlen) _ (fun i : Fin (u.steps.length + 1) =>
      (l.get (Fin.cast hlen.symm i)).2) (fun i => by simp)]
  rw [Fin.sum_univ_succ]
  show u.bottom + _ = u.bottom + _
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold Wall.diff
  rw [List.get_eq_getElem, List.get_eq_getElem]
  change (((0, u.bottom) :: u.steps.map fun x => (s.sign * x.1, x.2))[(i : ℕ) + 1]).2 = _
  simp

theorem marks_ordered_left {u : Wall} (hu : u.valid) :
    let l := u.marks .left
    Antitone (fun i : Fin l.length => (l.get i).1) ∧ ∀ i : Fin l.length, (l.get i).1 ≤ 0 := by
  intro l
  have hval : ∀ i : Fin l.length, (l.get i).1 =
      if h0 : (i : ℕ) = 0 then 0 else -u.pos ⟨(i : ℕ) - 1, by
        have := i.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ := by
    intro i
    cases i using Fin.cases with
    | zero => simp [l, Wall.marks]
    | succ j =>
      have hne : ((j.succ : Fin l.length) : ℕ) ≠ 0 := Nat.succ_ne_zero _
      rw [dif_neg hne]
      unfold Wall.pos
      change (((0, u.bottom) :: u.steps.map fun x => (Side.left.sign * x.1, x.2))[(j : ℕ) + 1]'(by
          simpa [l, Wall.marks] using j.succ.2)).1 =
        -(u.steps[(j : ℕ)]'(by simpa [l, Wall.marks] using j.2)).1
      simp [Side.sign]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · dsimp only
    rw [hval i, hval j]
    split_ifs with hj hi hi
    · exact le_rfl
    · have : (i : ℕ) ≤ (j : ℕ) := hij; omega
    · linarith [hu.2 ⟨(j : ℕ) - 1, by
        have := j.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩]
    · have hle : (⟨(i : ℕ) - 1, by
          have := i.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ : u.Idx) ≤
        ⟨(j : ℕ) - 1, by
          have := j.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ := by
        show (i : ℕ) - 1 ≤ (j : ℕ) - 1; have : (i : ℕ) ≤ (j : ℕ) := hij; omega
      linarith [hu.1.monotone hle]
  · rw [hval i]
    split_ifs with hi
    · exact le_rfl
    · linarith [hu.2 ⟨(i : ℕ) - 1, by
        have := i.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩]

theorem marks_ordered_right {u : Wall} (hu : u.valid) :
    let l := u.marks .right
    Monotone (fun i : Fin l.length => (l.get i).1) ∧ ∀ i : Fin l.length, 0 ≤ (l.get i).1 := by
  intro l
  have hval : ∀ i : Fin l.length, (l.get i).1 =
      if h0 : (i : ℕ) = 0 then 0 else u.pos ⟨(i : ℕ) - 1, by
        have := i.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ := by
    intro i
    cases i using Fin.cases with
    | zero => simp [l, Wall.marks]
    | succ j =>
      have hne : ((j.succ : Fin l.length) : ℕ) ≠ 0 := Nat.succ_ne_zero _
      rw [dif_neg hne]
      unfold Wall.pos
      change (((0, u.bottom) :: u.steps.map fun x => (Side.right.sign * x.1, x.2))[(j : ℕ) + 1]'(by
          simpa [l, Wall.marks] using j.succ.2)).1 =
        (u.steps[(j : ℕ)]'(by simpa [l, Wall.marks] using j.2)).1
      simp [Side.sign]
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · dsimp only
    rw [hval i, hval j]
    split_ifs with hi hj hj
    · exact le_rfl
    · exact (hu.2 _).le
    · have : (i : ℕ) ≤ (j : ℕ) := hij; omega
    · have hle : (⟨(i : ℕ) - 1, by
          have := i.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ : u.Idx) ≤
        ⟨(j : ℕ) - 1, by
          have := j.2; simp only [l, Wall.marks, List.length_cons, List.length_map] at this; omega⟩ := by
        show (i : ℕ) - 1 ≤ (j : ℕ) - 1; have : (i : ℕ) ≤ (j : ℕ) := hij; omega
      exact hu.1.monotone hle
  · rw [hval i]
    split_ifs with hi
    · exact le_rfl
    · exact (hu.2 _).le

theorem wordFor_ordered {p : Profile} (hp : p.valid) (k : ℝ) (f : ℝ → ℝ) :
    (p.wordFor k f).ordered := by
  have hord_mk : ∀ {l r : Marks},
      (Antitone (fun i : Fin l.length => (l.get i).1) ∧ ∀ i : Fin l.length, (l.get i).1 ≤ 0) →
      (Monotone (fun i : Fin r.length => (r.get i).1) ∧ ∀ i : Fin r.length, 0 ≤ (r.get i).1) →
      Word.ordered ⟨l, r⟩ := fun h1 h2 => ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hL_ok : Antitone (fun i : Fin ([(0, p.r)] : Marks).length => (([(0, p.r)] : Marks).get i).1) ∧
      ∀ i : Fin ([(0, p.r)] : Marks).length, (([(0, p.r)] : Marks).get i).1 ≤ 0 :=
    ⟨fun i j _ => by fin_cases i; fin_cases j; exact le_rfl, fun i => by fin_cases i; exact le_rfl⟩
  have hR_ok : Monotone (fun i : Fin ([(0, p.r)] : Marks).length => (([(0, p.r)] : Marks).get i).1) ∧
      ∀ i : Fin ([(0, p.r)] : Marks).length, 0 ≤ (([(0, p.r)] : Marks).get i).1 :=
    ⟨fun i j _ => by fin_cases i; fin_cases j; exact le_rfl, fun i => by fin_cases i; exact le_rfl⟩
  by_cases hL : p.required .left <;> by_cases hR : p.required .right
  · rw [show p.wordFor k f = ⟨((p.wall .left).change fun x => avoid k + f x).marks .left,
        ((p.wall .right).change fun x => avoid k + f x).marks .right⟩ by
      simp [Profile.wordFor, Profile.wallWeights, hL, hR]]
    exact hord_mk (marks_ordered_left (Wall.valid_change (hp.1 .left) _))
      (marks_ordered_right (Wall.valid_change (hp.1 .right) _))
  · rw [show p.wordFor k f = ⟨((p.wall .left).change fun x => avoid k + f x).marks .left, [(0, p.r)]⟩ by
      simp [Profile.wordFor, Profile.wallWeights, hL, hR]]
    exact hord_mk (marks_ordered_left (Wall.valid_change (hp.1 .left) _)) hR_ok
  · rw [show p.wordFor k f = ⟨[(0, p.r)], ((p.wall .right).change fun x => avoid k + f x).marks .right⟩ by
      simp [Profile.wordFor, Profile.wallWeights, hL, hR]]
    exact hord_mk hL_ok (marks_ordered_right (Wall.valid_change (hp.1 .right) _))
  · rw [show p.wordFor k f = ⟨[(0, p.r)], [(0, p.r)]⟩ by
      simp [Profile.wordFor, Profile.wallWeights, hL, hR]]
    exact hord_mk hL_ok hR_ok

theorem wordFor_cum {p : Profile} (hp : p.valid) (k : ℝ) (f : ℝ → ℝ) (s : Side) {r : ℝ}
    (hr : 0 ≤ r) :
    (p.wordFor k f).cum s r =
      if p.required s then avoid k + f ((p.wall s).val r) else p.r := by
  have hside : (p.wordFor k f).atSide s = p.wallWeights k f s := by
    cases s <;> rfl
  unfold Word.cum
  rw [hside]
  unfold Profile.wallWeights
  split_ifs with hs
  · rw [cum_marks_eq_val (Wall.valid_change (hp.1 s) _) s hr,
      Wall.val_change_eq (hp.1 s)]
  · simp [hr]

theorem wordFor_total {p : Profile} (hp : p.valid) (k : ℝ) (f : ℝ → ℝ) (s : Side) :
    (p.wordFor k f).total s =
      if p.required s then avoid k + f ((p.wall s).top) else p.r := by
  have hside : (p.wordFor k f).atSide s = p.wallWeights k f s := by
    cases s <;> rfl
  unfold Word.total
  rw [hside]
  unfold Profile.wallWeights
  split_ifs with hs
  · rw [total_marks_eq_top _ s, Wall.top_change_eq (hp.1 s)]
  · simp

theorem protectedWord_legal {p : Profile} (hp : p.valid) {k : ℝ} (hk : 0 < k) :
    (p.protectedWord k).legal := by
  refine ⟨wordFor_ordered hp k abs, fun s r hr => ?_⟩
  rw [IGBlueprint.Profile.protectedWord, wordFor_cum hp k abs s hr]
  split_ifs with hs
  · unfold avoid; linarith [abs_nonneg ((p.wall s).val r)]
  · apply hp.2
    intro hnone; exact hs (Or.inl hnone)

theorem protectedWord_ready {p : Profile} (hp : p.valid) {k : ℝ} (hk : 0 < k) :
    (p.protectedWord k).ready :=
  N5_2.ready_of_legal (protectedWord_legal hp hk)

theorem actual_ordered {p : Profile} (hp : p.valid) (k : ℝ) : (p.actual k).ordered :=
  wordFor_ordered hp k id

theorem actual_ready_of_endsOK {p : Profile} (hp : p.valid) (he : p.endsOK) {k : ℝ} (hk : 0 < k) :
    (p.actual k).ready := by
  refine ⟨actual_ordered hp k, ?_⟩
  have hside : ∀ s : Side, -2 < (p.actual k).cum s 0 := fun s => by
    rw [IGBlueprint.Profile.actual, wordFor_cum hp k id s le_rfl]
    split_ifs with hs
    · have h0 : (p.wall s).val 0 = (p.wall s).bottom :=
        Wall.val_of_lt_pos fun i => (hp.1 s).2 i
      rw [h0]; simp only [id_eq]; unfold avoid; linarith [hk, (he s hs).1]
    · exact hp.2 fun hnone => hs (Or.inl hnone)
  have hsum_eq : ∀ d : Side,
      (∑ i ∈ Finset.univ.filter (fun i => (((p.actual k).atSide d).get i).1 = 0),
        (((p.actual k).atSide d).get i).2) = (p.actual k).cum d 0 := fun d => by
    unfold Word.cum; rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by simp [abs_nonpos_iff]
  simp only [InteractingSLE.ForceWord.ThresholdCondition, not_or, not_le]
  have hL : (∑ i ∈ Finset.univ.filter (fun i => (p.actual k).xL i = 0), (p.actual k).ρL i) =
      (p.actual k).cum .left 0 := hsum_eq .left
  have hR : (∑ j ∈ Finset.univ.filter (fun j => (p.actual k).xR j = 0), (p.actual k).ρR j) =
      (p.actual k).cum .right 0 := hsum_eq .right
  rw [hL, hR]
  exact ⟨hside .left, hside .right⟩

theorem actual_ends_eq_protected_of_endsOK {p : Profile} (hp : p.valid) (he : p.endsOK) (k : ℝ)
    (s : Side) :
    (p.actual k).cum s 0 = (p.protectedWord k).cum s 0 ∧
    (p.actual k).total s = (p.protectedWord k).total s := by
  rw [IGBlueprint.Profile.actual, IGBlueprint.Profile.protectedWord,
    wordFor_cum hp k id s le_rfl, wordFor_cum hp k abs s le_rfl,
    wordFor_total hp k id s, wordFor_total hp k abs s]
  split_ifs with hs
  · have h0 : (p.wall s).val 0 = (p.wall s).bottom :=
      Wall.val_of_lt_pos fun i => (hp.1 s).2 i
    rw [h0, abs_of_nonneg (he s hs).1, abs_of_nonneg (he s hs).2]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- **Exact equality `p.turned.protectedWord k = (p.protectedWord k).check` as `Word`s!** -/
theorem turned_protectedWord_eq_check {p : Profile} (hp : p.valid) (k : ℝ) :
    p.turned.protectedWord k = (p.protectedWord k).check := by
  have hside : ∀ s : Side,
      p.turned.wallWeights k abs s = (p.protectedWord k).checkSide s.opp := by
    intro s
    unfold Profile.wallWeights Word.checkSide
    have hreq : p.turned.required s ↔ p.required s.opp := required_turned p s
    have hat : (p.protectedWord k).atSide s.opp = p.wallWeights k abs s.opp := by
      cases s <;> rfl
    have htot_eq : (p.protectedWord k).total s.opp =
        if p.required s.opp then avoid k + |(p.wall s.opp).top| else p.r :=
      wordFor_total hp k abs s.opp
    rw [hat, htot_eq]
    by_cases hs : p.required s.opp
    · have hst : p.turned.required s := hreq.2 hs
      simp only [hst, hs, ↓reduceIte]
      unfold Wall.marks Profile.wallWeights
      simp only [hs, ↓reduceIte, Profile.turned, Side.opp_opp]
      set u := p.wall s.opp
      have hu : u.valid := hp.1 s.opp
      -- Head: `(0, avoid k + |u.flip.bottom|)` = `(0, avoid k + |u.top|)`
      have hhead : ((0 : ℝ), (u.flip.change fun x => avoid k + |x|).bottom) = ((0 : ℝ), avoid k + |u.top|) := by
        simp [Wall.change, Wall.bottom_flip_eq, abs_neg]
      -- Filter `(0, ...) :: tail` removes head and keeps all of `tail` (since `s.opp.sign * pos ≠ 0`)
      have hfilt : ((u.change fun x => avoid k + |x|).marks s.opp).filter (fun m => m.1 ≠ 0) =
          (u.change fun x => avoid k + |x|).steps.map fun x => (s.opp.sign * x.1, x.2) := by
        unfold Wall.marks
        simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.filter_eq_self]
        intro m hm
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 hx
        have hpos : 0 < x.1 := by
          have h1 := (Wall.valid_change hu (fun y => avoid k + |y|)).2 i
          have h2 : ((u.change fun y => avoid k + |y|).steps.get i).1 = x.1 := congrArg Prod.fst hi
          exact h2 ▸ h1
        have hsn : s.opp.sign ≠ 0 := by cases s <;> norm_num [Side.opp, Side.sign]
        simpa using mul_ne_zero hsn hpos.ne'
      rw [hfilt, ← List.map_reverse, List.map_map, Wall.flip_change_abs_steps_eq hu k,
        List.map_map]
      refine congrArg₂ List.cons hhead ?_
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      ext
      · dsimp only; cases s <;> (simp [Side.opp, Side.sign]; try ring)
      · rfl
    · have hst : ¬ p.turned.required s := fun h => hs (hreq.1 h)
      rw [if_neg hst, if_neg hs]
      simp [Profile.wallWeights, Profile.turned, hs]
  unfold Profile.protectedWord Profile.wordFor Word.check
  congr 1
  · exact hside .left
  · exact hside .right

/-! ### Single-jump `atMostOne` protected word at the fixed point `x = 1` -/

/-- Single-jump protected wall at the inversion fixed point `x = 1`. -/
def singleWall (k : ℝ) (u : Wall) : Wall :=
  ⟨avoid k + |u.bottom|, [(1, |u.top| - |u.bottom|)]⟩

/-- Single-jump `atMostOne` protected word matching `p.protectedWord k` at both ends. -/
def singleProtectedWord (p : Profile) (k : ℝ) : Word :=
  ⟨if p.required .left then (singleWall k (p.wall .left)).marks .left else [(0, p.r)],
   if p.required .right then (singleWall k (p.wall .right)).marks .right else [(0, p.r)]⟩

theorem singleWall_valid (k : ℝ) (u : Wall) : (singleWall k u).valid := by
  refine ⟨fun i j hij => ?_, fun i => by fin_cases i; norm_num [singleWall, Wall.pos]⟩
  fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)

theorem singleProtectedWord_ordered (p : Profile) (k : ℝ) :
    (singleProtectedWord p k).ordered := by
  have hord_mk : ∀ {l r : Marks},
      (Antitone (fun i : Fin l.length => (l.get i).1) ∧ ∀ i : Fin l.length, (l.get i).1 ≤ 0) →
      (Monotone (fun i : Fin r.length => (r.get i).1) ∧ ∀ i : Fin r.length, 0 ≤ (r.get i).1) →
      Word.ordered ⟨l, r⟩ := fun h1 h2 => ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hL_ok : Antitone (fun i : Fin ([(0, p.r)] : Marks).length => (([(0, p.r)] : Marks).get i).1) ∧
      ∀ i : Fin ([(0, p.r)] : Marks).length, (([(0, p.r)] : Marks).get i).1 ≤ 0 :=
    ⟨fun i j _ => by fin_cases i; fin_cases j; exact le_rfl, fun i => by fin_cases i; exact le_rfl⟩
  have hR_ok : Monotone (fun i : Fin ([(0, p.r)] : Marks).length => (([(0, p.r)] : Marks).get i).1) ∧
      ∀ i : Fin ([(0, p.r)] : Marks).length, 0 ≤ (([(0, p.r)] : Marks).get i).1 :=
    ⟨fun i j _ => by fin_cases i; fin_cases j; exact le_rfl, fun i => by fin_cases i; exact le_rfl⟩
  by_cases hL : p.required .left <;> by_cases hR : p.required .right
  · rw [show singleProtectedWord p k = ⟨(singleWall k (p.wall .left)).marks .left,
        (singleWall k (p.wall .right)).marks .right⟩ by simp [singleProtectedWord, hL, hR]]
    exact hord_mk (marks_ordered_left (singleWall_valid k (p.wall .left)))
      (marks_ordered_right (singleWall_valid k (p.wall .right)))
  · rw [show singleProtectedWord p k = ⟨(singleWall k (p.wall .left)).marks .left, [(0, p.r)]⟩ by
      simp [singleProtectedWord, hL, hR]]
    exact hord_mk (marks_ordered_left (singleWall_valid k (p.wall .left))) hR_ok
  · rw [show singleProtectedWord p k = ⟨[(0, p.r)], (singleWall k (p.wall .right)).marks .right⟩ by
      simp [singleProtectedWord, hL, hR]]
    exact hord_mk hL_ok (marks_ordered_right (singleWall_valid k (p.wall .right)))
  · rw [show singleProtectedWord p k = ⟨[(0, p.r)], [(0, p.r)]⟩ by simp [singleProtectedWord, hL, hR]]
    exact hord_mk hL_ok hR_ok

theorem singleProtectedWord_legal {p : Profile} (hp : p.valid) {k : ℝ} (hk : 0 < k) :
    (singleProtectedWord p k).legal := by
  refine ⟨singleProtectedWord_ordered p k, fun s r hr => ?_⟩
  have hside : (singleProtectedWord p k).atSide s =
      if p.required s then (singleWall k (p.wall s)).marks s else [(0, p.r)] := by
    cases s <;> rfl
  unfold Word.cum
  rw [hside]
  split_ifs with hs
  · rw [cum_marks_eq_val (singleWall_valid k _) s hr]
    unfold singleWall Wall.val Wall.pos Wall.diff Wall.Idx
    simp only [List.length_cons, List.length_nil, zero_add]
    rw [Fin.sum_univ_one]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero]
    split_ifs <;> unfold avoid <;> linarith [abs_nonneg (p.wall s).bottom, abs_nonneg (p.wall s).top]
  · simp [hr]; exact hp.2 fun hnone => hs (Or.inl hnone)

theorem singleProtectedWord_atMostOne (p : Profile) (k : ℝ) :
    (singleProtectedWord p k).atMostOne := by
  intro s x hx y hy
  have hside : (singleProtectedWord p k).atSide s =
      if p.required s then (singleWall k (p.wall s)).marks s else [(0, p.r)] := by
    cases s <;> rfl
  have hmem : ∀ z, z ∈ (singleProtectedWord p k).sites s \ {0} → z = s.sign := by
    intro z ⟨⟨b, hzb⟩, hz0⟩
    rw [hside] at hzb
    split_ifs at hzb with hs
    · simp only [singleWall, Wall.marks, List.map_cons, List.map_nil, mul_one,
        List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hzb
      rcases hzb with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd rfl hz0
      · rfl
    · simp only [List.mem_singleton, Prod.mk.injEq] at hzb
      exact absurd hzb.1 hz0
  rw [hmem x hx, hmem y hy]

theorem singleProtectedWord_ends_eq {p : Profile} (hp : p.valid) (k : ℝ) (s : Side) :
    (singleProtectedWord p k).cum s 0 = (p.protectedWord k).cum s 0 ∧
    (singleProtectedWord p k).total s = (p.protectedWord k).total s := by
  have hside : (singleProtectedWord p k).atSide s =
      if p.required s then (singleWall k (p.wall s)).marks s else [(0, p.r)] := by
    cases s <;> rfl
  rw [IGBlueprint.Profile.protectedWord, wordFor_cum hp k abs s le_rfl, wordFor_total hp k abs s]
  unfold Word.cum Word.total
  rw [hside]
  split_ifs with hs
  · rw [cum_marks_eq_val (singleWall_valid k _) s le_rfl, total_marks_eq_top]
    have h0 : (p.wall s).val 0 = (p.wall s).bottom :=
      Wall.val_of_lt_pos fun i => (hp.1 s).2 i
    rw [h0]
    constructor
    · unfold singleWall Wall.val Wall.pos Wall.diff Wall.Idx
      simp only [List.length_cons, List.length_nil, zero_add]
      rw [Fin.sum_univ_one]
      simp
    · unfold singleWall Wall.top Wall.diff Wall.Idx
      simp only [List.length_cons, List.length_nil, zero_add]
      rw [Fin.sum_univ_one]
      simp
  · simp

/-- **Exact equality `singleProtectedWord p.turned k = (singleProtectedWord p k).check`!** -/
theorem turned_singleProtectedWord_eq_check {p : Profile} (hp : p.valid) (k : ℝ) :
    singleProtectedWord p.turned k = (singleProtectedWord p k).check := by
  have hside : ∀ s : Side,
      (if p.turned.required s then (singleWall k (p.turned.wall s)).marks s else [(0, p.turned.r)]) =
      (singleProtectedWord p k).checkSide s.opp := by
    intro s
    have hreq : p.turned.required s ↔ p.required s.opp := required_turned p s
    have hat : (singleProtectedWord p k).atSide s.opp =
        if p.required s.opp then (singleWall k (p.wall s.opp)).marks s.opp else [(0, p.r)] := by
      cases s <;> rfl
    unfold Word.checkSide
    rw [hat]
    by_cases hs : p.required s.opp
    · have hst : p.turned.required s := hreq.2 hs
      rw [if_pos hst, if_pos hs]
      have htot : (singleProtectedWord p k).total s.opp = avoid k + |(p.wall s.opp).top| := by
        rw [(singleProtectedWord_ends_eq hp k s.opp).2, IGBlueprint.Profile.protectedWord,
          wordFor_total hp k abs s.opp, if_pos hs]
      rw [htot]
      have hbot : |(p.wall s.opp).flip.bottom| = |(p.wall s.opp).top| := by
        rw [Wall.bottom_flip_eq, abs_neg]
      have htop : |(p.wall s.opp).flip.top| = |(p.wall s.opp).bottom| := by
        rw [Wall.top_flip_eq (hp.1 s.opp), abs_neg]
      have hwall : p.turned.wall s = (p.wall s.opp).flip := rfl
      rw [hwall]
      cases s <;> simp only [Side.opp] at hbot htop ⊢ <;>
        simp [singleWall, Wall.marks, Side.sign, hbot, htop] <;> ring
    · have hst : ¬ p.turned.required s := fun h => hs (hreq.1 h)
      rw [if_neg hst, if_neg hs]
      have htot : (singleProtectedWord p k).total s.opp = p.r := by
        rw [(singleProtectedWord_ends_eq hp k s.opp).2, IGBlueprint.Profile.protectedWord,
          wordFor_total hp k abs s.opp, if_neg hs]
      rw [htot]
      simp [Profile.turned]
  unfold singleProtectedWord Word.check
  congr 1
  · exact hside .left
  · exact hside .right

/-! ### One-shore factor `shoreF` and its exact ratio / reversal / scaling / padding identities -/

/-- One-shore factor `F_b(D, H)` of `IG.tex` line 2847 (in exact padding-invariant form) for
separated increments `b : Fin m → ℝ`, initial cumulative `s0 : ℝ`, positive side derivatives
`D : Fin m → ℝ`, and strictly increasing positive `H : Fin m → ℝ`. -/
def shoreF (k : ℝ) {m : ℕ} (s0 : ℝ) (b D H : Fin m → ℝ) : ℝ :=
  (∏ i : Fin m, D i ^ hExponent k (b i)) *
  (∏ i : Fin m, ∏ j : Fin m, if i < j then (1 - H i / H j) ^ (b i * b j / (2 * k)) else 1) *
  (∏ i : Fin m, H i ^
    (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
     hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0)))

theorem shoreF_pos (k : ℝ) {m : ℕ} (s0 : ℝ) (b D H : Fin m → ℝ)
    (hD : ∀ i, 0 < D i) (hH : ∀ i, 0 < H i) (hHmono : StrictMono H) :
    0 < shoreF k s0 b D H := by
  unfold shoreF
  refine mul_pos (mul_pos ?_ ?_) ?_
  · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hD i) _
  · refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    split_ifs with hij
    · have hlt : H i / H j < 1 := (div_lt_one (hH j)).2 (hHmono hij)
      exact Real.rpow_pos_of_pos (by linarith) _
    · exact one_pos
  · exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hH i) _

/-- **Exact scaling of `shoreF` under `H ↦ c • H` (`c > 0`):**
`shoreF k s0 b D (c • H) = c ^ (h(s0 + ∑ b) - h(s0)) * shoreF k s0 b D H`. -/
theorem shoreF_scale_H (k : ℝ) {m : ℕ} (s0 : ℝ) (b D H : Fin m → ℝ) {c : ℝ} (hc : 0 < c)
    (hH : ∀ i, 0 < H i) :
    shoreF k s0 b D (fun i => c * H i) =
      c ^ (hExponent k (s0 + ∑ i : Fin m, b i) - hExponent k s0) * shoreF k s0 b D H := by
  unfold shoreF
  have hP2 : (∏ i : Fin m, ∏ j : Fin m, if i < j then
      (1 - (c * H i) / (c * H j)) ^ (b i * b j / (2 * k)) else 1) =
    (∏ i : Fin m, ∏ j : Fin m, if i < j then
      (1 - H i / H j) ^ (b i * b j / (2 * k)) else 1) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
      split_ifs
      · rw [mul_div_mul_left _ _ hc.ne']
      · rfl
  have hP3 : (∏ i : Fin m, (c * H i) ^
      (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
       hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0))) =
    c ^ (hExponent k (s0 + ∑ i : Fin m, b i) - hExponent k s0) *
    (∏ i : Fin m, H i ^
      (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
       hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0))) := by
    have hsplit : ∀ i : Fin m,
        (c * H i) ^ (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
          hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0)) =
        c ^ (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
          hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0)) *
        H i ^ (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
          hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0)) := fun i =>
      Real.mul_rpow hc.le (hH i).le
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [← Real.rpow_sum_of_pos hc]
    congr 1
    -- Telescoping sum over `Fin m`:
    let S : ℕ → ℝ := fun n =>
      hExponent k (s0 + ∑ r : Fin m, if (r : ℕ) < n then b r else 0)
    have hterm : ∀ i : Fin m,
        hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
        hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0) =
        S ((i : ℕ) + 1) - S (i : ℕ) := fun i => by
      dsimp only [S]
      congr 2
      · congr 1; refine Finset.sum_congr rfl fun r _ => ?_
        have hlt : r ≤ i ↔ (r : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_iff.symm
        by_cases h : r ≤ i
        · rw [if_pos h, if_pos (hlt.1 h)]
        · rw [if_neg h, if_neg (fun h' => h (hlt.2 h'))]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun n => S (n + 1) - S n) m, Finset.sum_range_sub]
    dsimp only [S]
    have h0 : (∑ r : Fin m, if (r : ℕ) < 0 then b r else 0) = 0 := by simp
    have hm : (∑ r : Fin m, if (r : ℕ) < m then b r else 0) = ∑ r : Fin m, b r :=
      Finset.sum_congr rfl fun r _ => by simp [r.2]
    rw [h0, hm, add_zero]
  rw [hP2, hP3]; ring

/-- **Exact formula for `shoreF` in terms of raw derivatives `g' i = D i * H i / x i` and
differences `H j - H i` (`IG.tex` lines 2838–2854):**
For `k ≠ 0`, `x i > 0`, `D i = x i * g' i / H i`, `H` positive & strictly increasing:
`∏ i, g' i ^ h(b i) * ∏_{i < j} (H j - H i) ^ (b i * b j / (2k)) * ∏ i, H i ^ (b i * s0 / (2k))
  = (∏ i, x i ^ (-h(b i))) * shoreF k s0 b D H`. -/
theorem raw_shore_prod_eq_shoreF {k : ℝ} (hk : k ≠ 0) {m : ℕ} (s0 : ℝ) (b x g' H : Fin m → ℝ)
    (hx : ∀ i, 0 < x i) (hg' : ∀ i, 0 < g' i) (hH : ∀ i, 0 < H i) (hHmono : StrictMono H) :
    (∏ i : Fin m, g' i ^ hExponent k (b i)) *
    (∏ i : Fin m, ∏ j : Fin m, if i < j then (H j - H i) ^ (b i * b j / (2 * k)) else 1) *
    (∏ i : Fin m, H i ^ (b i * s0 / (2 * k))) =
    (∏ i : Fin m, x i ^ (-hExponent k (b i))) *
      shoreF k s0 b (fun i => x i * g' i / H i) H := by
  have h1 : (∏ i : Fin m, g' i ^ hExponent k (b i)) =
      (∏ i : Fin m, x i ^ (-hExponent k (b i))) *
      (∏ i : Fin m, (x i * g' i / H i) ^ hExponent k (b i)) *
      (∏ i : Fin m, H i ^ hExponent k (b i)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hD : 0 < x i * g' i / H i := div_pos (mul_pos (hx i) (hg' i)) (hH i)
    rw [Real.rpow_neg (hx i).le, ← Real.inv_rpow (hx i).le,
      ← Real.mul_rpow (inv_pos.2 (hx i)).le hD.le,
      ← Real.mul_rpow (mul_pos (inv_pos.2 (hx i)) hD).le (hH i).le]
    congr 1; field_simp [(hx i).ne', (hH i).ne']
  have h2 : (∏ i : Fin m, ∏ j : Fin m, if i < j then (H j - H i) ^ (b i * b j / (2 * k)) else 1) =
      (∏ i : Fin m, ∏ j : Fin m, if i < j then (1 - H i / H j) ^ (b i * b j / (2 * k)) else 1) *
      (∏ j : Fin m, H j ^ ((∑ i : Fin m, if i < j then b i else 0) * b j / (2 * k))) := by
    have hsplit : ∀ i j : Fin m,
        (if i < j then (H j - H i) ^ (b i * b j / (2 * k)) else (1 : ℝ)) =
        (if i < j then (1 - H i / H j) ^ (b i * b j / (2 * k)) else 1) *
        (if i < j then H j ^ (b i * b j / (2 * k)) else 1) := fun i j => by
      split_ifs with hij
      · have hpos : 0 < 1 - H i / H j := sub_pos.2 ((div_lt_one (hH j)).2 (hHmono hij))
        rw [← Real.mul_rpow hpos.le (hH j).le]
        congr 1; field_simp [(hH j).ne']
      · simp
    simp_rw [hsplit, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hpow : (∏ i : Fin m, if i < j then H j ^ (b i * b j / (2 * k)) else (1 : ℝ)) =
        ∏ i : Fin m, H j ^ (if i < j then b i * b j / (2 * k) else 0) :=
      Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
    rw [hpow, ← Real.rpow_sum_of_pos (hH j)]
    congr 1
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h1, h2]
  unfold shoreF
  have hH_comb :
      (∏ i : Fin m, H i ^ hExponent k (b i)) *
      (∏ j : Fin m, H j ^ ((∑ i : Fin m, if i < j then b i else 0) * b j / (2 * k))) *
      (∏ i : Fin m, H i ^ (b i * s0 / (2 * k))) =
      ∏ i : Fin m, H i ^
        (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
         hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_add (hH i), ← Real.rpow_add (hH i)]
    congr 1
    have hle_split : (∑ r : Fin m, if r ≤ i then b r else 0) =
        (∑ r : Fin m, if r < i then b r else 0) + b i := by
      have h1 : ∀ r : Fin m, (if r ≤ i then b r else 0) =
          (if r < i then b r else 0) + (if r = i then b r else 0) := fun r => by
        by_cases hlt : r < i
        · simp [hlt, hlt.le, hlt.ne]
        · by_cases heq : r = i
          · simp [heq]
          · have hnot : ¬ r ≤ i := fun hle => hlt (lt_of_le_of_ne hle heq)
            simp [hlt, heq, hnot]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    rw [hle_split, ← add_assoc, hExponent_add_sub k _ _]
    ring
  calc _ = (∏ i : Fin m, x i ^ (-hExponent k (b i))) *
          ((∏ i : Fin m, (x i * g' i / H i) ^ hExponent k (b i)) *
           (∏ i : Fin m, ∏ j : Fin m, if i < j then (1 - H i / H j) ^ (b i * b j / (2 * k)) else 1)) *
          ((∏ i : Fin m, H i ^ hExponent k (b i)) *
           (∏ j : Fin m, H j ^ ((∑ i : Fin m, if i < j then b i else 0) * b j / (2 * k))) *
           (∏ i : Fin m, H i ^ (b i * s0 / (2 * k)))) := by ring
    _ = _ := by rw [hH_comb]; ring

/-- **Ratio of `shoreF` equals `Profile.factor` when `h(s'_i) = h(s_i)` at every interval (including `s0`)!** -/
theorem shoreF_ratio_eq_factor (k : ℝ) {m : ℕ} (s0 s0' : ℝ) (b b' D H : Fin m → ℝ)
    (hD : ∀ i, 0 < D i) (hH : ∀ i, 0 < H i) (hHmono : StrictMono H)
    (hh0 : hExponent k s0' = hExponent k s0)
    (hh_eq : ∀ i : Fin m,
      hExponent k (s0' + ∑ r : Fin m, if r ≤ i then b' r else 0) =
      hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0)) :
    shoreF k s0' b' D H / shoreF k s0 b D H =
      (∏ i : Fin m, D i ^ (hExponent k (b' i) - hExponent k (b i))) *
      (∏ i : Fin m, ∏ j : Fin m, if i < j then
        (1 - H i / H j) ^ ((b' i * b' j - b i * b j) / (2 * k)) else 1) := by
  unfold shoreF
  have hh_lt : ∀ i : Fin m,
      hExponent k (s0' + ∑ r : Fin m, if r < i then b' r else 0) =
      hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0) := by
    intro i
    cases hi : (i : ℕ) with
    | zero =>
      have h0 : ∀ f : Fin m → ℝ, (∑ r : Fin m, if r < i then f r else 0) = 0 := fun f =>
        Finset.sum_eq_zero fun r _ => if_neg (by show ¬ (r : ℕ) < (i : ℕ); omega)
      rw [h0, h0, add_zero, add_zero, hh0]
    | succ n =>
      let prev : Fin m := ⟨n, by have := i.2; omega⟩
      have heq : ∀ f : Fin m → ℝ, (∑ r : Fin m, if r < i then f r else 0) =
          ∑ r : Fin m, if r ≤ prev then f r else 0 := fun f =>
        Finset.sum_congr rfl fun r _ => by
          have : r < i ↔ r ≤ prev := by
            show (r : ℕ) < (i : ℕ) ↔ (r : ℕ) ≤ n; omega
          simp [this]
      rw [heq, heq, hh_eq prev]
  have hP3_eq : (∏ i : Fin m, H i ^
      (hExponent k (s0' + ∑ r : Fin m, if r ≤ i then b' r else 0) -
       hExponent k (s0' + ∑ r : Fin m, if r < i then b' r else 0))) =
    (∏ i : Fin m, H i ^
      (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
       hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0))) :=
    Finset.prod_congr rfl fun i _ => by rw [hh_eq i, hh_lt i]
  have hP3_pos : 0 < ∏ i : Fin m, H i ^
      (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
       hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0)) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hH i) _
  rw [hP3_eq, mul_div_mul_right _ _ hP3_pos.ne', mul_div_mul_comm]
  congr 1
  · rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => (Real.rpow_sub (hD i) _ _).symm
  · rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs with hij
    · have h1 : 0 < 1 - H i / H j := sub_pos.2 ((div_lt_one (hH j)).2 (hHmono hij))
      rw [← Real.rpow_sub h1, sub_div]
    · simp

/-- **Reversal identity for `shoreF` on a protected word (`IG.tex` lines 2864–2876):**
Reversing the list (`i ↦ Fin.rev i`), inverting `H` (`H' i = (H (Fin.rev i))⁻¹`), keeping `D' i = D (Fin.rev i)`,
negating increments (`b' i = -b (Fin.rev i)`), and starting from `s_end = s0 + ∑ b`,
the quotient `shoreF k s0 b D H / shoreF k s_end b' D' H'` equals `∏ i, D i ^ reversalExponent k (-b i)`! -/
theorem shoreF_div_reversed_eq_tilt (k : ℝ) {m : ℕ} (s0 : ℝ) (b D H : Fin m → ℝ)
    (hD : ∀ i, 0 < D i) (hH : ∀ i, 0 < H i) (hHmono : StrictMono H) :
    let s_end := s0 + ∑ i : Fin m, b i
    let b' : Fin m → ℝ := fun i => -b (Fin.rev i)
    let D' : Fin m → ℝ := fun i => D (Fin.rev i)
    let H' : Fin m → ℝ := fun i => (H (Fin.rev i))⁻¹
    shoreF k s0 b D H / shoreF k s_end b' D' H' =
      ∏ i : Fin m, D i ^ reversalExponent k (-b i) := by
  intro s_end b' D' H'
  have hP1 : (∏ i : Fin m, D i ^ hExponent k (b i)) /
      (∏ i : Fin m, D' i ^ hExponent k (b' i)) =
      ∏ i : Fin m, D i ^ reversalExponent k (-b i) := by
    have hrew : (∏ i : Fin m, D' i ^ hExponent k (b' i)) =
        ∏ i : Fin m, D i ^ hExponent k (-b i) :=
      Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp [D', b']
    rw [hrew, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_sub (hD i), hExponent_sub_neg]
  have hP2 : (∏ i : Fin m, ∏ j : Fin m, if i < j then
        (1 - H' i / H' j) ^ (b' i * b' j / (2 * k)) else 1) =
      (∏ i : Fin m, ∏ j : Fin m, if i < j then
        (1 - H i / H j) ^ (b i * b j / (2 * k)) else 1) := by
    trans (∏ i : Fin m, ∏ j : Fin m, if j < i then
        (1 - H j / H i) ^ (b j * b i / (2 * k)) else 1)
    · refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
      refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
      have hlt : i < j ↔ Fin.rev j < Fin.rev i := Fin.rev_lt_rev.symm
      by_cases h : i < j
      · simp only [Fin.revPerm_apply, h, hlt.1 h, ↓reduceIte, H', b', inv_div_inv, neg_mul_neg]
        congr 1; ring
      · simp [Fin.revPerm_apply, h, show ¬ Fin.rev j < Fin.rev i from fun hc => h (hlt.2 hc)]
    · rw [Finset.prod_comm]
  have hP3 : (∏ i : Fin m, H' i ^
        (hExponent k (s_end + ∑ r : Fin m, if r ≤ i then b' r else 0) -
         hExponent k (s_end + ∑ r : Fin m, if r < i then b' r else 0))) =
      (∏ i : Fin m, H i ^
        (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
         hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0))) := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    have hsum_le : s_end + ∑ r : Fin m, (if r ≤ i then b' r else 0) =
        s0 + ∑ r : Fin m, (if r < Fin.rev i then b r else 0) := by
      have h1 : (∑ r : Fin m, if r ≤ i then b' r else 0) =
          -∑ r : Fin m, if Fin.rev i ≤ r then b r else 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun r => ?_
        have : r ≤ i ↔ Fin.rev i ≤ Fin.rev r := Fin.rev_le_rev.symm
        by_cases hr : r ≤ i <;> simp [hr, this, b']
      have h2 : ∑ r : Fin m, b r =
          (∑ r : Fin m, if r < Fin.rev i then b r else 0) +
          (∑ r : Fin m, if Fin.rev i ≤ r then b r else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by
          by_cases h : r < Fin.rev i
          · simp [h, not_le.2 h]
          · simp [h, not_lt.1 h]
      simp only [s_end, h1]; linarith
    have hsum_lt : s_end + ∑ r : Fin m, (if r < i then b' r else 0) =
        s0 + ∑ r : Fin m, (if r ≤ Fin.rev i then b r else 0) := by
      have h1 : (∑ r : Fin m, if r < i then b' r else 0) =
          -∑ r : Fin m, if Fin.rev i < r then b r else 0 := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv Fin.revPerm _ _ fun r => ?_
        have : r < i ↔ Fin.rev i < Fin.rev r := Fin.rev_lt_rev.symm
        by_cases hr : r < i <;> simp [hr, this, b']
      have h2 : ∑ r : Fin m, b r =
          (∑ r : Fin m, if r ≤ Fin.rev i then b r else 0) +
          (∑ r : Fin m, if Fin.rev i < r then b r else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by
          by_cases h : r ≤ Fin.rev i
          · simp [h, not_lt.2 h]
          · simp [h, not_le.1 h]
      simp only [s_end, h1]; linarith
    rw [hsum_le, hsum_lt]
    simp only [H', Fin.revPerm_apply, Real.inv_rpow (hH _).le, ← Real.rpow_neg (hH _).le, neg_sub]
  have hP2_pos : 0 < ∏ i : Fin m, ∏ j : Fin m, if i < j then
      (1 - H i / H j) ^ (b i * b j / (2 * k)) else 1 :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => by
      split_ifs with hij
      · exact Real.rpow_pos_of_pos (sub_pos.2 ((div_lt_one (hH j)).2 (hHmono hij))) _
      · exact one_pos
  have hP3_pos : 0 < ∏ i : Fin m, H i ^
      (hExponent k (s0 + ∑ r : Fin m, if r ≤ i then b r else 0) -
       hExponent k (s0 + ∑ r : Fin m, if r < i then b r else 0)) :=
    Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hH i) _
  unfold shoreF
  rw [hP2, hP3, mul_div_mul_right _ _ hP3_pos.ne', mul_div_mul_right _ _ hP2_pos.ne', hP1]

/-- **Invariance of `shoreF` under reversing AND negating a wall `u ↦ u.flip` (`IG.tex` line 2885):**
When `b' i = b (Fin.rev i)` (same signed increments in reverse order!) and `s0 = avoid k + u_0`,
`s0' = avoid k - (u_0 + ∑ b)`, `shoreF` is IDENTICALLY PRESERVED! -/
theorem shoreF_turned_actual_eq (k : ℝ) {m : ℕ} (u0 : ℝ) (b D H : Fin m → ℝ)
    (hH : ∀ i, 0 < H i) :
    let u_end := u0 + ∑ i : Fin m, b i
    let b' : Fin m → ℝ := fun i => b (Fin.rev i)
    let D' : Fin m → ℝ := fun i => D (Fin.rev i)
    let H' : Fin m → ℝ := fun i => (H (Fin.rev i))⁻¹
    shoreF k (avoid k - u_end) b' D' H' = shoreF k (avoid k + u0) b D H := by
  intro u_end b' D' H'
  unfold shoreF
  congr 1
  · congr 1
    · exact Fintype.prod_equiv Fin.revPerm _ _ fun i => by simp [D', b']
    · trans (∏ i : Fin m, ∏ j : Fin m, if j < i then
          (1 - H j / H i) ^ (b j * b i / (2 * k)) else 1)
      · refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
        refine Fintype.prod_equiv Fin.revPerm _ _ fun j => ?_
        have hlt : i < j ↔ Fin.rev j < Fin.rev i := Fin.rev_lt_rev.symm
        by_cases h : i < j
        · simp only [Fin.revPerm_apply, h, hlt.1 h, ↓reduceIte, H', b', inv_div_inv]
          congr 1; ring
        · simp [Fin.revPerm_apply, h, show ¬ Fin.rev j < Fin.rev i from fun hc => h (hlt.2 hc)]
      · rw [Finset.prod_comm]
  · refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    have hsum_le : avoid k - u_end + ∑ r : Fin m, (if r ≤ i then b' r else 0) =
        avoid k - (u0 + ∑ r : Fin m, if r < Fin.rev i then b r else 0) := by
      have h1 : (∑ r : Fin m, if r ≤ i then b' r else 0) =
          ∑ r : Fin m, if Fin.rev i ≤ r then b r else 0 :=
        Fintype.sum_equiv Fin.revPerm _ _ fun r => by
          have : r ≤ i ↔ Fin.rev i ≤ Fin.rev r := Fin.rev_le_rev.symm
          by_cases hr : r ≤ i <;> simp [hr, this, b']
      have h2 : ∑ r : Fin m, b r =
          (∑ r : Fin m, if r < Fin.rev i then b r else 0) +
          (∑ r : Fin m, if Fin.rev i ≤ r then b r else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by
          by_cases h : r < Fin.rev i
          · simp [h, not_le.2 h]
          · simp [h, not_lt.1 h]
      simp only [u_end, h1]; linarith
    have hsum_lt : avoid k - u_end + ∑ r : Fin m, (if r < i then b' r else 0) =
        avoid k - (u0 + ∑ r : Fin m, if r ≤ Fin.rev i then b r else 0) := by
      have h1 : (∑ r : Fin m, if r < i then b' r else 0) =
          ∑ r : Fin m, if Fin.rev i < r then b r else 0 :=
        Fintype.sum_equiv Fin.revPerm _ _ fun r => by
          have : r < i ↔ Fin.rev i < Fin.rev r := Fin.rev_lt_rev.symm
          by_cases hr : r < i <;> simp [hr, this, b']
      have h2 : ∑ r : Fin m, b r =
          (∑ r : Fin m, if r ≤ Fin.rev i then b r else 0) +
          (∑ r : Fin m, if Fin.rev i < r then b r else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by
          by_cases h : r ≤ Fin.rev i
          · simp [h, not_lt.2 h]
          · simp [h, not_le.1 h]
      simp only [u_end, h1]; linarith
    rw [hsum_le, hsum_lt, hExponent_avoid_neg, hExponent_avoid_neg]
    simp only [H', Fin.revPerm_apply, Real.inv_rpow (hH _).le, ← Real.rpow_neg (hH _).le, neg_sub,
      add_assoc]

end Profile

end IGBlueprint.Lib.N7_2Algebra
