import IGBlueprint.Chordal

/-!
# Node 11.4: a word from its cumulative weights, measurably

The weights of the alternative chord are known through the function they add up to on its boundary,
which is measurable in the record.  `stepWord N G` reads the word off `G`: its marks are the places
where `G` changes, found as infima over rationals.  It has the cumulative weights of every word with
at most `N` marks on each side whose cumulative weights are `G`, it is ordered, and it is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint
namespace Lib.N11_4W

/-- The rationals beyond `a` at which `h` differs from `b`. -/
def cand (h : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {x | ∃ q : ℚ, (q : ℝ) = x ∧ 0 ≤ x ∧ a < x ∧ h x ≠ b}

/-- At most `n` changes of `h` beyond `a`, where its value is `b`: the place and the jump. -/
def jumps (h : ℝ → ℝ) : ℕ → ℝ → ℝ → Marks
  | 0, _, _ => []
  | n + 1, a, b =>
    open Classical in
    if (cand h a b).Nonempty then
      (sInf (cand h a b), h (sInf (cand h a b)) - b) ::
        jumps h n (sInf (cand h a b)) (h (sInf (cand h a b)))
    else []

/-- The word whose cumulative weights on the side `s` are `G s`. -/
def stepWord (N : ℕ) (G : Side → ℝ → ℝ) : Word :=
  ⟨(jumps (G .left) N (-1) 0).map (fun m => (-m.1, m.2)), jumps (G .right) N (-1) 0⟩

/-- The sum of the weights of the marks of `l` within `r`. -/
def within (l : Marks) (r : ℝ) : ℝ := (l.map fun m => if |m.1| ≤ r then m.2 else 0).sum

theorem cum_eq_within (w : Word) (s : Side) (r : ℝ) : w.cum s r = within (w.atSide s) r :=
  Fin.sum_univ_fun_getElem (w.atSide s) fun m => if |m.1| ≤ r then m.2 else 0

/-- `h` changes only at the places in `J`. -/
structure Steps (h : ℝ → ℝ) (J : Finset ℝ) : Prop where
  nonneg : ∀ j ∈ J, (0 : ℝ) ≤ j
  flat : ∀ x y, 0 ≤ x → x ≤ y → (∀ j ∈ J, x < j → y < j) → h y = h x
  zero : ∀ y, 0 ≤ y → (∀ j ∈ J, y < j) → h y = 0

/-- The state of the search: at the start, or at a place of `J`. -/
def At (h : ℝ → ℝ) (J : Finset ℝ) (a b : ℝ) : Prop := a = -1 ∧ b = 0 ∨ a ∈ J ∧ b = h a

theorem exists_right {J : Finset ℝ} {r r' : ℝ} (h : r < r') :
    ∃ q : ℚ, r < q ∧ (q : ℝ) < r' ∧ ∀ j ∈ J, r < j → (q : ℝ) < j := by
  classical
  have hne : (insert r' (J.filter (r < ·))).Nonempty := Finset.insert_nonempty _ _
  have hm : r < (insert r' (J.filter (r < ·))).min' hne := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact h
    · exact (Finset.mem_filter.1 hy).2
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hm
  refine ⟨q, h1, h2.trans_le (Finset.min'_le _ _ (Finset.mem_insert_self _ _)), fun j hj hrj => ?_⟩
  exact h2.trans_le (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hj, hrj⟩)))

/-- A value other than `b` at `r` is seen at a rational just beyond `r`. -/
theorem cand_near {h : ℝ → ℝ} {J : Finset ℝ} (H : Steps h J) {a b r r' : ℝ} (hr : 0 ≤ r)
    (ha : a ≤ r) (hne : h r ≠ b) (hr' : r < r') : ∃ x ∈ cand h a b, x < r' := by
  obtain ⟨q, h1, h2, h3⟩ := exists_right (J := J) hr'
  refine ⟨q, ⟨q, rfl, (hr.trans h1.le), ha.trans_lt h1, ?_⟩, h2⟩
  rwa [H.flat r q hr h1.le h3]

theorem first_jump {h : ℝ → ℝ} {J : Finset ℝ} (H : Steps h J) {a b : ℝ} (hab : At h J a b)
    (hne : (cand h a b).Nonempty) :
    sInf (cand h a b) ∈ J ∧ a < sInf (cand h a b) ∧ h (sInf (cand h a b)) ≠ b := by
  classical
  set S := J.filter (fun j => a < j ∧ h j ≠ b) with hS
  have below : ∀ x ∈ cand h a b, ∃ m ∈ S, m ≤ x := by
    rintro x ⟨q, -, hx0, hax, hxb⟩
    set T := J.filter (· ≤ x) with hT
    have hTne : T.Nonempty := by
      by_contra he
      have h0 : h x = 0 := H.zero x hx0 fun j hj => by
        by_contra hjx
        exact he ⟨j, Finset.mem_filter.2 ⟨hj, not_lt.1 hjx⟩⟩
      rcases hab with ⟨-, hb⟩ | ⟨haJ, -⟩
      · exact hxb (h0.trans hb.symm)
      · exact he ⟨a, Finset.mem_filter.2 ⟨haJ, hax.le⟩⟩
    have hmT := Finset.max'_mem T hTne
    set m := T.max' hTne with hm
    obtain ⟨hmJ, hmx⟩ := Finset.mem_filter.1 hmT
    have hxm : h x = h m := H.flat m x (H.nonneg m hmJ) hmx fun j hj hmj => by
      by_contra hjx
      exact (not_le.2 hmj) (Finset.le_max' T j (Finset.mem_filter.2 ⟨hj, not_lt.1 hjx⟩))
    have ham : a < m := by
      rcases hab with ⟨ha, -⟩ | ⟨haJ, hb⟩
      · have := H.nonneg m hmJ
        linarith
      · have h1 : a ≤ m := Finset.le_max' T a (Finset.mem_filter.2 ⟨haJ, hax.le⟩)
        rcases h1.lt_or_eq with h1 | h1
        · exact h1
        · exact absurd (by rw [hxm, ← h1, ← hb]) hxb
    exact ⟨m, Finset.mem_filter.2 ⟨hmJ, ham, hxm ▸ hxb⟩, hmx⟩
  obtain ⟨x, hx⟩ := hne
  have hSne : S.Nonempty := let ⟨m, hm, _⟩ := below x hx; ⟨m, hm⟩
  have hmS := Finset.min'_mem S hSne
  obtain ⟨hmJ, ham, hmb⟩ := Finset.mem_filter.1 hmS
  have hbdd : BddBelow (cand h a b) := ⟨0, fun y ⟨_, _, hy, _⟩ => hy⟩
  have e : sInf (cand h a b) = S.min' hSne := by
    apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun r' hr' => ?_
      obtain ⟨y, hy, hyr⟩ := cand_near H (H.nonneg _ hmJ) ham.le hmb hr'
      exact (csInf_le hbdd hy).trans hyr.le
    · refine le_csInf ⟨x, hx⟩ fun y hy => ?_
      obtain ⟨m, hm, hmy⟩ := below y hy
      exact (Finset.min'_le S m hm).trans hmy
  rw [e]
  exact ⟨hmJ, ham, hmb⟩

theorem eq_before {h : ℝ → ℝ} {J : Finset ℝ} (H : Steps h J) {a b r : ℝ} (hr : 0 ≤ r)
    (ha : a ≤ r) (hc : (cand h a b).Nonempty → r < sInf (cand h a b)) : h r = b := by
  by_contra hne
  have hbdd : BddBelow (cand h a b) := ⟨0, fun y ⟨_, _, hy, _⟩ => hy⟩
  by_cases h0 : (cand h a b).Nonempty
  · obtain ⟨x, hx, hxr⟩ := cand_near H hr ha hne (hc h0)
    exact (not_lt.2 (csInf_le hbdd hx)) hxr
  · obtain ⟨x, hx, -⟩ := cand_near H hr ha hne (lt_add_one r)
    exact h0 ⟨x, hx⟩

theorem within_cons (p w r : ℝ) (l : Marks) :
    within ((p, w) :: l) r = (if |p| ≤ r then w else 0) + within l r := by
  simp [within]

theorem jumps_spec {h : ℝ → ℝ} {J : Finset ℝ} (H : Steps h J) (n : ℕ) :
    ∀ a b, At h J a b → (J.filter (a < ·)).card ≤ n →
      (∀ m ∈ jumps h n a b, a < m.1 ∧ 0 ≤ m.1) ∧
      ((jumps h n a b).map Prod.fst).Pairwise (· < ·) ∧
      ∀ r, 0 ≤ r → a ≤ r → within (jumps h n a b) r = h r - b := by
  induction n with
  | zero =>
    intro a b hab hcard
    refine ⟨by simp [jumps], by simp [jumps], fun r hr har => ?_⟩
    have hc : ¬ (cand h a b).Nonempty := fun h0 => by
      obtain ⟨h1, h2, -⟩ := first_jump H hab h0
      have : (J.filter (a < ·)) = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
      exact Finset.notMem_empty _ (this ▸ Finset.mem_filter.2 ⟨h1, h2⟩)
    rw [eq_before H hr har fun h0 => absurd h0 hc]
    simp [jumps, within]
  | succ n ih =>
    intro a b hab hcard
    by_cases h0 : (cand h a b).Nonempty
    swap
    · have e : jumps h (n + 1) a b = [] := by
        rw [jumps, if_neg h0]
      refine ⟨by simp [e], by simp [e], fun r hr har => ?_⟩
      rw [eq_before H hr har fun h1 => absurd h1 h0, e]
      simp [within]
    obtain ⟨h1, h2, h3⟩ := first_jump H hab h0
    set p := sInf (cand h a b) with hp
    have e : jumps h (n + 1) a b = (p, h p - b) :: jumps h n p (h p) := by
      rw [jumps, if_pos h0]
    have hcard' : (J.filter (p < ·)).card ≤ n := by
      have hlt : (J.filter (p < ·)).card < (J.filter (a < ·)).card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun j hj => ?_, fun he => ?_⟩)
        · rw [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, h2.trans hj.2⟩
        · have : p ∈ J.filter (p < ·) := by
            rw [he, Finset.mem_filter]
            exact ⟨h1, h2⟩
          exact lt_irrefl p (Finset.mem_filter.1 this).2
      omega
    obtain ⟨i1, i2, i3⟩ := ih p (h p) (Or.inr ⟨h1, rfl⟩) hcard'
    have hp0 : 0 ≤ p := H.nonneg p h1
    refine ⟨fun m hm => ?_, ?_, fun r hr har => ?_⟩
    · rw [e, List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨h2, hp0⟩
      · exact ⟨h2.trans (i1 m hm).1, (i1 m hm).2⟩
    · rw [e, List.map_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, i2⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact (i1 m hm).1
    rw [e, within_cons, abs_of_nonneg hp0]
    by_cases hpr : p ≤ r
    · rw [if_pos hpr, i3 r hr hpr]
      ring
    · rw [if_neg hpr, zero_add, eq_before H hr har fun _ => not_le.1 hpr, sub_self]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      have hm1 := i1 m hm
      rw [abs_of_nonneg hm1.2, if_neg]
      exact not_le.2 ((not_le.1 hpr).trans hm1.1)

/-- The cumulative weights of a list of marks are a step function with these places. -/
theorem steps_within {h : ℝ → ℝ} (l : Marks) (hl : ∀ r, 0 ≤ r → h r = within l r) :
    Steps h (l.map fun m => |m.1|).toFinset := by
  have mem : ∀ m ∈ l, |m.1| ∈ (l.map fun m => |m.1|).toFinset := fun m hm =>
    List.mem_toFinset.2 (List.mem_map.2 ⟨m, hm, rfl⟩)
  refine ⟨fun j hj => ?_, fun x y hx hxy hf => ?_, fun y hy hf => ?_⟩
  · obtain ⟨m, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hj)
    exact abs_nonneg _
  · rw [hl y (hx.trans hxy), hl x hx]
    refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
    by_cases h1 : |m.1| ≤ x
    · rw [if_pos h1, if_pos (h1.trans hxy)]
    · rw [if_neg h1, if_neg (not_le.2 (hf _ (mem m hm) (not_le.1 h1)))]
  · rw [hl y hy]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hz
    rw [if_neg (not_le.2 (hf _ (mem m hm)))]

theorem jumps_side (N : ℕ) (G : Side → ℝ → ℝ) (w : Word) (hN : ∀ s, (w.atSide s).length ≤ N)
    (hG : ∀ s r, 0 ≤ r → G s r = w.cum s r) (s : Side) :
    (∀ m ∈ jumps (G s) N (-1) 0, 0 ≤ m.1) ∧
      ((jumps (G s) N (-1) 0).map Prod.fst).Pairwise (· < ·) ∧
      ∀ r, 0 ≤ r → within (jumps (G s) N (-1) 0) r = G s r := by
  have H := steps_within (h := G s) (w.atSide s) fun r hr => by
    rw [hG s r hr, cum_eq_within]
  obtain ⟨h1, h2, h3⟩ := jumps_spec H N (-1) 0 (Or.inl ⟨rfl, rfl⟩)
    ((Finset.card_filter_le _ _).trans ((List.toFinset_card_le _).trans
      (by rw [List.length_map]; exact hN s)))
  refine ⟨fun m hm => (h1 m hm).2, h2, fun r hr => ?_⟩
  rw [h3 r hr (by linarith), sub_zero]

theorem cum_stepWord (N : ℕ) (G : Side → ℝ → ℝ) (w : Word) (hN : ∀ s, (w.atSide s).length ≤ N)
    (hG : ∀ s r, 0 ≤ r → G s r = w.cum s r) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    (stepWord N G).cum s r = w.cum s r := by
  have h := (jumps_side N G w hN hG s).2.2 r hr
  rw [← hG s r hr, ← h, cum_eq_within]
  cases s
  · show within ((jumps (G .left) N (-1) 0).map fun m => (-m.1, m.2)) r = _
    simp only [within, List.map_map, Function.comp_def, abs_neg]
  · rfl

theorem length_jumps (h : ℝ → ℝ) (n : ℕ) : ∀ a b, (jumps h n a b).length ≤ n := by
  induction n with
  | zero => simp [jumps]
  | succ n ih =>
    intro a b
    rw [jumps]
    split_ifs
    · exact Nat.succ_le_succ (ih _ _)
    · exact Nat.zero_le _

theorem length_stepWord (N : ℕ) (G : Side → ℝ → ℝ) (s : Side) :
    ((stepWord N G).atSide s).length ≤ N := by
  cases s
  · show ((jumps (G .left) N (-1) 0).map fun m => (-m.1, m.2)).length ≤ N
    rw [List.length_map]
    exact length_jumps _ _ _ _
  · exact length_jumps _ _ _ _

/-! ## Values from the right -/

/-- A dyadic point just above `r`. -/
def above (r : ℝ) (n : ℕ) : ℝ := ((⌊r * 2 ^ n⌋ : ℝ) + 2) / 2 ^ n

/-- `g` read from the right.  Finitely many wrong values of `g` are not seen. -/
def fromRight (g : ℝ → ℝ) (r : ℝ) : ℝ := liminf (fun n => g (above r n)) atTop

theorem lt_above (r : ℝ) (n : ℕ) : r < above r n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [above, lt_div_iff₀ h2]
  have := Int.lt_floor_add_one (r * 2 ^ n)
  linarith

theorem above_le (r : ℝ) (n : ℕ) : above r n ≤ r + 2 * (1 / 2) ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : r + 2 * (1 / 2) ^ n = (r * 2 ^ n + 2) / 2 ^ n := by
    rw [div_pow, one_pow]
    field_simp
  rw [above, e]
  exact div_le_div_of_nonneg_right (by linarith [Int.floor_le (r * 2 ^ n)]) h2.le

theorem fromRight_eq {g : ℝ → ℝ} (w : Word) (s : Side) (F : Finset ℝ)
    (h : ∀ r, 0 ≤ r → r ∉ F → g r = w.cum s r) {r : ℝ} (hr : 0 ≤ r) : fromRight g r = w.cum s r := by
  classical
  have H := steps_within (h := fun x => w.cum s x) (w.atSide s) fun x _ => cum_eq_within w s x
  set J := ((w.atSide s).map fun m => |m.1|).toFinset with hJ
  obtain ⟨q, hq, -, hfree⟩ := exists_right (J := J ∪ F) (lt_add_one r)
  have ht : Tendsto (fun n : ℕ => r + 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 r) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 2).const_add r
  have he : ∀ᶠ n in atTop, g (above r n) = w.cum s r := by
    filter_upwards [ht.eventually_lt_const hq] with n hn
    have h1 : above r n < q := (above_le r n).trans_lt hn
    have h2 : above r n ∉ F := fun hF =>
      (lt_irrefl _ ((hfree _ (Finset.mem_union_right _ hF) (lt_above r n)).trans h1)).elim
    rw [h _ (hr.trans (lt_above r n).le) h2]
    exact H.flat r _ hr (lt_above r n).le fun j hj hrj =>
      h1.trans (hfree j (Finset.mem_union_left _ hj) hrj)
  rw [fromRight, liminf_congr he, liminf_const]

/-! ## Measurability -/

variable {α : Type} [MeasurableSpace α]

theorem measurable_some' {β : Type} [MeasurableSpace β] :
    Measurable (some : β → Option β) := by
  refine measurable_generateFrom fun B hB => ?_
  rcases hB with rfl | ⟨A, hA, rfl⟩
  · have e : (some : β → Option β) ⁻¹' {none} = ∅ := by
      ext x
      simp
    rw [e]
    exact MeasurableSet.empty
  · rwa [preimage_image_eq _ (Option.some_injective _)]

theorem measurable_jumps_get (g : α → ℝ → ℝ) (hg : Measurable fun x : α × ℝ => g x.1 x.2) (n : ℕ) :
    ∀ (i : ℕ) (a b : α → ℝ), Measurable a → Measurable b →
      Measurable fun z => (jumps (g z) n (a z) (b z))[i]? := by
  induction n with
  | zero =>
    intro i a b _ _
    simp only [jumps, List.getElem?_nil]
    exact measurable_const
  | succ n ih =>
    intro i a b ha hb
    classical
    have hq : ∀ q : ℚ, MeasurableSet {z | 0 ≤ (q : ℝ) ∧ a z < q ∧ g z q ≠ b z} := by
      intro q
      have h1 : Measurable fun z => g z q := hg.comp (measurable_id.prodMk measurable_const)
      exact (MeasurableSet.const _).inter ((measurableSet_lt ha measurable_const).inter
        (measurableSet_eq_fun h1 hb).compl)
    have hne : MeasurableSet {z | (cand (g z) (a z) (b z)).Nonempty} := by
      have e : {z | (cand (g z) (a z) (b z)).Nonempty} =
          ⋃ q : ℚ, {z | 0 ≤ (q : ℝ) ∧ a z < q ∧ g z q ≠ b z} := by
        ext z
        simp only [mem_ofPred_eq, mem_iUnion]
        constructor
        · rintro ⟨x, q, rfl, hx⟩
          exact ⟨q, hx⟩
        · rintro ⟨q, hq⟩
          exact ⟨q, q, rfl, hq⟩
      rw [e]
      exact MeasurableSet.iUnion hq
    have hbdd : ∀ z, BddBelow (cand (g z) (a z) (b z)) := fun z => ⟨0, fun y ⟨_, _, hy, _⟩ => hy⟩
    have hp : Measurable fun z => sInf (cand (g z) (a z) (b z)) := by
      refine measurable_of_Iio fun c => ?_
      have e : (fun z => sInf (cand (g z) (a z) (b z))) ⁻¹' Iio c =
          (⋃ q : ℚ, {z | (q : ℝ) < c ∧ (0 ≤ (q : ℝ) ∧ a z < q ∧ g z q ≠ b z)}) ∪
            ({z | (cand (g z) (a z) (b z)).Nonempty}ᶜ ∩ {_z : α | 0 < c}) := by
        ext z
        simp only [mem_preimage, mem_Iio, mem_union, mem_iUnion, mem_ofPred_eq, mem_inter_iff,
          mem_compl_iff]
        by_cases h0 : (cand (g z) (a z) (b z)).Nonempty
        · rw [csInf_lt_iff (hbdd z) h0]
          constructor
          · rintro ⟨x, ⟨q, rfl, hx⟩, hxc⟩
            exact Or.inl ⟨q, hxc, hx⟩
          · rintro (⟨q, hqc, hq⟩ | ⟨h, -⟩)
            · exact ⟨q, ⟨q, rfl, hq⟩, hqc⟩
            · exact absurd h0 h
        · rw [not_nonempty_iff_eq_empty.1 h0, Real.sInf_empty]
          constructor
          · exact fun h => Or.inr ⟨not_nonempty_empty, h⟩
          · rintro (⟨q, -, hq⟩ | ⟨-, h⟩)
            · exact absurd ⟨(q : ℝ), q, rfl, hq⟩ h0
            · exact h
      rw [e]
      exact (MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (hq q)).union
        (hne.compl.inter (MeasurableSet.const _))
    have hv : Measurable fun z => g z (sInf (cand (g z) (a z) (b z))) :=
      hg.comp (measurable_id.prodMk hp)
    cases i with
    | zero =>
      have e : (fun z => (jumps (g z) (n + 1) (a z) (b z))[0]?) = fun z =>
          if (cand (g z) (a z) (b z)).Nonempty then
            some (sInf (cand (g z) (a z) (b z)), g z (sInf (cand (g z) (a z) (b z))) - b z)
          else none := by
        funext z
        rw [jumps]
        split_ifs <;> simp
      rw [e]
      exact Measurable.ite hne (measurable_some'.comp (hp.prodMk (hv.sub hb))) measurable_const
    | succ i =>
      have e : (fun z => (jumps (g z) (n + 1) (a z) (b z))[i + 1]?) = fun z =>
          if (cand (g z) (a z) (b z)).Nonempty then
            (jumps (g z) n (sInf (cand (g z) (a z) (b z)))
              (g z (sInf (cand (g z) (a z) (b z)))))[i]?
          else none := by
        funext z
        rw [jumps]
        split_ifs <;> simp
      rw [e]
      exact Measurable.ite hne (ih i _ _ hp hv) measurable_const

theorem measurable_stepWord (N : ℕ) (G : α → Side → ℝ → ℝ)
    (hG : ∀ s, Measurable fun x : α × ℝ => G x.1 s x.2) :
    Measurable fun z => stepWord N (G z) := by
  have h : ∀ s, Measurable fun z => jumps (G z s) N (-1) 0 := fun s =>
    measurable_comap_iff.2 (measurable_pi_iff.2 fun i =>
      measurable_jumps_get (fun z => G z s) (hG s) N i _ _ measurable_const measurable_const)
  have hl : Measurable fun z => (jumps (G z .left) N (-1) 0).map fun m => (-m.1, m.2) := by
    refine measurable_comap_iff.2 (measurable_pi_iff.2 fun i => ?_)
    have hm : Measurable (Option.map fun m : ℝ × ℝ => (-m.1, m.2)) := by
      refine measurable_generateFrom fun B hB => ?_
      rcases hB with rfl | ⟨A, hA, rfl⟩
      · have e1 : Option.map (fun m : ℝ × ℝ => (-m.1, m.2)) ⁻¹' {none} = {none} := by
          ext x
          cases x <;> simp
        rw [e1]
        exact MeasurableSpace.measurableSet_generateFrom (mem_insert _ _)
      · have e1 : Option.map (fun m : ℝ × ℝ => (-m.1, m.2)) ⁻¹' (some '' A) =
            some '' ((fun m : ℝ × ℝ => (-m.1, m.2)) ⁻¹' A) := by
          ext x
          cases x <;> simp
        rw [e1]
        exact MeasurableSpace.measurableSet_generateFrom (mem_insert_of_mem _
          ⟨_, (measurable_fst.neg.prodMk measurable_snd) hA, rfl⟩)
    simp only [Function.comp_def, List.getElem?_map]
    exact hm.comp (measurable_jumps_get (fun z => G z .left) (hG .left) N i _ _
      measurable_const measurable_const)
  exact measurable_comap_iff.2 (hl.prodMk (h .right))

theorem measurable_fromRight (g : α → ℝ → ℝ) (hg : Measurable fun x : α × ℝ => g x.1 x.2) :
    Measurable fun x : α × ℝ => fromRight (g x.1) x.2 := by
  refine Measurable.liminf fun n => ?_
  have h : Measurable fun x : α × ℝ => above x.2 n :=
    ((measurable_of_countable (fun k : ℤ => (k : ℝ))).comp
      (measurable_snd.mul_const _).floor |>.add_const 2).div_const _
  exact hg.comp (measurable_fst.prodMk h)

end Lib.N11_4W
end IGBlueprint
