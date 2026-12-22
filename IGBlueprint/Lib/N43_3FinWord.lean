import IGBlueprint.Lib.N43_3FinDefs
import IGBlueprint.Lib.N7_1Check
import IGBlueprint.Lib.N7_3FinNext
import IGBlueprint.Lib.N7_3FinConn
import IGBlueprint.Lib.N8_4FinMir
import IGBlueprint.Lib.N41_1FinDefs

/-!
# Node 43.3: the complementary and the mirrored word

Cumulatives, heights and breaks of `w.complement K` and of `w.swap`; the constants of the exchange of ends. `compl_twoEnded` is
the first clause of 43.3.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Fin (heights_cum signs)

variable {K : ℝ} {w : Word} {s : Side} {x : ℝ}

/-! ### The complementary word -/

theorem sum_tail' (l : Marks) (F : ℝ × ℝ → ℝ) :
    (((l.filter fun m => m.1 ≠ 0).reverse.map fun m => (-(m.1)⁻¹, m.2)).map F).sum =
      (l.map fun m => if m.1 ≠ 0 then F (-(m.1)⁻¹, m.2) else 0).sum := by
  rw [List.map_map, List.map_reverse, List.sum_reverse]
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.1 = 0
    · simp only [ne_eq, List.filter_cons, h, not_true_eq_false, decide_false, List.map_cons, List.sum_cons,
        if_false, zero_add, Bool.false_eq_true]
      simpa using ih
    · simp only [ne_eq, List.filter_cons, h, not_false_eq_true, decide_true, List.map_cons, List.sum_cons,
        if_true, Function.comp_apply]
      rw [add_right_inj]
      simpa using ih

theorem sum_compl (K : ℝ) (w : Word) (t : Side) {r : ℝ} (hr : 0 ≤ r) :
    ((w.complementSide K t).map fun p => if |p.1| ≤ r then p.2 else 0).sum =
      crit K - ((w.atSide t).map fun m => if m.1 = 0 ∨ r < |m.1|⁻¹ then m.2 else 0).sum := by
  unfold Word.complementSide
  rw [List.map_cons, List.sum_cons, sum_tail', abs_zero, if_pos hr,
    show w.total t = ((w.atSide t).map Prod.snd).sum from N7_1H.total_eq w t]
  have h : ((w.atSide t).map Prod.snd).sum =
      ((w.atSide t).map fun m => if m.1 = 0 ∨ r < |m.1|⁻¹ then m.2 else 0).sum +
      ((w.atSide t).map fun m => if m.1 ≠ 0 then (if |(-(m.1)⁻¹, m.2).1| ≤ r then (-(m.1)⁻¹, m.2).2 else 0) else 0).sum := by
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
    by_cases h0 : m.1 = 0
    · simp [h0]
    · have ha : |(-(m.1)⁻¹)| = |m.1|⁻¹ := by rw [abs_neg, abs_inv]
      simp only [ne_eq, h0, not_false_eq_true, if_true, ha, false_or]
      by_cases h : |m.1|⁻¹ ≤ r
      · rw [if_pos h, if_neg (not_lt.2 h), zero_add]
      · rw [if_neg h, if_pos (lt_of_not_ge h), add_zero]
  rw [h]
  ring

theorem atSide_compl (K : ℝ) (w : Word) (t : Side) : (w.complement K).atSide t.opp = w.complementSide K t := by
  cases t <;> rfl

theorem cum_compl (K : ℝ) (w : Word) (t : Side) {r : ℝ} (hr : 0 ≤ r) :
    ∃ s, 0 ≤ s ∧ (w.complement K).cum t.opp r = crit K - w.cum t s := by
  obtain ⟨s, hs0, hs⟩ := N7_1K.exists_cut (w.atSide t) hr
  refine ⟨s, hs0, ?_⟩
  rw [N6_3.cum_eq', N6_3.cum_eq', atSide_compl, sum_compl K w t hr]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun m hm => ?_)
  by_cases h : |m.1| ≤ s
  · rw [if_pos h, if_pos ((hs m hm).1 h)]
  · rw [if_neg h, if_neg (fun h' => h ((hs m hm).2 h'))]

theorem mem_breaks_of {t : Side} {m : ℝ × ℝ} (hm : m ∈ w.atSide t) : m.1 ∈ w.breaks := by
  unfold Word.breaks
  refine Finset.mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨m, ?_, rfl⟩))
  cases t
  · exact List.mem_append.2 (.inl hm)
  · exact List.mem_append.2 (.inr hm)

theorem zero_mem_breaks (w : Word) : (0 : ℝ) ∈ w.breaks := Finset.mem_insert_self _ _

/-- The cumulative of the complementary word at the exchanged point. -/
theorem cum_compl_at (hw : w.ordered) (hx : x ∈ s.ray) (hb : x ∉ w.breaks) :
    (w.complement K).cum s.opp |-x⁻¹| = crit K - w.cum s |x| := by
  have hx0 : x ≠ 0 := fun h => hb (h ▸ zero_mem_breaks w)
  rw [N6_3.cum_eq', N6_3.cum_eq', atSide_compl, sum_compl K w s (abs_nonneg _)]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun m hm => if_congr ?_ rfl rfl)
  have h1 : m.1 ≠ x := fun h => hb (h ▸ mem_breaks_of hm)
  have h2 : |m.1| ≠ |x| := by
    intro h
    have h3 := signs hw s m hm
    have h4 : 0 < s.sign * x := hx
    rcases abs_eq_abs.1 h with h | h
    · exact h1 h
    · rw [h] at h3; linarith
  rw [abs_neg, abs_inv]
  by_cases h0 : m.1 = 0
  · simp [h0]
  · simp only [h0, false_or]
    rw [inv_lt_inv₀ (abs_pos.2 hx0) (abs_pos.2 h0)]
    exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h h2⟩

theorem fst_complementSide (K : ℝ) (w : Word) (t : Side) :
    (w.complementSide K t).map Prod.fst = (w.checkSide t).map Prod.fst := by
  unfold Word.complementSide Word.checkSide
  simp only [List.map_cons, List.map_map]
  rfl

theorem ordered_fst {v v' : Word} (h : ∀ t, (v.atSide t).map Prod.fst = (v'.atSide t).map Prod.fst) (hv : v.ordered) :
    v'.ordered := by
  rw [N7_1K.ordered_iff] at hv ⊢
  have key : ∀ {l l' : Marks} (R : ℝ → ℝ → Prop) (p : ℝ → Prop), l.map Prod.fst = l'.map Prod.fst →
      (l.Pairwise (fun a b => R a.1 b.1) ∧ ∀ m ∈ l, p m.1) → (l'.Pairwise (fun a b => R a.1 b.1) ∧ ∀ m ∈ l', p m.1) := by
    intro l l' R p e hl
    have h1 : (l.map Prod.fst).Pairwise R ∧ ∀ y ∈ l.map Prod.fst, p y :=
      ⟨List.pairwise_map.2 hl.1, fun y hy => by obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hy; exact hl.2 m hm⟩
    rw [e] at h1
    exact ⟨List.pairwise_map.1 h1.1, fun m hm => h1.2 _ (List.mem_map.2 ⟨m, hm, rfl⟩)⟩
  exact ⟨key (fun a b => b ≤ a) (· ≤ 0) (h .left) hv.1, key (fun a b => a ≤ b) (0 ≤ ·) (h .right) hv.2⟩

theorem ordered_compl (hw : w.ordered) : (w.complement K).ordered :=
  ordered_fst (v := w.check) (fun t => by
    cases t
    · exact (fst_complementSide K w .right).symm
    · exact (fst_complementSide K w .left).symm) (N7_1K.ordered_check hw)

/-- **The first clause of 43.3.** -/
theorem compl_twoEnded (hw : w.twoEnded K) : (w.complement K).twoEnded K := by
  have h : ∀ t r, 0 ≤ r → ∃ s, 0 ≤ s ∧ (w.complement K).cum t r = crit K - w.cum t.opp s := by
    intro t r hr
    obtain ⟨s, h0, h1⟩ := cum_compl K w t.opp hr
    have e : t.opp.opp = t := by cases t <;> rfl
    rw [e] at h1
    exact ⟨s, h0, h1⟩
  have e : avoid K = crit K + 2 := by unfold avoid crit; ring
  refine ⟨⟨ordered_compl hw.1.1, fun t r hr => ?_⟩, fun t r hr => ?_⟩
  · obtain ⟨s, h0, h1⟩ := h t r hr
    have := hw.2 t.opp s h0
    rw [h1]; linarith
  · obtain ⟨s, h0, h1⟩ := h t r hr
    have := hw.1.2 t.opp s h0
    rw [h1]; linarith

/-- The breaks of the complementary word. -/
theorem breaks_compl (K : ℝ) (w : Word) (hx : x ≠ 0) : -x⁻¹ ∈ (w.complement K).breaks ↔ x ∈ w.breaks := by
  have hne : -x⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx)
  have h1 : ∀ v : Word, ∀ y : ℝ, y ≠ 0 → (y ∈ v.breaks ↔ ∃ t, ∃ m ∈ v.atSide t, m.1 = y) := by
    intro v y hy
    unfold Word.breaks
    rw [Finset.mem_insert, List.mem_toFinset, List.mem_map]
    constructor
    · rintro (h | ⟨m, hm, h⟩)
      · exact absurd h hy
      · rcases List.mem_append.1 hm with h' | h'
        · exact ⟨.left, m, h', h⟩
        · exact ⟨.right, m, h', h⟩
    · rintro ⟨t, m, hm, h⟩
      refine Or.inr ⟨m, ?_, h⟩
      cases t
      · exact List.mem_append.2 (.inl hm)
      · exact List.mem_append.2 (.inr hm)
  rw [h1 _ _ hne, h1 _ _ hx]
  have h2 : ∀ t, (∃ m ∈ w.complementSide K t, m.1 = -x⁻¹) ↔ ∃ m ∈ w.atSide t, m.1 = x := by
    intro t
    unfold Word.complementSide
    constructor
    · rintro ⟨m, hm, h⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact absurd h.symm hne
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
        rw [List.mem_reverse, List.mem_filter] at ha
        exact ⟨a, ha.1, inv_injective (neg_injective h)⟩
    · rintro ⟨m, hm, rfl⟩
      refine ⟨(-(m.1)⁻¹, m.2), List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, ?_, rfl⟩), rfl⟩
      rw [List.mem_reverse, List.mem_filter]
      exact ⟨hm, by simpa using hx⟩
  constructor
  · rintro ⟨t, h⟩
    refine ⟨t.opp, (h2 t.opp).1 ?_⟩
    rw [← atSide_compl]
    have e : t.opp.opp = t := by cases t <;> rfl
    rwa [e]
  · rintro ⟨t, h⟩
    refine ⟨t.opp, ?_⟩
    rw [atSide_compl]
    exact (h2 t).2 h

/-! ### Constants -/

theorem K_pos (hK : 8 ≤ K) : 0 < K := by linarith

theorem dual_flowing (hK : 8 ≤ K) : flowing (dual K) ∧ dual K ≤ 2 := by
  have h0 := K_pos hK
  have h1 : dual K ≤ 2 := by unfold dual; rw [div_le_iff₀ h0]; linarith
  exact ⟨⟨by unfold dual; positivity, by linarith⟩, h1⟩

theorem lam_K (hK : 0 < K) : lam K = dual K / 4 * lam (dual K) := by
  rw [N41_1Fin.lam_dual hK]
  show π / √K = _
  unfold dual
  have h : √K ≠ 0 := (Real.sqrt_pos.2 hK).ne'
  field_simp
  rw [Real.sq_sqrt hK.le]; ring

theorem period_dual (k : ℝ) (hk : 0 < k) : period k = (4 - k) * lam k := by
  unfold period
  show 2 * π * (2 / √k - √k / 2) = (4 - k) * (π / √k)
  have h : √k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  field_simp
  rw [Real.sq_sqrt hk.le]; ring

/-- `P/2 = (d+2) λ'`. -/
theorem half_period (hK : 0 < K) : period (dual K) / 2 = (crit K + 2) * lam K := by
  have hk : 0 < dual K := by unfold dual; positivity
  rw [period_dual _ hk, lam_K hK]
  unfold crit dual
  field_simp
  ring

/-! ### Heights -/

theorem steps_valid (K : ℝ) (w : Word) : (w.unsigned K).valid := by
  intro y hy
  have h := N7_3Fin.breaks_valid w K y hy
  filter_upwards [h] with z hz
  exact congrArg Neg.neg hz

theorem value_unsigned (hw : w.ordered) (hx : x ∈ s.ray) (hb : x ∉ w.breaks) :
    (w.unsigned K).value x = -(s.sign * lam K * (1 + w.cum s |x|)) := by
  have h : |x| = s.sign * x := by
    have h0 : 0 < s.sign * x := hx
    cases s
    · simp only [Side.sign, neg_mul, one_mul] at h0 ⊢; exact abs_of_neg (by linarith)
    · simp only [Side.sign, one_mul] at h0 ⊢; exact abs_of_pos h0
  show -(w.heights K x) = _
  rw [h, heights_cum hw s hx fun m hm h => hb (h ▸ mem_breaks_of hm)]

theorem side_of (h : x ≠ 0) : ∃ s : Side, x ∈ s.ray := by
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨.left, by show 0 < (-1 : ℝ) * x; linarith⟩
  · exact ⟨.right, by show 0 < (1 : ℝ) * x; linarith⟩

theorem opp_ray (h : x ∈ s.ray) : -x ∈ s.opp.ray := by
  have h0 : 0 < s.sign * x := h
  show 0 < s.opp.sign * -x
  cases s <;> simp only [Side.sign, Side.opp] at h0 ⊢ <;> linarith

theorem inv_ray (h : x ∈ s.ray) : -x⁻¹ ∈ s.opp.ray := by
  have h0 : 0 < s.sign * x := h
  have h1 : x⁻¹ ∈ s.ray := by
    show 0 < s.sign * x⁻¹
    cases s
    · simp only [Side.sign, neg_mul, one_mul, Left.neg_pos_iff] at h0 ⊢; exact inv_lt_zero.2 h0
    · simp only [Side.sign, one_mul] at h0 ⊢; exact inv_pos.2 h0
  exact opp_ray h1

theorem breaks_swap (w : Word) (x : ℝ) : -x ∈ w.swap.breaks ↔ x ∈ w.breaks := by
  refine ⟨fun h => ?_, N8_4Fin.mem_breaks_swap⟩
  have h1 := N8_4Fin.mem_breaks_swap h
  have e : w.swap.swap = w := by
    unfold Word.swap
    simp [List.map_map, Function.comp_def]
  rwa [e, neg_neg] at h1

theorem cum_swap (w : Word) (s : Side) (r : ℝ) : w.swap.cum s r = w.cum s.opp r := by
  rw [N6_3.cum_eq', N6_3.cum_eq']
  have e : w.swap.atSide s = (w.atSide s.opp).map fun p => (-p.1, p.2) := by cases s <;> rfl
  rw [e, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
  simp only [Function.comp_apply, abs_neg]

theorem swap_twoEnded (hw : w.twoEnded K) : w.swap.twoEnded K :=
  ⟨⟨N15_3.ordered_swap hw.1.1, fun s r hr => by rw [cum_swap]; exact hw.1.2 _ r hr⟩,
    fun s r hr => by rw [cum_swap]; exact hw.2 _ r hr⟩

theorem value_swap (hw : w.ordered) (hb : x ∉ w.breaks) :
    (w.swap.unsigned K).value (-x) = -(w.unsigned K).value x := by
  obtain ⟨s, hs⟩ := side_of (x := x) fun h => hb (h ▸ zero_mem_breaks w)
  rw [value_unsigned hw hs hb, value_unsigned (N15_3.ordered_swap hw) (opp_ray hs) (fun h => hb ((breaks_swap w x).1 h)),
    cum_swap, abs_neg]
  have e : s.opp.opp = s := by cases s <;> rfl
  have e' : s.opp.sign = -s.sign := by cases s <;> simp [Side.sign, Side.opp]
  rw [e, e']; ring

theorem value_compl (hK : 0 < K) (hw : w.ordered) (hb : x ∉ w.breaks) :
    ((w.complement K).unsigned K).value (-x⁻¹) =
      (w.unsigned K).value x + (if x < 0 then -1 else 1) * (period (dual K) / 2) := by
  have h0 : x ≠ 0 := fun h => hb (h ▸ zero_mem_breaks w)
  obtain ⟨s, hs⟩ := side_of h0
  rw [value_unsigned hw hs hb, value_unsigned (ordered_compl hw) (inv_ray hs) (fun h => hb ((breaks_compl K w h0).1 h)),
    cum_compl_at hw hs hb, half_period hK]
  have hs' : 0 < s.sign * x := hs
  cases s
  · simp only [Side.sign, neg_mul, one_mul, Left.neg_pos_iff, Side.opp] at hs' ⊢
    rw [if_pos hs']; ring
  · simp only [Side.sign, one_mul, Side.opp] at hs' ⊢
    rw [if_neg (not_lt.2 hs'.le)]; ring

end IGBlueprint.Lib.N43_3Fin
