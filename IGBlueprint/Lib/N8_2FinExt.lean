import IGBlueprint.Lib.N8_4FinRem
import IGBlueprint.Lib.N8_2FinCong

/-!
# Node 8.2: words with one more remote mark

`ext w Y c`: the word `w` with one more left mark `Y` of weight `c`, beyond the others. `ext_root`: seen
from a new root nearer than `Y` it is, up to `Rel`, the word of the new root with the mark moved.
`ext_pushed`: after an active piece it is the pushed word with the pushed mark.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N8_2Fin

open IGBlueprint
open IGBlueprint.Lib.N8_1Fin
open IGBlueprint.Lib.N7_3Fin (heights_cum not_spot spots lam_pos sign_ne cum_right_cont breaks_valid
  pushed loc)
open IGBlueprint.Lib.N5_2Fin (limL limR limL_eq limR_eq eventually_limL eventually_limR)
open IGBlueprint.Lib.N8_4Fin (off_finite mem_sit_root heights_root sit_root_sub ss cum_total)

variable {k : ℝ} {w w' : Word} {Y c : ℝ}

/-- One more left mark. -/
def ext (w : Word) (Y c : ℝ) : Word := ⟨w.left ++ [(Y, c)], w.right⟩

theorem ext_left (w : Word) (Y c : ℝ) : (ext w Y c).atSide .left = w.atSide .left ++ [(Y, c)] := rfl

theorem ext_right (w : Word) (Y c : ℝ) : (ext w Y c).atSide .right = w.atSide .right := rfl

theorem ext_cum (w : Word) (Y c : ℝ) (r : ℝ) :
    (ext w Y c).cum .left r = w.cum .left r + (if |Y| ≤ r then c else 0) ∧
      (ext w Y c).cum .right r = w.cum .right r := by
  refine ⟨?_, ?_⟩
  · rw [N14_1.cum_list', N14_1.cum_list', ext_left, List.map_append, List.sum_append]
    simp
  · rw [N14_1.cum_list', N14_1.cum_list', ext_right]

theorem ext_total (w : Word) (Y c : ℝ) : (ext w Y c).total .left = w.total .left + c := by
  rw [N8_3Fin.total_eq_sum, N8_3Fin.total_eq_sum, ext_left]
  simp

theorem ext_sites (w : Word) (Y c x : ℝ) : x ∈ (ext w Y c).sites .left ↔ x ∈ w.sites .left ∨ x = Y := by
  unfold Word.sites
  simp only [mem_ofPred_eq, ext_left, List.mem_append, List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨b, h | h⟩
    · exact .inl ⟨b, h⟩
    · exact .inr h.1
  · rintro (⟨b, h⟩ | rfl)
    · exact ⟨b, .inl h⟩
    · exact ⟨c, .inr ⟨rfl, rfl⟩⟩

theorem ext_ordered (hw : w.ordered) (hY : Y ≤ 0) (h : ∀ m ∈ w.left, Y ≤ m.1) : (ext w Y c).ordered := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := (N7_1K.ordered_iff w).1 hw
  refine (N7_1K.ordered_iff _).2 ⟨⟨List.pairwise_append.2 ⟨h1, List.pairwise_singleton _ _,
    fun a ha b hb => ?_⟩, fun m hm => ?_⟩, h3⟩
  · rw [List.mem_singleton.1 hb]
    exact h a ha
  · rcases List.mem_append.1 hm with hm | hm
    · exact h2 m hm
    · rw [List.mem_singleton.1 hm]
      exact hY

theorem ext_pushed (w : Word) (Y c : ℝ) (W : ℝ → ℝ) (t : ℝ) :
    pushed (ext w Y c) W t = ext (pushed w W t) (loc .left W t Y) c := by
  unfold pushed ext
  simp only [List.map_append, List.map_cons, List.map_nil]
  rfl

/-- The heights of the word with one more mark. -/
theorem ext_heights (hw : w.ordered) (ho : (ext w Y c).ordered) (hY : Y < 0) : ∃ S : Set ℝ, S.Finite ∧
    ∀ z ∉ S, (ext w Y c).heights k z = w.heights k z - (if z < Y then lam k * c else 0) := by
  refine ⟨insert Y (insert 0 ((spots w .left ∪ spots w .right) ∪ (spots (ext w Y c) .left ∪
    spots (ext w Y c) .right) : Finset ℝ)), ((Finset.finite_toSet _).insert _).insert _, fun z hz => ?_⟩
  simp only [mem_insert_iff, Finset.mem_coe, Finset.mem_union, not_or] at hz
  obtain ⟨hzY, h0, ⟨h1, h2⟩, h3, h4⟩ := hz
  rcases lt_or_gt_of_ne h0 with h | h
  · have h5 : 0 < Side.left.sign * z := by simp only [Side.sign]; linarith
    rw [heights_cum hw .left h5 (not_spot h1), heights_cum ho .left h5 (not_spot h3), (ext_cum w Y c _).1]
    simp only [Side.sign, neg_mul, one_mul]
    rw [abs_of_neg hY]
    by_cases hz : z < Y
    · rw [ite_eq_left hz, ite_eq_left (by linarith)]
      ring
    · have : Y < z := lt_of_le_of_ne (not_lt.1 hz) (Ne.symm hzY)
      rw [ite_eq_right hz, ite_eq_right (by linarith)]
      ring
  · have h5 : 0 < Side.right.sign * z := by simp only [Side.sign]; linarith
    rw [heights_cum hw .right h5 (not_spot h2), heights_cum ho .right h5 (not_spot h4), (ext_cum w Y c _).2,
      ite_eq_right (by linarith), sub_zero]

/-- The cumulatives are read off the heights. -/
theorem cum_hgts (hk : 0 < k) (hw : w.ordered) (hw' : w'.ordered)
    (h : ∃ S : Set ℝ, S.Finite ∧ ∀ z ∉ S, w.heights k z = w'.heights k z) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    w.cum s r = w'.cum s r := by
  obtain ⟨S, hS, h⟩ := h
  have hf : ∀ {T : Set ℝ}, T.Finite → ∀ᶠ z in 𝓝[>] r, s.sign * z ∉ T := fun {T} hT => by
    have h5 : ((fun r : ℝ => s.sign * r) ⁻¹' T).Finite :=
      hT.preimage fun a _ b _ e => mul_left_cancel₀ (sign_ne s) e
    filter_upwards [(off_finite h5 r).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h6 h7
      using h6 (ne_of_gt h7)
  obtain ⟨z, h1, h2, h3, h4, h5, h6⟩ := ((cum_right_cont hw s r).and ((cum_right_cont hw' s r).and
    ((hf hS).and ((hf (Finset.finite_toSet (spots w s))).and ((hf (Finset.finite_toSet (spots w' s))).and
      self_mem_nhdsWithin))))).exists
  have h7 : 0 < s.sign * (s.sign * z) := by rw [ss]; exact hr.trans_lt h6
  have h8 := h _ h3
  rw [heights_cum hw s h7 (not_spot h4), heights_cum hw' s h7 (not_spot h5), ss, h1, h2] at h8
  linarith [mul_left_cancel₀ (mul_ne_zero (sign_ne s) (lam_pos hk).ne') h8]

/-- One-sided limits of a step function changed by a step. -/
theorem lim_step (hw : w.ordered) (ho : (ext w Y c).ordered) (hY : Y < 0) (z : ℝ) :
    limL ((ext w Y c).heights k) z = limL (w.heights k) z - (if z ≤ Y then lam k * c else 0) ∧
      limR ((ext w Y c).heights k) z = limR (w.heights k) z - (if z < Y then lam k * c else 0) := by
  obtain ⟨S, hS, h⟩ := ext_heights (k := k) (c := c) hw ho hY
  have a1 : ∀ᶠ q in 𝓝[<] z, q < z := self_mem_nhdsWithin
  have a2 : ∀ᶠ q in 𝓝[>] z, z < q := self_mem_nhdsWithin
  have a3 : ∀ᶠ q in 𝓝[<] z, (q < Y ↔ z ≤ Y) := by
    by_cases hz : z ≤ Y
    · exact a1.mono fun q hq => iff_of_true (lt_of_lt_of_le hq hz) hz
    · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds (not_le.1 hz))] with q hq
        using iff_of_false (not_lt.2 (le_of_lt hq)) hz
  have a4 : ∀ᶠ q in 𝓝[>] z, (q < Y ↔ z < Y) := by
    by_cases hz : z < Y
    · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hz)] with q hq using iff_of_true hq hz
    · exact a2.mono fun q hq => iff_of_false (not_lt.2 ((not_lt.1 hz).trans (le_of_lt hq))) hz
  constructor
  · obtain ⟨q, h1, h2, h3, h4, h5⟩ := ((eventually_limL (breaks_valid (ext w Y c) k) z).and
      ((eventually_limL (breaks_valid w k) z).and (((off_finite hS z).filter_mono nhdsWithin_le_nhds).and
        (a1.and a3)))).exists
    rw [← h1.2, ← h2.2]
    refine (h q (h3 (ne_of_lt h4))).trans ?_
    simp only [h5]
  · obtain ⟨q, h1, h2, h3, h4, h5⟩ := ((eventually_limR (breaks_valid (ext w Y c) k) z).and
      ((eventually_limR (breaks_valid w k) z).and (((off_finite hS z).filter_mono nhdsWithin_le_nhds).and
        (a2.and a4)))).exists
    rw [← h1.2, ← h2.2]
    refine (h q (h3 (ne_of_gt h4))).trans ?_
    simp only [h5]

/-- **The remote mark seen from a new root.** -/
theorem ext_root (hk : ordinary k) (hw : w.ordered) {p : ℝ} (hp : p ≤ 0) (hpY : Y < p) (hc : c ≠ 0)
    (hs : ∀ m ∈ w.sites .left, Y < m) (hopp : ∀ r, 0 ≤ r → avoid k ≤ (w.atNewRoot k p).cum .right r) :
    Rel k .left ((ext w Y c).atNewRoot k p) (ext (w.atNewRoot k p) (Y - p) c) := by
  have hY : Y < 0 := hpY.trans_le hp
  have ho : (ext w Y c).ordered := ext_ordered hw hY.le fun m hm => (hs m.1 ⟨m.2, hm⟩).le
  have o1 : ((ext w Y c).atNewRoot k p).ordered := N5_2.word_ordered _ _ _ _
  have o0 : (w.atNewRoot k p).ordered := N5_2.word_ordered _ _ _ _
  have hp' : 0 ≤ Side.left.sign * p := by simp only [Side.sign]; linarith
  have hsub : ∀ q ∈ sit .left (w.atNewRoot k p), Y - p < q := fun q hq => by
    have := hs _ (sit_root_sub hw hp' hq).1
    linarith
  have o2 : (ext (w.atNewRoot k p) (Y - p) c).ordered := ext_ordered o0 (by linarith) fun m hm => by
    rcases (N14_1.left_nonpos o0 (m := m) hm).eq_or_lt with h0 | h0
    · rw [h0]; linarith
    · exact (hsub m.1 ⟨⟨m.2, hm⟩, by show 0 < Side.left.sign * m.1; simp only [Side.sign]; linarith⟩).le
  have hcum : ∀ σ r, 0 ≤ r → ((ext w Y c).atNewRoot k p).cum σ r =
      (ext (w.atNewRoot k p) (Y - p) c).cum σ r := by
    obtain ⟨S₁, f1, h1⟩ := heights_root hk.1 (ext w Y c) p
    obtain ⟨S₂, f2, h2⟩ := heights_root hk.1 w p
    obtain ⟨S₃, f3, h3⟩ := ext_heights (k := k) (c := c) hw ho hY
    obtain ⟨S₄, f4, h4⟩ := ext_heights (k := k) (c := c) o0 o2 (by linarith)
    refine fun σ r hr => cum_hgts hk.1 o1 o2 ⟨(S₁ ∪ S₂) ∪ ((fun y => y + p) ⁻¹' S₃ ∪ S₄),
      (f1.union f2).union ((f3.preimage (add_left_injective p).injOn).union f4), fun z hz => ?_⟩ σ hr
    simp only [mem_union, not_or, mem_preimage] at hz
    rw [h1 z hz.1.1, h3 _ hz.2.1, h4 z hz.2.2, h2 z hz.1.2]
    simp only [lt_sub_iff_add_lt]
  refine ⟨o1, o2, hcum, fun r hr => ?_, fun x hx => .inl ?_⟩
  · show avoid k ≤ ((ext w Y c).atNewRoot k p).cum .right r
    rw [hcum .right r hr, (ext_cum _ _ _ r).2]
    exact hopp r hr
  · have hx0 : 0 < Side.left.sign * x := hx
    have e1 : x ∈ ((ext w Y c).atNewRoot k p).sites .left ↔ x ∈ sit .left ((ext w Y c).atNewRoot k p) :=
      ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
    have e2 : x ∈ (w.atNewRoot k p).sites .left ↔ x ∈ sit .left (w.atNewRoot k p) :=
      ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
    rw [e1, ext_sites, e2, mem_sit_root, mem_sit_root, (lim_step hw ho hY _).1, (lim_step hw ho hY _).2]
    have hl := lam_pos hk.1
    rcases lt_trichotomy (x + p) Y with h | h | h
    · rw [ite_eq_left h, ite_eq_left h.le]
      have : x ≠ Y - p := by intro e; linarith
      simp only [this, or_false, ne_eq, sub_left_inj]
    · rw [h, ite_eq_left le_rfl, ite_eq_right (lt_irrefl _)]
      have h5 : ∀ᶠ z in 𝓝 Y, w.heights k z = w.heights k Y := breaks_valid w k Y fun h6 => by
        have h7 := N8_4Fin.spot_side (σ := .left) hw h6 (by simp only [Side.sign]; linarith)
        exact lt_irrefl _ (hs _ h7.1)
      rw [limL_eq (nhdsWithin_le_nhds h5), limR_eq (nhdsWithin_le_nhds h5)]
      refine iff_of_true ⟨hx0, fun e => ?_⟩ (.inr (by linarith))
      have : lam k * c = 0 := by linarith
      exact (mul_ne_zero hl.ne' hc) this
    · rw [ite_eq_right (not_lt.2 h.le), ite_eq_right (not_le.2 h)]
      have : x ≠ Y - p := by intro e; linarith
      simp only [this, or_false, sub_zero]

/-- The total weight does not change with the root. -/
theorem total_root (hk : 0 < k) (hw : w.ordered) (p : ℝ) :
    (w.atNewRoot k p).total .left = w.total .left := by
  obtain ⟨S, hS, h⟩ := heights_root hk w p
  refine N8_4Fin.total_of_big hk (N5_2.word_ordered _ _ _ _) ?_
  have h1 : Tendsto (fun r : ℝ => r - p) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [N8_4Fin.off_large .left hS, h1.eventually (N8_4Fin.off_large .left
    (Finset.finite_toSet (spots w .left))), h1.eventually (cum_total w .left),
    h1.eventually_gt_atTop 0] with r h2 h3 h4 h5
  have e : Side.left.sign * r + p = Side.left.sign * (r - p) := by simp only [Side.sign]; ring
  rw [h _ h2, e, heights_cum hw .left (by rw [ss]; exact h5) (not_spot h3), ss, h4]

theorem total_pushed (w : Word) (W : ℝ → ℝ) (t : ℝ) (s : Side) : (pushed w W t).total s = w.total s := by
  rw [N8_3Fin.total_eq_sum, N8_3Fin.total_eq_sum, N7_3Fin.atSide_pushed, List.map_map]
  rfl

end IGBlueprint.Lib.N8_2Fin
