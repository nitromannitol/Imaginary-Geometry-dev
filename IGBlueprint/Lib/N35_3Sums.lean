import IGBlueprint.Lib.N35_3MarkSums
import IGBlueprint.Lib.N5_4Mirror

/-!
# Node 35.3: the retargeted word is legal

* `wt_new_left`, `wt_new_right`: weights of the retargeted word in the marks of the old one.
* `positive_legal`: the case of a target on the positive side.
* `sums35`: the retargeted word of a branching word is legal.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped Real Classical

namespace IGBlueprint.Lib.N35_3

/-- The change of the marks when `e` becomes the target. -/
abbrev mob (e x : ℝ) : ℝ := e*x/(e-x)

theorem mob_mono {e x y : ℝ} (h : x ≤ y) (hp : 0 < (e-x)*(e-y)) : mob e x ≤ mob e y := by
  have h1 : e-x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hp; exact lt_irrefl _ hp
  have h2 : e-y ≠ 0 := fun h0 => by rw [h0, mul_zero] at hp; exact lt_irrefl _ hp
  have h3 : mob e y - mob e x = e^2*(y-x)/((e-x)*(e-y)) := by
    unfold mob
    field_simp
    ring
  have h4 : 0 ≤ e^2*(y-x)/((e-x)*(e-y)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hp.le
  linarith

theorem mob_left {e x : ℝ} (he : 0 < e) (hx : x ≤ 0) : -e < mob e x ∧ mob e x ≤ 0 := by
  have h : 0 < e-x := by linarith
  refine ⟨(lt_div_iff₀ h).2 (by nlinarith [mul_pos he he]),
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he.le hx) h.le⟩

theorem mob_right {e x : ℝ} (he : 0 < e) (hx : 0 ≤ x) (hxe : x < e) : 0 ≤ mob e x :=
  div_nonneg (mul_nonneg he.le hx) (by linarith)

theorem mob_tail {e x : ℝ} (he : 0 < e) (hx : e < x) : mob e x < -e := by
  have h : e-x < 0 := by linarith
  exact (div_lt_iff_of_neg h).2 (by nlinarith [mul_pos he he])

theorem wt_new_left (w : Word) (K e : ℝ) (p : ℝ → Prop) :
    wt (w.positiveTarget K e).left p = wt w.left (fun x => p (mob e x)) +
      (if p (-e) then w.balance K else 0) + wt w.right (fun x => e < x ∧ p (mob e x)) := by
  change wt (w.left.map (fun m => (mob e m.1, m.2)) ++ [(-e, w.balance K)] ++
    (w.right.filter _).reverse.map (fun m => (mob e m.1, m.2))) p = _
  rw [wt_append, wt_append, wt_map, wt_map, wt_reverse, wt_filter w.right _ (fun x => e < x)]
  · congr 2
    rw [wt_cons]
    simp [wt]
  · intro m
    exact decide_eq_true_iff

theorem wt_new_right (w : Word) (K e : ℝ) (p : ℝ → Prop) :
    wt (w.positiveTarget K e).right p = wt w.right (fun x => x < e ∧ p (mob e x)) := by
  change wt ((w.right.filter _).map (fun m => (mob e m.1, m.2))) p = _
  rw [wt_map, wt_filter w.right _ (fun x => x < e)]
  intro m
  exact decide_eq_true_iff

theorem positive_ordered {w : Word} (hw : w.ordered) (K : ℝ) {e : ℝ} (he : 0 < e) :
    (w.positiveTarget K e).ordered := by
  have hl : ∀ m ∈ w.left, m.1 ≤ 0 := fun m hm => N14_1.left_nonpos hw hm
  have hr : ∀ m ∈ w.right, 0 ≤ m.1 := fun m hm => N14_1.right_nonneg hw hm
  have htail : ∀ m ∈ (w.right.filter fun x => decide (e < x.1)), e < m.1 := fun m hm =>
    decide_eq_true_iff.1 (List.mem_filter.1 hm).2
  have hhead : ∀ m ∈ (w.right.filter fun x => decide (x.1 < e)), 0 ≤ m.1 ∧ m.1 < e :=
    fun m hm => ⟨hr m (List.mem_filter.1 hm).1, decide_eq_true_iff.1 (List.mem_filter.1 hm).2⟩
  refine ordered_of ?_ ?_ ?_ ?_
  · refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨?_, List.pairwise_singleton _ _, ?_⟩,
      ?_, ?_⟩
    · refine List.pairwise_map.2 ((left_pairwise hw).imp_of_mem fun {a b} ha hb hab => ?_)
      exact mob_mono hab (mul_pos (by linarith [hl b hb]) (by linarith [hl a ha]))
    · intro a ha b hb
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_singleton.1 hb]
      exact (mob_left he (hl m hm)).1.le
    · refine List.pairwise_map.2 (List.pairwise_reverse.2
        (((right_pairwise hw).filter _).imp_of_mem fun {a b} ha hb hab => ?_))
      exact mob_mono hab (mul_pos_of_neg_of_neg (by linarith [htail a ha])
        (by linarith [htail b hb]))
    · intro a ha b hb
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb
      have h1 := mob_tail he (htail m (List.mem_reverse.1 hm))
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 ha
        exact h1.le.trans (mob_left he (hl m' hm')).1.le
      · rw [List.mem_singleton.1 ha]
        exact h1.le
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
        exact (mob_left he (hl m hm)).2
      · rw [List.mem_singleton.1 ha]
        exact neg_nonpos.2 he.le
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
      have h1 := mob_tail he (htail m (List.mem_reverse.1 hm))
      exact h1.le.trans (neg_nonpos.2 he.le)
  · refine List.pairwise_map.2
      (((right_pairwise hw).filter _).imp_of_mem fun {a b} ha hb hab => ?_)
    exact mob_mono hab (mul_pos (by linarith [(hhead a ha).2]) (by linarith [(hhead b hb).2]))
  · intro a ha
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ha
    exact mob_right he (hhead m hm).1 (hhead m hm).2

theorem positive_legal {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) {e : ℝ}
    (he : 0 < e) : (w.positiveTarget K e).legal := by
  refine ⟨positive_ordered hw.1.1 K he, fun s r hr => ?_⟩
  rw [cum_wt]
  cases s with
  | right =>
    change -2 < wt (w.positiveTarget K e).right _
    rw [wt_new_right]
    refine (wt_right hK hw _ fun x y hx hxy hy => ?_).1
    have h1 : x < e := hxy.trans_lt hy.1
    refine ⟨h1, ?_⟩
    have h2 := mob_right he hx h1
    have h3 := mob_mono hxy (mul_pos (by linarith : 0 < e-x) (by linarith [hy.1] : 0 < e-y))
    rw [abs_of_nonneg h2]
    exact h3.trans ((le_abs_self _).trans hy.2)
  | left =>
    change -2 < wt (w.positiveTarget K e).left _
    rw [wt_new_left]
    rcases lt_or_ge r e with hre | hre
    · have h1 : ¬|(-e)| ≤ r := by rw [abs_neg, abs_of_pos he]; exact not_le.2 hre
      have h2 : wt w.right (fun x => e < x ∧ |mob e x| ≤ r) = 0 := wt_false fun m _ hm => by
        have h3 := mob_tail he hm.1
        have h4 := neg_le_abs (mob e m.1)
        linarith [hm.2]
      rw [ite_no h1, h2, add_zero, add_zero]
      refine (wt_left hK hw _ fun x y hx hyx hy => ?_).1
      have h3 := mob_mono hyx (mul_pos (by linarith : 0 < e-y) (by linarith : 0 < e-x))
      have h4 := (mob_left he hx).2
      have h5 := neg_le_abs (mob e y)
      rw [abs_of_nonpos h4]
      linarith
    · have h1 : |(-e)| ≤ r := by rw [abs_neg, abs_of_pos he]; exact hre
      have h2 : wt w.left (fun x => |mob e x| ≤ r) = w.total .left := by
        rw [N7_1H.total_eq]
        refine wt_true fun m hm => ?_
        have h3 := mob_left he (N14_1.left_nonpos hw.1.1 hm)
        rw [abs_of_nonpos h3.2]
        linarith [h3.1]
      have h3 := wt_not w.right (fun x => e < x ∧ |mob e x| ≤ r)
      have h4 : (w.right.map Prod.snd).sum = w.total .right := (N7_1H.total_eq w .right).symm
      have h5 := (wt_right hK hw (fun x => ¬(e < x ∧ |mob e x| ≤ r)) fun x y _ hxy hy hx => by
        have h6 : e < y := hx.1.trans_le hxy
        refine hy ⟨h6, ?_⟩
        have h7 := mob_mono hxy
          (mul_pos_of_neg_of_neg (by linarith [hx.1] : e-x < 0) (by linarith : e-y < 0))
        have h8 := mob_tail he h6
        have h9 := neg_le_abs (mob e x)
        rw [abs_of_nonpos (by linarith : mob e y ≤ 0)]
        linarith [hx.2]).2
      rw [ite_yes h1, h2]
      have h6 : w.balance K = K-6-w.total .left-w.total .right := rfl
      rw [h6]
      linarith

theorem legal_swap {w : Word} (hw : w.legal) : w.swap.legal :=
  ⟨N15_3.ordered_swap hw.1, fun s r hr => by rw [N5_4.cum_swap]; exact hw.2 _ r hr⟩

theorem branching_swap {w : Word} {K : ℝ} (hw : w.branching K) : w.swap.branching K :=
  ⟨legal_swap hw.1, fun s r hr => by rw [N5_4.cum_swap]; exact hw.2 _ r hr⟩

theorem sums35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (e : ℝ) (he : e ≠ 0) : (w.retarget K e).legal := by
  unfold Word.retarget
  by_cases h : 0 < e
  · rw [ite_eq_left h]
    exact positive_legal hK hw h
  · rw [ite_eq_right h]
    exact legal_swap (positive_legal hK (branching_swap hw)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) he)))

end IGBlueprint.Lib.N35_3
