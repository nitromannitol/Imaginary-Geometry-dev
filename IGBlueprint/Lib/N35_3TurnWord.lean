import IGBlueprint.Lib.N35_3Circular
import IGBlueprint.Lib.N35_3Sums

/-!
# Node 35.3: which words are branching

* `retarget_branching`: moving the pole of a branching word gives a branching word.
* `branching_of_circular`: a legal word whose circle word at one interior target is legal is
  branching.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Real Classical
namespace IGBlueprint.Lib.N35_3

theorem positive_branching {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) {e : ℝ}
    (he : 0 < e) : (w.positiveTarget K e).branching K := by
  refine ⟨positive_legal hK hw he, fun s r hr => ?_⟩
  rw [cum_wt]
  cases s with
  | right =>
    change wt (w.positiveTarget K e).right _ < K-4
    rw [wt_new_right]
    refine (wt_right hK hw _ fun x y hx hxy hy => ?_).2
    have h1 : x < e := hxy.trans_lt hy.1
    refine ⟨h1, ?_⟩
    have h2 := mob_right he hx h1
    have h3 := mob_mono hxy (mul_pos (by linarith : 0 < e-x) (by linarith [hy.1] : 0 < e-y))
    rw [abs_of_nonneg h2]
    exact h3.trans ((le_abs_self _).trans hy.2)
  | left =>
    change wt (w.positiveTarget K e).left _ < K-4
    rw [wt_new_left]
    rcases lt_or_ge r e with hre | hre
    · have h1 : ¬|(-e)| ≤ r := by rw [abs_neg, abs_of_pos he]; exact not_le.2 hre
      have h2 : wt w.right (fun x => e < x ∧ |mob e x| ≤ r) = 0 := wt_false fun m _ hm => by
        have h3 := mob_tail he hm.1
        have h4 := neg_le_abs (mob e m.1)
        linarith [hm.2]
      rw [ite_no h1, h2, add_zero, add_zero]
      refine (wt_left hK hw _ fun x y hx hyx hy => ?_).2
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
        linarith [hx.2]).1
      rw [ite_yes h1, h2]
      have h6 : w.balance K = K-6-w.total .left-w.total .right := rfl
      rw [h6]
      linarith

/-- Moving the pole of a branching word gives a branching word. -/
theorem retarget_branching {w : Word} {K : ℝ} (hK : 4 < K) (hw : w.branching K) {e : ℝ}
    (he : e ≠ 0) : (w.retarget K e).branching K := by
  unfold Word.retarget
  by_cases h : 0 < e
  · rw [ite_eq_left h]
    exact positive_branching hK hw h
  · rw [ite_eq_right h]
    exact branching_swap (positive_branching hK (branching_swap hw)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 h) he)))

/-! ### A legal circle word gives the upper bounds -/

theorem loc_strict {u : ℂ} (hu : u ∈ H) {x y : ℝ} (h : x < y) : loc u x < loc u y := by
  refine lt_of_le_of_ne (loc_mono hu h.le) fun h1 => ?_
  have him : ∀ z : ℝ, (u-z).im = u.im := fun z => by simp
  have hpos : 0 < u.im := hu
  have hne : ∀ z : ℝ, u-z ≠ 0 := fun z h0 => by
    have := him z
    rw [h0, Complex.zero_im] at this
    exact hpos.ne this
  have h2 : (u-x).arg = (u-y).arg := by unfold loc at h1; linarith
  have h3 := (Complex.arg_eq_arg_iff (hne x) (hne y)).1 h2
  have h4 : ((‖u-y‖/‖u-x‖ : ℝ) : ℂ)*(u-x) = u-y := by
    rw [Complex.ofReal_div]
    exact h3
  have h5 := congrArg Complex.im h4
  rw [Complex.im_ofReal_mul, him, him] at h5
  have h6 : ‖u-y‖/‖u-x‖ = 1 := by
    have : (‖u-y‖/‖u-x‖ - 1)*u.im = 0 := by linarith
    rcases mul_eq_zero.1 this with h7 | h7
    · linarith
    · exact absurd h7 hpos.ne'
  rw [h6, Complex.ofReal_one, one_mul] at h4
  have h7 := congrArg Complex.re h4
  simp only [Complex.sub_re, Complex.ofReal_re] at h7
  linarith

theorem level_below (l : List ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ t', 0 < t' ∧ t' < t ∧ ∀ g ∈ l, g < t → g ≤ t' := by
  induction l with
  | nil => exact ⟨t/2, by linarith, by linarith, fun g hg => absurd hg List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨t', h0, h1, h2⟩ := ih
    by_cases ha : a < t
    · refine ⟨max a t', lt_max_of_lt_right h0, max_lt ha h1, fun g hg hgt => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact le_max_left _ _
      · exact (h2 g hg hgt).trans (le_max_right _ _)
    · refine ⟨t', h0, h1, fun g hg hgt => ?_⟩
      rcases List.mem_cons.1 hg with rfl | hg
      · exact absurd hgt ha
      · exact h2 g hg hgt

theorem level_above (l : List ℝ) {t T : ℝ} (ht : t < T) :
    ∃ t', t < t' ∧ t' < T ∧ ∀ g ∈ l, t < g → t' ≤ g := by
  obtain ⟨s, h0, h1, h2⟩ := level_below (l.map fun g => T-g) (sub_pos.2 ht)
  refine ⟨T-s, by linarith, by linarith, fun g hg hgt => ?_⟩
  have := h2 (T-g) (List.mem_map.2 ⟨g, hg, rfl⟩) (by linarith)
  linarith

/-- A legal word whose circle word at one interior target is legal is branching: the partial sums
beyond the closing mark are `K-6` minus the sums of the word. -/
theorem branching_of_circular {w : Word} {K : ℝ} (hw : w.legal) {u : ℂ} (hu : u ∈ H)
    (ha : (w.circular K u).legal) : w.branching K := by
  have hbal : w.balance K = K-6-w.total .left-w.total .right := rfl
  have h0 := loc_mem hu 0
  refine ⟨hw, fun s r hr => ?_⟩
  rw [cum_wt]
  cases s with
  | left =>
    change wt w.left _ < K-4
    have hr1 := loc_mem hu (-r)
    have hr2 : loc u (-r) ≤ loc u 0 := loc_mono hu (by linarith)
    obtain ⟨t, ht0, ht1, ht⟩ := level_below
      ((fullTurn - loc u 0) :: w.left.map fun m => loc u m.1 + fullTurn - loc u 0)
      (t := loc u (-r) + fullTurn - loc u 0) (by linarith)
    have hc : fullTurn - loc u 0 ≤ t := ht _ List.mem_cons_self (by linarith)
    have h1 := (ha.2 t ⟨ht0.le, by linarith⟩).1.trans_eq
      ((Finset.sum_congr rfl fun i _ => ite_iff Iff.rfl _ _).trans
        (circ_sum w K u fun y => y ≤ t))
    have h3 : wt w.right (fun x => loc u x - loc u 0 ≤ t) = w.total .right := by
      rw [N7_1H.total_eq]
      exact wt_true fun m _ => by linarith [(loc_mem hu m.1).2]
    have h4 : wt w.left (fun x => loc u x + fullTurn - loc u 0 ≤ t) =
        wt w.left (fun x => ¬|x| ≤ r) := wt_congr fun m hm => by
      have hm0 : m.1 ≤ 0 := N14_1.left_nonpos hw.1 hm
      rw [abs_of_nonpos hm0]
      constructor
      · intro h5 h6
        have h7 := loc_mono hu (by linarith : -r ≤ m.1)
        linarith
      · intro h5
        have h7 := loc_strict hu (by linarith [not_le.1 h5] : m.1 < -r)
        exact ht _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, hm, rfl⟩)) (by linarith)
    have h5 := wt_not w.left (fun x => |x| ≤ r)
    have h6 : (w.left.map Prod.snd).sum = w.total .left := (N7_1H.total_eq w .left).symm
    rw [ite_yes hc, h3, h4, hbal] at h1
    linarith
  | right =>
    change wt w.right _ < K-4
    have hr1 := loc_mem hu r
    have hr2 : loc u 0 ≤ loc u r := loc_mono hu hr
    obtain ⟨t, ht0, ht1, ht⟩ := level_above
      (w.right.map fun m => loc u m.1 - loc u 0)
      (t := loc u r - loc u 0) (T := fullTurn - loc u 0) (by linarith)
    have hc : t ≤ fullTurn - loc u 0 := ht1.le
    have h1 := (ha.2 t ⟨by linarith, by linarith⟩).2.trans_eq
      ((Finset.sum_congr rfl fun i _ => ite_iff Iff.rfl _ _).trans
        (circ_sum w K u fun y => t ≤ y))
    have h3 : wt w.left (fun x => t ≤ loc u x + fullTurn - loc u 0) = w.total .left := by
      rw [N7_1H.total_eq]
      exact wt_true fun m _ => by linarith [(loc_mem hu m.1).1]
    have h4 : wt w.right (fun x => t ≤ loc u x - loc u 0) =
        wt w.right (fun x => ¬|x| ≤ r) := wt_congr fun m hm => by
      have hm0 : 0 ≤ m.1 := N14_1.right_nonneg hw.1 hm
      rw [abs_of_nonneg hm0]
      constructor
      · intro h5 h6
        have h7 := loc_mono hu h6
        linarith
      · intro h5
        have h7 := loc_strict hu (not_le.1 h5)
        exact ht _ (List.mem_map.2 ⟨m, hm, rfl⟩) (by linarith)
    have h5 := wt_not w.right (fun x => |x| ≤ r)
    have h6 : (w.right.map Prod.snd).sum = w.total .right := (N7_1H.total_eq w .right).symm
    rw [ite_yes hc, h3, h4, hbal] at h1
    linarith

end IGBlueprint.Lib.N35_3
