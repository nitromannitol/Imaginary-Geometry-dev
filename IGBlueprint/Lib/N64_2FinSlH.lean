import IGBlueprint.Lib.N64_2FinSlF
import IGBlueprint.Lib.N64_2FinSlC
import IGBlueprint.Lib.N51_3FinBrb
import IGBlueprint.Lib.N62_1FinNul
import IGBlueprint.Lib.N57_2FinWrd
import IGBlueprint.Lib.N47_2FinLawPrdWrd

/-!
# Node 64.2: the cell in the critical case

`range_word`: in the return range the word of the frame stays above the critical weight. `miss_ae`: then the walks miss the rational points.
`Cel.critical`: so no side of the cell has an interval on the line, and the word of the cell is the critical one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N64_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N47_2Fin.Pie IGBlueprint.Lib.N47_2FinLaw
open IGBlueprint.Lib.N35_3 (wt wt_new_left wt_new_right wt_true wt_false wt_not cum_wt mob mob_mono mob_left mob_right mob_tail ite_no)

variable {K : ℝ} {v w : Word} {e : Sph} {g : HField} {u τ : ℂ}

theorem positive_range (hK : narrow K) (hw : w.returnRange K) {a : ℝ} (he : 0 < a) (s : Side) {r : ℝ} (_hr : 0 ≤ r) :
    crit K < (w.positiveTarget K a).cum s r := by
  cases s with
  | right =>
    rw [cum_wt]
    change crit K < wt (w.positiveTarget K a).right _
    rw [wt_new_right]
    refine (N62_1Fin.wt_right' hK hw _ fun x y hx hxy hy => ?_).1
    have h1 : x < a := hxy.trans_lt hy.1
    refine ⟨h1, ?_⟩
    have h2 := mob_right he hx h1
    have h3 := mob_mono hxy (mul_pos (by linarith : 0 < a-x) (by linarith [hy.1] : 0 < a-y))
    rw [abs_of_nonneg h2]
    exact h3.trans ((le_abs_self _).trans hy.2)
  | left =>
    rcases lt_or_ge r a with hre | hre
    · rw [cum_wt]
      change crit K < wt (w.positiveTarget K a).left _
      rw [wt_new_left]
      have h1 : ¬|(-a)| ≤ r := by rw [abs_neg, abs_of_pos he]; exact not_le.2 hre
      have h2 : wt w.right (fun x => a < x ∧ |mob a x| ≤ r) = 0 := wt_false fun m _ hm => by
        have h3 := mob_tail he hm.1
        have h4 := neg_le_abs (mob a m.1)
        linarith [hm.2]
      rw [ite_no h1, h2, add_zero, add_zero]
      refine (N62_1Fin.wt_left' hK hw _ fun x y hx hyx hy => ?_).1
      have h3 := mob_mono hyx (mul_pos (by linarith : 0 < a-y) (by linarith : 0 < a-x))
      have h4 := (mob_left he hx).2
      have h5 := neg_le_abs (mob a y)
      rw [abs_of_nonpos h4]
      linarith
    · exact N51_3Fin.crit_far hK.1 hw.1.1 (fun s r hr => (hw.2 s r hr).2) he hre

/-- **The word of the frame in the return range.** -/
theorem range_word (hK : narrow K) (hw : w.returnRange K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) (s : Side) {r : ℝ} (hr : 0 ≤ r) :
    crit K < (wordAt K w e).cum s r := by
  unfold wordAt
  split_ifs with h
  · exact (hw.2 s r hr).1
  · have hp := value_ne_zero he h0 h
    unfold Word.retarget
    split_ifs with h1
    · exact positive_range hK hw h1 s hr
    · rw [N5_4.cum_swap]
      refine positive_range hK ⟨⟨N15_3.ordered_swap hw.1.1, fun s r hr => ?_⟩, fun s r hr => ?_⟩ (by
        have := lt_of_le_of_ne (not_lt.1 h1) hp; linarith) _ hr
      · rw [N5_4.cum_swap]; exact hw.1.2 _ r hr
      · rw [N5_4.cum_swap]; exact hw.2 _ r hr

/-- **The walks miss the rational points.** -/
theorem miss_ae (hK : narrow K) (hw : w.returnRange K) (he : e ∈ frontier half) (h0 : e ≠ pt 0) :
    ∀ᵐ g ∂w.field K, ∀ q : ℚ, q ≠ 0 → realPt q ∉ (two K w e g).1.trace ∧ realPt q ∉ (two K w e g).2.trace := by
  have hb := N62_1Fin.branching_of hK hw
  have hK0 : 0 < K := by linarith [hK.1]
  have hv := word_legal' hK.1 hb he h0
  have hA := N64_2Fin.frame_law (e := e) hK0 hb.1.1 he h0
  have h1 : ∀ᵐ g ∂w.field K, ∀ q : ℚ, q ≠ 0 → realPt (-((q : ℝ))⁻¹) ∉ (crd K w e g).trace := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : q = 0
    · exact ae_of_all _ fun g h => absurd hq h
    have hq' : (-((q : ℝ))⁻¹) ≠ 0 := neg_ne_zero.2 (inv_ne_zero (by exact_mod_cast hq))
    obtain ⟨s, hs⟩ := N9_3Fin.sign_pos_or hq'
    have h2 := N51_3Fin.miss_point hK0 hv.1 (s := s) (x := -((q : ℝ))⁻¹) hs (fun y hy _ => hv.2 s y hy)
      (range_word hK hw he h0 s (abs_nonneg _))
    filter_upwards [joint_ae hK0 hv.1 (measurableSet_setOfPred.2 (Wal.meas_on measurable_id measurable_const)).compl h2 hA] with g hg _
    exact hg
  filter_upwards [typ_ae hK hb he h0, h1] with g h3 h4 q hq
  have hTs : ((crd K w e g).map exchange).trace = exchange '' (crd K w e g).trace := by
    obtain ⟨σ, hσ⟩ := exists_seen (c := crd K w e g) N17_2Rev.continuous_exchange.continuousOn N7_1C.exchange_injective.injOn
    exact hσ.trace
  have hoff : realPt q ∉ ((crd K w e g).map exchange).trace := by
    rw [hTs]
    rintro ⟨p, hp, e1⟩
    refine h4 q hq ?_
    have e2 : exchange (realPt q) = realPt (-((q : ℝ))⁻¹) := by
      show exchange (pt ((q : ℝ) : ℂ)) = _
      rw [N59_2Fin.exchange_of_ne (by exact_mod_cast hq)]
      show pt _ = pt _
      push_cast; rfl
    rw [← e2, ← e1, N3_2.exchange_exchange]; exact hp
  exact ⟨fun h => hoff (h3.tri.backL.1 h), fun h => hoff (h3.tri.backR.1 h)⟩

/-- **No side of the cell has an interval on the line.** -/
theorem Cel.no_side {y : Pk} {b : Steps} (h : Cel K w e u τ g y b)
    (hm : ∀ q : ℚ, q ≠ 0 → realPt q ∉ (two K w e g).1.trace ∧ realPt q ∉ (two K w e g).2.trace) : (cel y b).genuine Complex.I = ∅ := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.2 hne
  have hρ := rho_pos y
  have ho : IsOpen ((cel y b).genuine Complex.I) := isOpen_interior
  obtain ⟨a₀, b₀, ⟨h1, h2⟩, h3⟩ := (mem_nhds_iff_exists_Ioo_subset).1 (ho.mem_nhds hx₀)
  -- an interval off zero
  obtain ⟨a, b', hab, hsub⟩ : ∃ a b', a < b' ∧ ∀ x ∈ Icc a b', x ≠ 0 ∧ x ∈ (cel y b).genuine Complex.I := by
    rcases le_or_gt 0 x₀ with h4 | h4
    · refine ⟨(2 * x₀ + b₀) / 3, (x₀ + 2 * b₀) / 3, by linarith, fun x hx => ⟨?_, h3 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩⟩
      have h5 : 0 < x := by linarith [hx.1]
      exact h5.ne'
    · refine ⟨(2 * x₀ + a₀) / 3, x₀, by linarith, fun x hx => ⟨(hx.2.trans_lt h4).ne, h3 ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩⟩
  set c := y.2.1 with hc
  have hrel := h.rel'
  have him : ∀ x ∈ Icc a b', (c.f ((rho y * x : ℝ) : ℂ)).im = 0 := fun x hx => by
    have h5 : (cel y b).chart Complex.I (realPt x) ∈ frontier half :=
      (interior_subset : interior {x : ℝ | (cel y b).chart Complex.I (realPt x) ∈ frontier half} ⊆ _) (hsub x hx).2
    exact (h.stq.side_front hrel hρ (hsub x hx).1).1 h5
  have hcont : ContinuousOn (fun x : ℝ => (c.f ((rho y * x : ℝ) : ℂ)).re) (Icc a b') := by
    refine Complex.continuous_re.comp_continuousOn (hrel.geom.gcont.comp (Continuous.continuousOn ?_) fun x _ => real_cl _)
    exact Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
  have hpre : IsPreconnected ((fun x : ℝ => (c.f ((rho y * x : ℝ) : ℂ)).re) '' Icc a b') := isPreconnected_Icc.image _ hcont
  have hne' : (c.f ((rho y * a : ℝ) : ℂ)).re ≠ (c.f ((rho y * b' : ℝ) : ℂ)).re := fun e1 => by
    have e2 : c.f ((rho y * a : ℝ) : ℂ) = c.f ((rho y * b' : ℝ) : ℂ) :=
      Complex.ext e1 ((him a (left_mem_Icc.2 hab.le)).trans (him b' (right_mem_Icc.2 hab.le)).symm)
    have e3 := Complex.ofReal_injective (hrel.geom.ginj (real_cl _) (real_cl _) e2)
    exact hab.ne (mul_left_cancel₀ hρ.ne' e3)
  have key : ∀ p q : ℝ, p < q → p ∈ (fun x : ℝ => (c.f ((rho y * x : ℝ) : ℂ)).re) '' Icc a b' →
      q ∈ (fun x : ℝ => (c.f ((rho y * x : ℝ) : ℂ)).re) '' Icc a b' → False := fun p q hpq hp hq => by
    obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℚ, r ≠ 0 ∧ p < r ∧ (r : ℝ) < q := by
      obtain ⟨r, h4, h5⟩ := exists_rat_btwn hpq
      by_cases hr : r = 0
      · subst hr
        obtain ⟨r', h6, h7⟩ := exists_rat_btwn h5
        exact ⟨r', fun e => by rw [e] at h6; exact lt_irrefl _ h6, h4.trans h6, h7⟩
      · exact ⟨r, hr, h4, h5⟩
    obtain ⟨x, hx, e1⟩ := hpre.Icc_subset hp hq ⟨hr1.le, hr2.le⟩
    have e2 : c.f ((rho y * x : ℝ) : ℂ) = ((r : ℝ) : ℂ) := Complex.ext e1 (by rw [him x hx, Complex.ofReal_im])
    rcases le_total 0 (rho y * x) with h4 | h4
    · exact (hm r hr0).2 (by have := h.hit.rel.rgt _ h4; rw [e2] at this; exact this)
    · exact (hm r hr0).1 (by have := h.hit.rel.lft _ h4; rw [e2] at this; exact this)
  have m1 := mem_image_of_mem (fun x : ℝ => (c.f ((rho y * x : ℝ) : ℂ)).re) (left_mem_Icc.2 hab.le)
  have m2 := mem_image_of_mem (fun x : ℝ => (c.f ((rho y * x : ℝ) : ℂ)).re) (right_mem_Icc.2 hab.le)
  rcases lt_or_gt_of_ne hne' with h4 | h4
  · exact key _ _ h4 m1 m2
  · exact key _ _ h4 m2 m1

/-- **A cell without an interval on the line is critical.** -/
theorem crit_disk (hK : narrow K) {d : RoundCell} (h : d.inherits K w u) (hg : d.genuine u = ∅) : criticalDisk K d := by
  refine ⟨?_, N57_2Fin.crit_word hK h hg⟩
  intro s r hr
  have h6 := h.2.2.2.2.2.1
  have h1 := cum_near (d.b.innerWord K) s r
  have h2 : ∀ᶠ r' in 𝓝[>] r, (s.opp.sign * r'⁻¹) ∉ (d.b.changes : Set ℝ) := by
    have hinj : InjOn (fun r' : ℝ => s.opp.sign * r'⁻¹) ((fun r' : ℝ => s.opp.sign * r'⁻¹) ⁻¹' (d.b.changes : Set ℝ)) := fun a _ b _ e => by
      have : s.opp.sign ≠ 0 := by cases s <;> simp [Side.sign, Side.opp]
      exact inv_injective (mul_left_cancel₀ this e)
    have hf := ((Finset.finite_toSet d.b.changes).preimage hinj)
    have h3 := (hf.sdiff (t := {r})).isClosed.isOpen_compl.mem_nhds (show r ∈ _ from fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with x a (b : r < x) c
    exact a ⟨c, ne_of_gt b⟩
  obtain ⟨r', ⟨a1, a2⟩, a3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hr' : 0 < r' := hr.trans_lt a3
  have h4 : s.opp.sign * r'⁻¹ ∈ s.opp.ray := by
    show 0 < s.opp.sign * (s.opp.sign * r'⁻¹)
    have : s.opp.sign * s.opp.sign = 1 := by cases s <;> simp [Side.sign, Side.opp]
    rw [← mul_assoc, this, one_mul]; exact inv_pos.2 hr'
  have h5 := (h6 s.opp _ h4 a2 (by rw [hg]; exact notMem_empty _)).2
  have e1 : |(s.opp.sign * r'⁻¹)⁻¹| = r' := by
    rw [mul_inv, inv_inv, abs_mul, abs_of_pos hr']
    cases s <;> simp [Side.sign, Side.opp]
  have e2 : s.opp.opp = s := by cases s <;> rfl
  rw [e1, e2] at h5
  rw [← a1]; exact h5

theorem Cel.critical {y : Pk} {b : Steps} (h : Cel K w e u τ g y b) (hK : narrow K)
    (hm : ∀ q : ℚ, q ≠ 0 → realPt q ∉ (two K w e g).1.trace ∧ realPt q ∉ (two K w e g).2.trace) : criticalDisk K (cel y b) :=
  crit_disk hK h.bok.2.2.2 (h.no_side hm)

end IGBlueprint.Lib.N64_2Fin
