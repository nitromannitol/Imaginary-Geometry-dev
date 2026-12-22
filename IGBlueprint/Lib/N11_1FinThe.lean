import IGBlueprint.Lib.N11_1FinPole

/-! # Node 11.1: the difference of two maps with the same moved pole -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Filter Topology Set Function Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N11_1FinRail

variable {P P' : ℂ → ℂ}

theorem Rail.ds_ne (h : Rail P) {z : ℂ} (hz : z ∈ box J (-1) 1) : dslope (rf P) q z ≠ 0 := by
  by_cases hq : z = q
  · rw [hq, dslope_same]
    exact h.cf_ne
  · rw [dslope_of_ne _ hq, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 fun he => hq (h.rinj hz q_box he)) (sub_ne_zero.2 hq)

/-- The reciprocal slope, normalized at the pole. -/
def rs (P : ℂ → ℂ) (z : ℂ) : ℂ := cf P / dslope (rf P) q z

theorem Rail.rs_diff (h : Rail P) : DifferentiableOn ℂ (rs P) (box J (-1) 1) := by
  have h1 := (Complex.differentiableOn_dslope
    ((isOpen_box isOpen_J (-1) 1).mem_nhds q_box)).2 h.rdiff
  exact (differentiableOn_const _).div h1 fun z hz => h.ds_ne hz

theorem Rail.rs_q (h : Rail P) : rs P q = 1 := by
  rw [rs, dslope_same]
  exact div_self h.cf_ne

/-- The difference of the two moved maps, across the pole. -/
def th (P P' : ℂ → ℂ) (z : ℂ) : ℂ := -dslope (fun w => rs P w - rs P' w) q z

theorem th_diff (h : Rail P) (h' : Rail P') : DifferentiableOn ℂ (th P P') (box J (-1) 1) :=
  ((Complex.differentiableOn_dslope ((isOpen_box isOpen_J (-1) 1).mem_nhds q_box)).2
    (h.rs_diff.sub h'.rs_diff)).neg

theorem Rail.rs_eq (P : ℂ → ℂ) {z : ℂ} (hq : z ≠ q) :
    rs P z / (z - q) = -mv P (rf P z) := by
  rw [rs, dslope_of_ne _ hq, slope_def_field, mv, rf_q, neg_div, neg_neg, div_div_eq_mul_div,
    div_right_comm, mul_div_assoc, div_self (sub_ne_zero.2 hq), mul_one]

theorem th_eq (h : Rail P) (h' : Rail P') {z : ℂ} (hq : z ≠ q) :
    th P P' z = mv P (rf P z) - mv P' (rf P' z) := by
  rw [th, dslope_of_ne _ hq, slope_def_field, h.rs_q, h'.rs_q, sub_self, sub_zero, sub_div,
    Rail.rs_eq P hq, Rail.rs_eq P' hq]
  ring

theorem th_box (h : Rail P) (h' : Rail P') {z : ℂ} (hz : z ∈ box J 0 1) :
    th P P' z = mv P (P z) - mv P' (P' z) := by
  have hq : z ≠ q := fun he => by
    have := hz.2.1
    rw [he] at this
    simp [q] at this
  rw [th_eq h h' hq, rf_up hz.2.1.le, rf_up hz.2.1.le]

theorem th_norm (h : Rail P) (h' : Rail P') {z : ℂ} (hz : z ∈ box J (-1) 1) :
    ‖th P P' z‖ ≤ 2 * CT := by
  have hoff : ∀ w ∈ box J (-1) 1, w ∉ ball q (1 / 4) → ‖th P P' w‖ ≤ 2 * CT := fun w hw hn => by
    have hq : w ≠ q := fun he => hn (he ▸ mem_ball_self (by norm_num))
    rw [th_eq h h' hq]
    have h1 := h.mv_le (h.far_box (by norm_num) (by norm_num) hw hn)
    have h2 := h'.mv_le (h'.far_box (by norm_num) (by norm_num) hw hn)
    exact (norm_sub_le _ _).trans (by linarith)
  by_cases hn : z ∈ ball q (1 / 4)
  · have hsub : closedBall q (1 / 4) ⊆ box J (-1) 1 :=
      (closedBall_subset_ball (by norm_num)).trans (ball_q (ρ := 1 / 2) le_rfl)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball q (1 / 4)) isBounded_ball
      ((th_diff h h').diffContOnCl_ball hsub) (fun w hw => ?_) (subset_closure hn)
    rw [frontier_ball q (by norm_num)] at hw
    refine hoff w (hsub (sphere_subset_closedBall hw)) fun hb => ?_
    rw [mem_sphere] at hw
    rw [mem_ball, hw] at hb
    exact lt_irrefl _ hb
  · exact hoff z hz hn

theorem Rail.rs_real (h : Rail P) {x : ℝ} (hx : x ∈ J) : (mv P (rf P x)).im = 0 := by
  have h1 : (rf P (x : ℂ)).im = 0 := by
    rw [rf_up (by simp)]
    exact h.real0 _ (by simpa using hx) (by simp)
  have h2 : (P q).im = 0 := h.real0 q (by simpa [q] using q_mem) (by simp [q])
  have h3 : rf P (x : ℂ) - P q = ((rf P (x : ℂ) - P q).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.sub_im, h1, h2, Complex.ofReal_im, sub_zero])
  rw [mv, h3, h.cf_real, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_im]

theorem th_real (h : Rail P) (h' : Rail P') : Real0 (th P P') := fun z hz h0 => by
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simpa using h0)
  have hoff : ∀ x : ℝ, x ∈ J → (x : ℂ) ≠ q → (th P P' x).im = 0 := fun x hx hn => by
    rw [th_eq h h' hn, Complex.sub_im, h.rs_real hx, h'.rs_real hx, sub_zero]
  by_cases hq : z = q
  · -- by continuity
    have hc : ContinuousAt (fun x : ℝ => (th P P' (x : ℂ)).im) (7 / 2) :=
      Complex.continuous_im.continuousAt.comp (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ))
        ((th_diff h h').continuousOn.continuousAt ((isOpen_box isOpen_J (-1) 1).mem_nhds q_box))
        Complex.continuous_ofReal.continuousAt)
    have h1 : Tendsto (fun x : ℝ => (th P P' (x : ℂ)).im) (𝓝[≠] (7 / 2)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_J.mem_nhds q_mem)]
        with x hx hxJ
      exact (hoff x hxJ fun he => hx (Complex.ofReal_injective he)).symm
    have h2 := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) h1
    rw [hq]
    exact h2
  · rw [hzr] at hq ⊢
    exact hoff _ hz hq

theorem turn_low {z : ℂ} (hz : z ∈ lowBox) : turn z ∈ tall := turn_tall (low_tall hz)

/-- The difference near the top rail. -/
def thT (P P' : ℂ → ℂ) (z : ℂ) : ℂ := mv P (P (turn z)) - mv P' (P' (turn z))

theorem q_low : q ∈ tall := ⟨by simpa [q] using q_mem, by simp [q]⟩

theorem Rail.mv_real (h : Rail P) {ζ : ℂ} (hζ : ζ.im = 0) : (mv P ζ).im = 0 := by
  have h2 : (P q).im = 0 := h.real0 q (by simpa [q] using q_mem) (by simp [q])
  have h3 : ζ - P q = ((ζ - P q).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.sub_im, hζ, h2, Complex.ofReal_im, sub_zero])
  rw [mv, h3, h.cf_real, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_im]

theorem Rail.top_ne (h : Rail P) {z : ℂ} (hz : z ∈ lowBox) : P (turn z) - P q ≠ 0 := fun h0 => by
  have h1 := h.inj (turn_low hz) q_low (sub_eq_zero.1 h0)
  have h2 := congrArg Complex.im h1
  rw [turn_im] at h2
  simp only [q, Complex.ofReal_im] at h2
  linarith [hz.2.2]

theorem Rail.top_cont (h : Rail P) : ContinuousOn (fun z => mv P (P (turn z))) lowBox :=
  continuousOn_const.div ((h.cont.comp turn_diff.continuous.continuousOn
    fun _ hz => turn_low hz).sub continuousOn_const) fun _ hz => h.top_ne hz

theorem thT_cont (h : Rail P) (h' : Rail P') : ContinuousOn (thT P P') lowBox :=
  h.top_cont.sub h'.top_cont

theorem box_low : box J 0 1 ⊆ lowBox := fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩

theorem box_wide : box J 0 1 ⊆ box J (-1) 1 := fun _ hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩

theorem thT_box (h : Rail P) (h' : Rail P') {z : ℂ} (hz : z ∈ box J 0 1) :
    thT P P' z = th P P' (turn z) := (th_box h h' (turn_box hz)).symm

theorem thT_diff (h : Rail P) (h' : Rail P') : DifferentiableOn ℂ (thT P P') (box J 0 1) :=
  ((((th_diff h h').mono box_wide).comp turn_diff.differentiableOn
    fun _ hz => turn_box hz)).congr fun _ hz => thT_box h h' hz

theorem thT_real (h : Rail P) (h' : Rail P') : Real0 (thT P P') := fun z hz h0 => by
  have h1 : (turn z).re ∈ J := by rw [turn_re, neg_J]; exact hz
  have h2 : (turn z).im = 1 := by rw [turn_im, h0, sub_zero]
  rw [thT, Complex.sub_im, h.mv_real (h.real _ h1 (Or.inr h2)),
    h'.mv_real (h'.real _ h1 (Or.inr h2)), sub_zero]

theorem low_closure {z : ℂ} (hz : z ∈ lowBox) : z ∈ closure (box J 0 1) := by
  have h1 : box J 0 1 = J ×ℂ Ioo 0 1 := by
    ext w
    rw [Complex.mem_reProdIm]
    rfl
  rw [h1, Complex.closure_reProdIm]
  exact ⟨subset_closure hz.1, by
    rw [closure_Ioo (by norm_num)]
    exact ⟨hz.2.1, hz.2.2.le⟩⟩

theorem thT_norm (h : Rail P) (h' : Rail P') {z : ℂ} (hz : z ∈ lowBox) :
    ‖thT P P' z‖ ≤ 2 * CT := by
  have h1 : ContinuousWithinAt (fun w => ‖thT P P' w‖) (box J 0 1) z :=
    ((thT_cont h h' z hz).mono box_low).norm
  have := mem_closure_iff_nhdsWithin_neBot.1 (low_closure hz)
  refine le_of_tendsto h1.tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [thT_box h h' hw]
  exact th_norm h h' (box_wide (turn_box hw))

/-- **Smallness up to the rails.** -/
theorem th_small (h : Rail P) (h' : Rail P') {ε η : ℝ} (hη : η ≤ 1 / 2) (hηε : 2 * CT * 3 * η ≤ ε)
    (hin : ∀ z : ℂ, |z.re| ≤ 18 / 5 → z.im ∈ Icc η (1 - η) →
      |(mv P (P z) - mv P' (P' z)).im| ≤ ε) {z : ℂ} (hz : z ∈ box J 0 1) (hx : |z.re| ≤ 18 / 5) :
    |(mv P (P z) - mv P' (P' z)).im| ≤ ε := by
  have hC := CT_pos
  by_cases h1 : z.im < η
  · rw [← th_box h h' hz]
    refine (im_small ((th_diff h h').continuousOn.mono fun w hw => ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩)
      ((th_diff h h').mono box_wide) (th_real h h')
      (fun w hw => th_norm h h' ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩) hx hz.2.1.le
      (by linarith)).trans (le_trans ?_ hηε)
    gcongr
  · by_cases h2 : 1 - η < z.im
    · have h3 := im_small (z := turn z) (thT_cont h h') (thT_diff h h') (thT_real h h')
        (fun w hw => thT_norm h h' hw) (by rwa [turn_re, abs_neg]) (turn_box hz).2.1.le
        (by rw [turn_im]; linarith)
      rw [thT, turn_turn] at h3
      refine h3.trans (le_trans ?_ hηε)
      rw [turn_im]
      gcongr
      linarith
    · exact hin z hx ⟨not_lt.1 h1, not_lt.1 h2⟩

/-- **The derivatives are close up to the rails.** -/
theorem th_deriv (h : Rail P) (h' : Rail P') {ε : ℝ} (hε : 0 < ε)
    (hin : ∀ z ∈ box J 0 1, |z.re| < 18 / 5 → |(mv P (P z) - mv P' (P' z)).im| ≤ ε)
    {z : ℂ} (hz : z ∈ box J 0 1) (hx : |z.re| ≤ 7 / 2) :
    ‖deriv (fun w => mv P (P w) - mv P' (P' w)) z‖ ≤ 80 * ε := by
  -- a statement for both rails
  have key : ∀ f : ℂ → ℂ, ContinuousOn f lowBox → DifferentiableOn ℂ f (box J 0 1) → Real0 f →
      (∀ w ∈ box J 0 1, |w.re| < 18 / 5 → |(f w).im| ≤ ε) → ∀ w ∈ box J 0 1, |w.re| ≤ 7 / 2 →
      w.im ≤ 1 / 2 → ‖deriv f w‖ ≤ 80 * ε := fun f hc hd hr hb w hw hwx hwy => by
    have hsub : ball w (1 / 10) ⊆ box J (-1) 1 ∩ {v | |v.re| < 18 / 5} := fun v hv => by
      rw [mem_ball, dist_eq_norm] at hv
      have e1 := (Complex.abs_re_le_norm (v - w)).trans_lt hv
      have e2 := (Complex.abs_im_le_norm (v - w)).trans_lt hv
      rw [Complex.sub_re, abs_lt] at e1
      rw [Complex.sub_im, abs_lt] at e2
      rw [abs_le] at hwx
      refine ⟨⟨⟨by linarith [e1.1, hwx.1], by linarith [e1.2, hwx.2]⟩, by linarith [e2.1, hw.2.1],
        by linarith [e2.2]⟩, ?_⟩
      show |v.re| < _
      rw [abs_lt]
      exact ⟨by linarith [e1.1, hwx.1], by linarith [e1.2, hwx.2]⟩
    have h1 := der_small (f := rf f) (z := w) (by norm_num : (0 : ℝ) < 1 / 10) hε
      ((rf_diff hc hd hr).mono fun v hv => (hsub hv).1) fun v hv =>
        rf_im (a := 18 / 5) (fun u hu hu' => by
          rcases eq_or_lt_of_le hu.2.1 with h0 | h0
          · rw [hr u hu.1 h0.symm, abs_zero]
            exact hε.le
          · exact hb u ⟨hu.1, h0, hu.2.2⟩ hu') v (hsub hv).1 (hsub hv).2
    have h2 : rf f =ᶠ[𝓝 w] f := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw.2.1] with v hv
      exact rf_up (le_of_lt hv)
    rw [h2.deriv_eq] at h1
    refine h1.trans_eq ?_
    ring
  have hO := isOpen_box isOpen_J 0 1
  rcases le_or_gt z.im (1 / 2) with hy | hy
  · have h1 := key (th P P')
      ((th_diff h h').continuousOn.mono fun w hw => ⟨hw.1, by linarith [hw.2.1], hw.2.2⟩)
      ((th_diff h h').mono box_wide) (th_real h h')
      (fun w hw hwx => by rw [th_box h h' hw]; exact hin w hw hwx) z hz hx hy
    have h2 : th P P' =ᶠ[𝓝 z] fun w => mv P (P w) - mv P' (P' w) :=
      Filter.mem_of_superset (hO.mem_nhds hz) fun w hw => th_box h h' hw
    rwa [h2.deriv_eq] at h1
  · have h1 := key (thT P P') (thT_cont h h') (thT_diff h h') (thT_real h h')
      (fun w hw hwx => hin (turn w) (turn_box hw) (by rwa [turn_re, abs_neg])) (turn z)
      (turn_box hz) (by rwa [turn_re, abs_neg]) (by rw [turn_im]; linarith)
    have h2 : (fun w => mv P (P w) - mv P' (P' w)) = fun w => thT P P' (Complex.I - w) := by
      funext w
      rw [thT, show Complex.I - w = turn w from rfl, turn_turn]
    rw [h2, deriv_comp_const_sub, norm_neg]
    exact h1

end IGBlueprint.Lib.N11_1FinRail
