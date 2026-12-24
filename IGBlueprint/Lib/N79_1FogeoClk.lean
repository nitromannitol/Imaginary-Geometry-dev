import IGBlueprint.Lib.N79_1FogeoBgn
import IGBlueprint.Lib.N29_7FinStep

/-!
# `GeoStep` of 79.1, part 7: the clock and the curve in the disc

`tm e b`: the clock, which starts at the last closing time of the stub, or at `-∞` when the stub is simple. `cu e F b v`: the second line in the disc, turned so
that it starts at `cis v`. Here: its continuity, its limits, and the times at which it touches nothing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N79_1Fogeo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N54_2Fin
open IGBlueprint.Lib.N79_1RulOrd (Straight exists_global)

variable {e : PlaneRay} {a b : ℝ → ℂ} {F : Flattening}

/-! ### Free times -/

theorem Mid.nbb (h : Mid a b) {j : ℤ} (hj : j ≠ 0) {s t : ℝ} (hst : s < t) : ¬ b '' Icc s t ⊆ range (deck j ∘ b) := by
  intro hs
  rcases lt_or_gt_of_ne hj with h1 | h1
  · refine h.na 0 hst ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu⟩ := hs ⟨w, hw, rfl⟩
    have h2 : Below (deck j ∘ b) a := (h.bj (show j ≤ -1 by omega)).trans (by
      have := Mid.shift h.lb (h.da 1) h.hi (-1)
      have e : deck (-1) ∘ deck 1 ∘ a = a := funext fun x => by simp only [Function.comp_apply]; rw [deck_two]; simp [deck]
      rwa [e] at this)
    obtain ⟨v, hv⟩ := middle_real (h.db j) h.la h.lb h2 h.lo hu
    exact ⟨v, by rw [Function.comp_apply, deck0, hv]; exact hu⟩
  · refine h.na 1 hst ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu⟩ := hs ⟨w, hw, rfl⟩
    exact middle_real h.lb (h.da 1) (h.db j) h.hi ((Mid.shift h.la h.lb h.lo 1).trans (h.bj (show 1 ≤ j by omega))) hu.symm

/-- The time `r` is free: `b r` is on no other sheet. -/
def Free (a b : ℝ → ℂ) (r : ℝ) : Prop := (∀ j : ℤ, b r ∉ range (deck j ∘ a)) ∧ ∀ j : ℤ, j ≠ 0 → b r ∉ range (deck j ∘ b)

theorem Mid.free_dense (h : Mid a b) {x y : ℝ} (hxy : x < y) : ∃ r ∈ Ioo x y, Free a b r := by
  have hd : ∀ {g : ℝ → ℂ}, ProperLine g → (∀ s t, s < t → ¬ b '' Icc s t ⊆ range g) → IsOpen {r | b r ∉ range g} ∧ Dense {r | b r ∉ range g} := by
    intro g hg hn
    refine ⟨(range_closed hg).isOpen_compl.preimage h.lb.cont, dense_iff_exists_between.2 fun s t hst => ?_⟩
    by_contra hc
    push Not at hc
    refine hn ((2 * s + t) / 3) ((s + 2 * t) / 3) (by linarith) ?_
    rintro _ ⟨w, hw, rfl⟩
    by_contra h1
    exact hc w h1 (by linarith [hw.1]) |>.not_gt (by linarith [hw.2])
  have h1 : ∀ j : ℤ, IsOpen ({r | b r ∉ range (deck j ∘ a)} ∩ {r | j ≠ 0 → b r ∉ range (deck j ∘ b)}) ∧
      Dense ({r | b r ∉ range (deck j ∘ a)} ∩ {r | j ≠ 0 → b r ∉ range (deck j ∘ b)}) := fun j => by
    obtain ⟨a1, a2⟩ := hd (h.da j) fun s t hst => h.na j hst
    by_cases hj : j = 0
    · have : {r | j ≠ 0 → b r ∉ range (deck j ∘ b)} = univ := eq_univ_of_forall fun r h' => absurd hj h'
      rw [this, inter_univ]; exact ⟨a1, a2⟩
    · obtain ⟨b1, b2⟩ := hd (h.db j) fun s t hst => h.nbb hj hst
      have : {r | j ≠ 0 → b r ∉ range (deck j ∘ b)} = {r | b r ∉ range (deck j ∘ b)} := by ext r; exact ⟨fun h' => h' hj, fun h' _ => h'⟩
      rw [this]; exact ⟨a1.inter b1, a2.inter_of_isOpen_left b2 a1⟩
  obtain ⟨r, hr, h2, h3⟩ := (dense_iff_exists_between.1 (dense_iInter_of_isOpen (fun j => (h1 j).1) fun j => (h1 j).2)) _ _ hxy
  rw [mem_iInter] at hr
  exact ⟨r, ⟨h2, h3⟩, fun j => (hr j).1, fun j => (hr j).2⟩

/-! ### The clock -/

theorem closing_closed (h : Mid a b) : IsClosed {r | Closing a b r} := by
  have h1 := ((sheets_closed h.la {0} (isClosed_Iic (a := (1 : ℝ)))).inter (sheets_closed h.la {1} (isClosed_Iic (a := (1 : ℝ))))).preimage h.lb.cont
  convert h1 using 1
  ext r
  constructor
  · rintro ⟨s, hs, s', hs', e1, e2⟩
    exact ⟨⟨0, rfl, s, hs, by rw [deck0]; exact e1⟩, 1, rfl, s', hs', e2⟩
  · rintro ⟨⟨_, rfl, s, hs, e1⟩, _, rfl, s', hs', e2⟩
    exact ⟨s, hs, s', hs', by rwa [deck0] at e1, e2⟩

theorem closing_bdd (h : Mid a b) : BddAbove {r | Closing a b r} := by
  obtain ⟨R, hR⟩ := eventually_atBot.1 (h.la.lo.eventually (eventually_le_atBot 0))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := R) (b := 1)).bddAbove_image (Complex.continuous_re.comp h.la.cont).continuousOn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.lb.hi.eventually (eventually_gt_atTop (max M 0)))
  refine ⟨N, fun r hr => ?_⟩
  obtain ⟨s, hs, -, -, e1, -⟩ := hr
  by_contra h1
  have h2 : max M 0 < (b r).re := hN r (not_le.1 h1).le
  rw [← e1] at h2
  rcases le_total s R with h3 | h3
  · exact absurd ((hR s h3).trans (le_max_right M 0)) (not_le.2 h2)
  · exact absurd ((hM ⟨s, ⟨h3, hs⟩, rfl⟩).trans (le_max_left M 0)) (not_le.2 h2)

open Classical in
/-- The clock of the second line. -/
def tm (a b : ℝ → ℂ) (t : ℝ) : ℝ := if ∃ r, Closing a b r then sSup {r | Closing a b r} + t else Real.log t

theorem tm_dich (h : Mid a b) : (∃ x, Closing a b x ∧ (∀ r > x, ¬ Closing a b r) ∧ tm a b = fun t => x + t) ∨
    ((∀ r, ¬ Closing a b r) ∧ tm a b = Real.log) := by
  by_cases h1 : ∃ r, Closing a b r
  · left
    have h2 := (closing_closed h).isGreatest_csSup h1 (closing_bdd h)
    exact ⟨_, h2.1, fun r hr hc => absurd (h2.2 hc) (not_le.2 hr), funext fun t => by unfold tm; rw [ite_eq_left h1]⟩
  · right
    exact ⟨not_exists.1 h1, funext fun t => by unfold tm; rw [ite_eq_right h1]⟩

theorem tm_after (h : Mid e.tipLog b) {t : ℝ} (ht : 0 < t) : tm e.tipLog b t ∈ After e b := by
  intro r hr
  rcases tm_dich h with ⟨x, -, h1, h2⟩ | ⟨h1, -⟩
  · rw [h2] at hr; exact h1 r (by have : x + t ≤ r := hr; show x < r; linarith)
  · exact h1 r

theorem tm_cont (h : Mid a b) : ContinuousOn (tm a b) (Ioi 0) := by
  rcases tm_dich h with ⟨x, -, -, h2⟩ | ⟨-, h2⟩
  · rw [h2]; fun_prop
  · rw [h2]; exact Real.continuousOn_log.mono fun t ht => (show (0 : ℝ) < t from ht).ne'

theorem tm_mono (h : Mid a b) : StrictMonoOn (tm a b) (Ioi 0) := by
  rcases tm_dich h with ⟨x, -, -, h2⟩ | ⟨-, h2⟩
  · rw [h2]; exact fun s _ t _ hst => by show x + s < x + t; linarith
  · rw [h2]; exact Real.strictMonoOn_log

theorem tm_top (h : Mid a b) : Tendsto (tm a b) atTop atTop := by
  rcases tm_dich h with ⟨x, -, -, h2⟩ | ⟨-, h2⟩
  · rw [h2]; exact tendsto_atTop_add_const_left _ _ tendsto_id
  · rw [h2]; exact Real.tendsto_log_atTop

/-- Free times of the clock. -/
theorem tm_free (h : Mid a b) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : ∃ t ∈ Ioo x y, Free a b (tm a b t) := by
  have h1 : 0 < (x + y) / 2 := by linarith
  have h2 : (x + y) / 2 < y := by linarith
  obtain ⟨r, hr, hf⟩ := h.free_dense (tm_mono h h1 (h1.trans h2) h2)
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc h2.le ((tm_cont h).mono fun t ht => h1.trans_le ht.1) (Ioo_subset_Icc_self hr)
  refine ⟨t, ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 fun he => ?_⟩, hf⟩
  rw [he] at hr; exact lt_irrefl _ hr.2

/-! ### The curve -/

/-- The second line in the disc. -/
def cu (e : PlaneRay) (F : Flattening) (b : ℝ → ℂ) (v t : ℝ) : ℂ :=
  cis (v - e.v 1) * if t ≤ 0 then cis (e.v 1) else cexp (I * cov e F b (tm e.tipLog b t))

theorem cu_pos (F : Flattening) (v : ℝ) {t : ℝ} (ht : 0 < t) : cu e F b v t = cis (v - e.v 1) * cexp (I * cov e F b (tm e.tipLog b t)) := by
  unfold cu; rw [ite_eq_right (not_le.2 ht)]

theorem cu_zero (F : Flattening) (v : ℝ) : cu e F b v 0 = cis v := by
  unfold cu; rw [ite_eq_left le_rfl, ← N29_6Fin.cis_add, sub_add_cancel]

theorem norm_cis' (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem norm_exp_I (y : ℂ) : ‖cexp (I * y)‖ = Real.exp (-y.im) := by rw [Complex.norm_exp]; simp

variable (he : Fine e) (h : Mid e.tipLog b) (hF : Straight F b)
include he h hF

omit he h hF in
theorem cu_norm {t : ℝ} (ht : 0 < t) (v : ℝ) : ‖cu e F b v t‖ = Real.exp (-(cov e F b (tm e.tipLog b t)).im) := by
  rw [cu_pos F v ht, norm_mul, norm_cis', one_mul, norm_exp_I]

theorem cu_mem (v : ℝ) {t : ℝ} (ht : 0 ≤ t) : ‖cu e F b v t‖ ≤ 1 ∧ cu e F b v t ≠ 0 := by
  rcases ht.lt_or_eq with h1 | h1
  · refine ⟨?_, by rw [cu_pos F v h1]; exact mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)⟩
    rw [cu_norm h1, Real.exp_le_one_iff]
    linarith [(cov_spec he h hF (tm_after h h1)).1.1]
  · rw [← h1, cu_zero, norm_cis']; exact ⟨le_rfl, Complex.exp_ne_zero _⟩

theorem cov_tm_cont : ContinuousOn (fun t => cov e F b (tm e.tipLog b t)) (Ioi 0) := by
  intro t ht
  have ht : 0 < t := ht
  have h1 : Icc (t / 2) (t + 1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  refine ContinuousAt.continuousWithinAt (ContinuousOn.continuousAt ?_ h1)
  refine (cov_cont he h hF (tm_after h (half_pos ht)) (tm e.tipLog b (t + 1))).comp ((tm_cont h).mono fun s hs => (half_pos ht).trans_le hs.1) fun s hs => ?_
  have h2 : 0 < s := (half_pos ht).trans_le hs.1
  exact ⟨(tm_mono h).monotoneOn (half_pos ht) h2 hs.1, (tm_mono h).monotoneOn h2 (show (0 : ℝ) < t + 1 by linarith) hs.2⟩

theorem cu_cont (hX : e.X 1 ∈ Ioo 0 (2 * π)) (v : ℝ) : ContinuousOn (cu e F b v) (Ici 0) := by
  have hpos : ∀ t, 0 < t → ContinuousAt (cu e F b v) t := fun t ht => by
    have h1 : ContinuousAt (fun t => cis (v - e.v 1) * cexp (I * cov e F b (tm e.tipLog b t))) t :=
      continuousAt_const.mul (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul ((cov_tm_cont he h hF).continuousAt (Ioi_mem_nhds ht))))
    exact h1.congr (by filter_upwards [Ioi_mem_nhds ht] with s hs using (cu_pos F v hs).symm)
  intro t ht
  rcases (show (0 : ℝ) ≤ t from ht).lt_or_eq with h1 | h1
  · exact (hpos t h1).continuousWithinAt
  subst h1
  rw [← Ioi_insert, continuousWithinAt_insert_self]
  have hL : ∀ᶠ r in map (tm e.tipLog b) (𝓝[>] 0), r ∈ After e b := by
    rw [eventually_map]; filter_upwards [self_mem_nhdsWithin] with s hs using tm_after h hs
  have h2 := start_lim he h hF hX hL (by
    rcases tm_dich h with ⟨x, a1, -, a3⟩ | ⟨-, a3⟩
    · refine Or.inr ⟨x, a1, ?_⟩
      rw [a3]
      have : Tendsto (fun t : ℝ => x + t) (𝓝[>] 0) (𝓝 x) := by
        have h4 : Continuous fun t : ℝ => x + t := by fun_prop
        have := (h4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [add_zero] at this
      exact this
    · left
      rw [a3]
      have hb0 : Tendsto (fun r => cexp (b r)) atBot (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp only [Complex.norm_exp]
        exact Real.tendsto_exp_atBot.comp h.lb.lo
      exact hb0.mono_left Real.tendsto_log_nhdsGT_zero)
  rw [tendsto_map'_iff] at h2
  have h3 := h2.const_mul (cis (v - e.v 1))
  rw [← N29_6Fin.cis_add, sub_add_cancel] at h3
  show Tendsto _ _ (𝓝 (cu e F b v 0))
  rw [cu_zero]
  exact h3.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (cu_pos F v hs).symm)

theorem cu_lim (v : ℝ) : Tendsto (cu e F b v) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := re_Psi_le he.gen 1
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun t => (cov e F b (tm e.tipLog b t)).im) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-M) (h.lb.hi.comp (tm_top h)))
    filter_upwards [eventually_gt_atTop 0] with t ht
    obtain ⟨a1, a2⟩ := cov_spec he h hF (tm_after h ht)
    have := hM _ a1
    rw [a2] at this
    show (b (tm e.tipLog b t)).re + -M ≤ _
    linarith
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht using (cu_norm ht v).symm

/-- Equal points of the curve and of the cover. -/
theorem same_point {v t : ℝ} (ht : 0 < t) {y : ℂ} (hy : cis (v - e.v 1) * cexp (I * y) = cu e F b v t) :
    ∃ k : ℤ, Psi e 1 y = deck k (b (tm e.tipLog b t)) := by
  rw [cu_pos F v ht] at hy
  obtain ⟨k, hk⟩ := exp_eq_period (mul_left_cancel₀ (show cis (v - e.v 1) ≠ 0 from Complex.exp_ne_zero _) hy)
  refine ⟨-k, ?_⟩
  rw [hk, Psi_period, (cov_spec he h hF (tm_after h ht)).2]
  simp only [deck, fullTurn]; push_cast; ring

/-- At a free time the curve is inside the disc. -/
theorem free_in {r : ℝ} (hr : r ∈ After e b) (hf : Free e.tipLog b r) : cov e F b r ∈ H := by
  obtain ⟨a1, a2⟩ := cov_spec he h hF hr
  refine im_pos_of he.gen a1 ?_
  by_contra h1
  have h2 := im_zero_of he.gen a1 h1
  rw [← h2] at a1 a2
  have h3 := real_trace he.gen a1
  rw [a2] at h3
  obtain ⟨j, s, -, h4⟩ := sheet_of he h3
  exact hf.1 j ⟨s, h4⟩

end IGBlueprint.Lib.N79_1Fogeo
