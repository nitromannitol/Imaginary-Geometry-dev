import IGBlueprint.Lib.N44_1FinFilLin
import IGBlueprint.Lib.N15_1Back

/-!
# Node 44.1, FillStep: the curve on the unit interval

`walk`: the curve of `N44_1FinFilLin` with its two limits, carried to the unit interval and to the half-plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N44_1Fin

open IGBlueprint

variable {z : SeedList} {a : Side → ℕ → Curve}

/-- The curve `c` visits the seed `i` at the time `σ i`; these times are dense and have the order of the seeds. -/
structure Walk (z : SeedList) (a : Side → ℕ → Curve) (c : Curve) (σ : ℕ → ℝ) : Prop where
  time : ∀ i, σ i ∈ Ioo (0 : ℝ) 1
  lt : ∀ i j, before z a i j ↔ σ i < σ j
  dense : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → ∃ i, σ i ∈ Ioo s t
  val : ∀ i, c.run (σ i) = pt (z i)
  start : c.start = pt 0
  finish : c.finish = pole

/-- The clock from the unit interval to the line. -/
def clk (t : ℝ) : ℝ := Real.log t - Real.log (1 - t)

theorem clk_lt {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < 1) : clk s < clk t := by
  unfold clk
  have h1 := Real.log_lt_log hs hst
  have h2 := Real.log_lt_log (by linarith : 0 < 1 - t) (by linarith : 1 - t < 1 - s)
  linarith

theorem clk_surj (x : ℝ) : ∃ t ∈ Ioo (0 : ℝ) 1, clk t = x := by
  have h := Real.exp_pos x
  have h1 : 0 < 1 + Real.exp x := by positivity
  refine ⟨Real.exp x / (1 + Real.exp x), ⟨by positivity, by rw [div_lt_one h1]; linarith⟩, ?_⟩
  have h2 : 1 - Real.exp x / (1 + Real.exp x) = 1 / (1 + Real.exp x) := by field_simp; ring
  unfold clk
  rw [h2, Real.log_div h.ne' h1.ne', Real.log_div one_ne_zero h1.ne', Real.log_exp, Real.log_one]; ring

theorem clk_cont : ContinuousOn clk (Ioo 0 1) := by
  refine (Real.continuousOn_log.mono fun t ht => ne_of_gt ht.1).sub ?_
  exact Real.continuousOn_log.comp (by fun_prop) fun t ht => ne_of_gt (by linarith [ht.2])

theorem clk_bot : Tendsto clk (𝓝[>] 0) atBot := by
  have h1 : Tendsto (fun t : ℝ => -Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : ContinuousAt (fun t : ℝ => -Real.log (1 - t)) 0 :=
      ((Real.continuousAt_log (by norm_num)).comp (by fun_prop : ContinuousAt (fun t : ℝ => 1 - t) 0)).neg
    have h3 : Tendsto (fun t : ℝ => -Real.log (1 - t)) (𝓝 0) (𝓝 0) := by simpa using h2.tendsto
    exact h3.mono_left nhdsWithin_le_nhds
  exact (Real.tendsto_log_nhdsGT_zero.atBot_add h1).congr fun t => (sub_eq_add_neg _ _).symm

theorem clk_top : Tendsto clk (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : ContinuousAt (fun t : ℝ => 1 - t) 1 := by fun_prop
      have h3 : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 0) := by simpa using this.tendsto
      exact h3.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t < 1 := ht
      show 0 < 1 - t; linarith
  have h2 : ∀ t : ℝ, clk t = -clk (1 - t) := fun t => by unfold clk; rw [sub_sub_cancel]; ring
  exact (tendsto_neg_atBot_atTop.comp (clk_bot.comp h1)).congr fun t => (h2 t).symm

namespace Legs

variable (L : Legs z a) {τ : ℕ → ℝ} {η : ℝ → ℂ} (E : Line z a τ η)
include L E

theorem walk : ∃ c σ, Walk z a c σ := by
  set f : ℝ → ℂ := fun t => η (clk t)
  have hf : ContinuousOn f (Ioo 0 1) := E.cont.comp_continuousOn clk_cont
  have f0 : Tendsto f (𝓝[>] 0) (𝓝 (-1)) := (L.bot E).comp clk_bot
  have f1 : Tendsto f (𝓝[<] 1) (𝓝 1) := (L.top E).comp clk_top
  set h : ℝ → ℂ := extendFrom (Ioo 0 1) f
  have hh : ContinuousOn h (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo hf f0 f1
  have h0 : h 0 = -1 := eq_lim_at_left_extendFrom_Ioo one_pos f0
  have h1 : h 1 = 1 := eq_lim_at_right_extendFrom_Ioo one_pos f1
  have hin : ∀ t ∈ Ioo (0 : ℝ) 1, h t = η (clk t) := extendFrom_extends hf
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ closedBall (0 : ℂ) 1 := fun t ht => by
    rw [mem_closedBall_zero_iff]
    rcases ht.1.eq_or_lt with e | e
    · rw [← e, h0]; simp
    rcases ht.2.eq_or_lt with e' | e'
    · rw [e', h1]; simp
    · rw [hin t ⟨e, e'⟩]; exact L.line_ball E _
  let p : RawCurve := ⟨fun u => N5_3Fin.ofRound (h u), N5_3Fin.continuousOn_ofRound.comp_continuous
    (hh.comp_continuous continuous_subtype_val fun u => u.2) fun u => hn u u.2⟩
  have hp : ∀ u v : unitInterval, p u = p v → h u = h v := fun u v e => by
    have := congrArg N5_3Fin.toRound e
    simpa only [p, ContinuousMap.coe_mk, N5_3Fin.toRound_ofRound] using this
  have hL : 0 < Curve.clock p 1 := N6_3.clock_pos_of_ne (u := 1) (p := p) (fun e => by
    have := hp _ _ e
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, show ((0 : unitInterval) : ℝ) = 0 from rfl, h0, h1] at this
    norm_num at this)
  choose g hg hgτ using fun i => clk_surj (τ i)
  have gval : ∀ i, h (g i) = seed z i := fun i => by rw [hin _ (hg i), hgτ, E.val]
  have glt : ∀ i j, τ i < τ j ↔ g i < g j := fun i j => by
    rw [← hgτ i, ← hgτ j]
    constructor
    · intro h2
      by_contra h3
      rcases (not_lt.1 h3).eq_or_lt with h4 | h4
      · rw [h4] at h2; exact lt_irrefl _ h2
      · exact lt_asymm h2 (clk_lt (hg j).1 h4 (hg i).2)
    · exact fun h2 => clk_lt (hg i).1 h2 (hg j).2
  have gdense : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s < t → ∃ i, g i ∈ Ioo s t := by
    intro s hs t ht hst
    obtain ⟨u, hu, hu'⟩ := exists_between hst
    obtain ⟨v, hv, hv'⟩ := exists_between hu'
    have a1 : 0 < u := hs.1.trans_lt hu
    have a2 : v < 1 := hv'.trans_le ht.2
    obtain ⟨i, hi⟩ := E.dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (clk_lt a1 hv a2))
    refine ⟨i, ?_⟩
    rw [← hgτ i] at hi
    constructor
    · refine hu.trans (lt_of_not_ge fun h2 => ?_)
      rcases h2.eq_or_lt with h3 | h3
      · rw [h3] at hi; exact lt_irrefl _ hi.1
      · exact lt_asymm hi.1 (clk_lt (hg i).1 h3 (hv.trans a2))
    · refine lt_trans (lt_of_not_ge fun h2 => ?_) hv'
      rcases h2.eq_or_lt with h3 | h3
      · rw [← h3] at hi; exact lt_irrefl _ hi.2
      · exact lt_asymm hi.2 (clk_lt (a1.trans hv) h3 (hg i).2)
  let gI : ℕ → unitInterval := fun i => ⟨g i, Ioo_subset_Icc_self (hg i)⟩
  set Φ := N4_3Rep.Phi p
  have hmono : StrictMono Φ := fun u v huv => by
    obtain ⟨i, hi⟩ := gdense u u.2 v v.2 huv
    obtain ⟨j, hj⟩ := gdense (g i) (gI i).2 v v.2 hi.2
    have e1 : Φ u ≤ Φ (gI i) := N4_3Rep.Phi_mono p (show (u : ℝ) ≤ g i from hi.1.le)
    have e2 : (Φ (gI i) : ℝ) < Φ (gI j) := N15_1.Phi_lt_of hL (show g i ≤ g j from hj.1.le) fun e => by
      have := hp _ _ e
      rw [show ((gI i : unitInterval) : ℝ) = g i from rfl, show ((gI j : unitInterval) : ℝ) = g j from rfl, gval, gval] at this
      exact absurd (L.seed_inj this) fun e' => by rw [e'] at hj; exact lt_irrefl _ hj.1
    have e3 : Φ (gI j) ≤ Φ v := N4_3Rep.Phi_mono p (show g j ≤ (v : ℝ) from hj.2.le)
    exact (e1.trans_lt e2).trans_le e3
  have Φ0 : Φ 0 = 0 := N4_3Rep.Phi_zero p hL
  have Φ1 : Φ 1 = 1 := N4_3Rep.Phi_one p hL
  have run : ∀ u, (Curve.ofRaw p).run (Φ u) = N5_3Fin.ofRound (h u) := N15_1.run_ofRaw_Phi hL
  refine ⟨Curve.ofRaw p, fun i => Φ (gI i), fun i => ⟨?_, ?_⟩, fun i j => ?_, fun s hs t ht hst => ?_, fun i => ?_, ?_, ?_⟩
  · have := hmono (show (0 : unitInterval) < gI i from (hg i).1)
    rw [Φ0] at this; exact this
  · have := hmono (show gI i < (1 : unitInterval) from (hg i).2)
    rw [Φ1] at this; exact this
  · rw [E.lt, glt]
    exact (hmono.lt_iff_lt (a := gI i) (b := gI j)).symm
  · obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨s, hs⟩
    obtain ⟨v, hv⟩ := N4_3Rep.Phi_surj p hL ⟨t, ht⟩
    have hu : Φ u = ⟨s, hs⟩ := hu
    have hv : Φ v = ⟨t, ht⟩ := hv
    have huv : u < v := hmono.lt_iff_lt.1 (by rw [hu, hv]; exact hst)
    obtain ⟨i, hi⟩ := gdense u u.2 v v.2 huv
    refine ⟨i, ?_, ?_⟩
    · have : Φ u < Φ (gI i) := hmono hi.1
      rw [hu] at this; exact this
    · have : Φ (gI i) < Φ v := hmono hi.2
      rw [hv] at this; exact this
  · rw [run]
    show N5_3Fin.ofRound (h (g i)) = _
    rw [gval]
    exact N5_3Fin.ofRound_toRound (subset_closure (L.seed_half i))
  · rw [N4_3Rep.start_ofRaw]
    show N5_3Fin.ofRound (h 0) = _
    rw [h0, ← N5_3Fin.toRound_zero]
    exact N5_3Fin.ofRound_toRound (N17_2Far.pt_real_mem 0 |> frontier_subset_closure)
  · rw [N4_3Rep.finish_ofRaw]
    show N5_3Fin.ofRound (h 1) = _
    rw [h1, ← N5_3Fin.toRound_pole]
    exact N5_3Fin.ofRound_toRound N17_2Chart.pole_mem

end Legs

end IGBlueprint.Lib.N44_1Fin
