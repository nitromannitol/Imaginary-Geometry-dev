import IGBlueprint.Lib.N72_5FinSec

/-!
# Node 72.5: the secants of a curve which runs to the pole

`pole_sec`: a simple curve of the closed half-plane which ends at the pole (and does not start at the origin) has secants which are normalised at the pole.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N72_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2FinLaw (br ar0 ar0_argOf br_far br_zero br_time br_argOf vl cl_iff cl_of_pt)

/-- Secants of an injective path. (ADAPTED COPY of the first part of `N27_4Fin.exists_secants`.) -/
theorem raw_sec {v : ℝ → ℂ} (hc : ContinuousOn v (Ico 0 1)) (hi : InjOn v (Ico 0 1)) : ∃ a : ℝ → ℝ → ℝ, liftedSecants (Ico 0 1) v a := by
  set D : Set (ℝ × ℝ) := {p | p.1 < p.2} ∩ Prod.snd ⁻¹' Ioo 0 1 with hD
  have hDo : IsOpen D := (isOpen_lt continuous_fst continuous_snd).inter (isOpen_Ioo.preimage continuous_snd)
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have h2 := (convex_Ioo (0 : ℝ) 1) hx.2 hy.2 ha hb hab
    refine ⟨?_, h2⟩
    have hx1 : x.1 < x.2 := hx.1
    have hy1 : y.1 < y.2 := hy.1
    change a * x.1 + b * y.1 < a * x.2 + b * y.2
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : b = 1 := by linarith
      subst hb'; rw [← h]; linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx1 h) (mul_le_mul_of_nonneg_left hy1.le hb)
  have hr : ∀ p ∈ D, max p.1 0 ∈ Ico (0 : ℝ) 1 ∧ p.2 ∈ Ico (0 : ℝ) 1 ∧ max p.1 0 < p.2 := fun p hp =>
    ⟨⟨le_max_right _ _, max_lt (lt_trans hp.1 hp.2.2) one_pos⟩, ⟨hp.2.1.le, hp.2.2⟩, max_lt hp.1 hp.2.1⟩
  obtain ⟨L, hL, hLe⟩ := N27_1Fin.exists_lift (B := fun p => v p.2 - v (max p.1 0)) hDo hDc ⟨(0, 1 / 2), by constructor <;> norm_num⟩
    (((hc.comp continuousOn_snd fun p hp => (hr p hp).2.1)).sub (hc.comp (by fun_prop) fun p hp => (hr p hp).1))
    (fun p hp => sub_ne_zero.2 fun he => (hr p hp).2.2.ne (hi (hr p hp).1 (hr p hp).2.1 he.symm))
  have hsub : secantDomain (Ico 0 1) ⊆ D := fun p hp => ⟨hp.2.2, lt_of_le_of_lt hp.1.1 hp.2.2, hp.2.1.2⟩
  refine ⟨fun s t => (L (s, t)).im, Complex.continuous_im.comp_continuousOn (hL.mono hsub), fun p hp => ?_⟩
  have := N27_1Fin.argOf_im (hLe p (hsub hp))
  rwa [max_eq_left hp.1.1] at this

/-- Far away, not far below a line, the argument is almost in `[0, π]`. -/
theorem far_ar0 (C : ℝ) : ∀ᶠ w in cobounded ℂ, -C ≤ w.im → -Complex.I * w ∈ Complex.slitPlane ∧ ar0 w ∈ Ioo (-(1 / 4)) (π + 1 / 4) := by
  have hs : 0 < Real.sin (1 / 4) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop (|C| / Real.sin (1 / 4))] with w hw him
  have hw' : |C| < ‖w‖ * Real.sin (1 / 4) := (div_lt_iff₀ hs).1 hw
  set u := -Complex.I * w with hu
  have hnu : ‖u‖ = ‖w‖ := by rw [hu]; simp
  have hre : u.re = w.im := by rw [hu]; simp
  have hpi := Real.pi_gt_three
  have h1 : |u.arg| < π / 2 + 1 / 4 := by
    by_contra hn
    rw [not_lt] at hn
    have h2 : Real.cos |u.arg| ≤ Real.cos (π / 2 + 1 / 4) := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Complex.abs_arg_le_pi u) hn
    rw [Real.cos_abs, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub] at h2
    have h3 : ‖u‖ * Real.cos u.arg = u.re := Complex.norm_mul_cos_arg u
    have h4 : u.re ≤ -(‖w‖ * Real.sin (1 / 4)) := by
      rw [← h3, hnu]; nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_left h2 (norm_nonneg w)]
    rw [hre] at h4
    linarith [le_abs_self C]
  have h5 := abs_lt.1 h1
  constructor
  · refine Complex.mem_slitPlane_iff_arg.2 ⟨fun e => by rw [e] at h5; linarith [h5.2], fun e => ?_⟩
    rw [← hnu, e, norm_zero, zero_mul] at hw'
    exact (abs_nonneg C).not_gt hw'
  · unfold ar0
    rw [Complex.log_im]
    constructor <;> linarith [h5.1, h5.2]

/-- **Secants normalised at infinity.** -/
theorem inf_sec {W : ℝ → ℂ} (hc : ContinuousOn W (Ico 0 1)) (hi : InjOn W (Ico 0 1)) (hup : ∀ r ∈ Ico (0 : ℝ) 1, 0 ≤ (W r).im)
    (hinf : Tendsto W (𝓝[<] (1 : ℝ)) (cobounded ℂ)) :
    ∃ α, liftedSecants (Ico 0 1) W α ∧ ∀ s ∈ Ico (0 : ℝ) 1, ∀ᶠ t in 𝓝[<] (1 : ℝ), α s t ∈ Ioo (-(π/2)) (3*π/2) := by
  obtain ⟨a, ha⟩ := raw_sec hc hi
  have h01 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hsh : Tendsto (fun t => W t - W 0) (𝓝[<] (1 : ℝ)) (cobounded ℂ) := by
    have := (tendsto_norm_cobounded_atTop (E := ℂ)).comp hinf
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono (fun t => norm_sub_norm_le (W t) (W 0)) ?_)
    exact tendsto_atTop_add_const_right _ _ this
  have hlow : ∀ t ∈ Ico (0 : ℝ) 1, -(W 0).im ≤ (W t - W 0).im := fun t ht => by rw [Complex.sub_im]; linarith [hup t ht]
  obtain ⟨t₁, ht₁, hev⟩ : ∃ t₁ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo t₁ 1, -Complex.I * (W t - W 0) ∈ Complex.slitPlane ∧ ar0 (W t - W 0) ∈ Ioo (-(1 / 4)) (π + 1 / 4) := by
    have h1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ (-Complex.I * (W t - W 0) ∈ Complex.slitPlane ∧ ar0 (W t - W 0) ∈ Ioo (-(1 / 4)) (π + 1 / 4)) := by
      filter_upwards [hsh.eventually (far_ar0 (W 0).im), Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with t h2 h3
      exact ⟨h3, h2 (hlow t ⟨h3.1.le, h3.2⟩)⟩
    obtain ⟨c, hc1, hc2⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 h1
    have hc3 : c < 1 := hc1
    exact ⟨max c (1 / 2), ⟨lt_max_of_lt_right (by norm_num), max_lt hc3 (by norm_num)⟩, fun t ht => (hc2 ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩).2⟩
  -- the constant at the start
  have hdom0 : ∀ t ∈ Ioo t₁ 1, ((0 : ℝ), t) ∈ secantDomain (Ico (0 : ℝ) 1) := fun t ht => ⟨h01, ⟨(ht₁.1.trans ht.1).le, ht.2⟩, ht₁.1.trans ht.1⟩
  have hc0 : ContinuousOn (fun t => a 0 t - ar0 (W t - W 0)) (Ioo t₁ 1) := by
    refine (ha.1.comp (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) hdom0).sub fun t ht => ?_
    have h1 : ContinuousWithinAt (fun t => -Complex.I * (W t - W 0)) (Ioo t₁ 1) t :=
      continuousWithinAt_const.mul (((hc t ⟨(ht₁.1.trans ht.1).le, ht.2⟩).mono fun u hu => ⟨(ht₁.1.trans hu.1).le, hu.2⟩).sub continuousWithinAt_const)
    unfold ar0
    exact (Complex.continuous_im.continuousAt.comp_continuousWithinAt (h1.clog (hev t ht).1)).add continuousWithinAt_const
  have hne : ∀ t ∈ Ioo t₁ 1, W t - W 0 ≠ 0 := fun t ht => (ha.2 _ (hdom0 t ht)).1
  obtain ⟨tm, htm⟩ := exists_between ht₁.2
  obtain ⟨n, hn⟩ := N27_1Fin.argOf_diff (ha.2 _ (hdom0 tm htm)) (ar0_argOf (hne tm htm))
  have hstart : ∀ t ∈ Ioo t₁ 1, a 0 t = ar0 (W t - W 0) + n * fullTurn := fun t ht => by
    have := N29_1.connected_turn_constant isPreconnected_Ioo hc0 (fun y hy => N27_1Fin.argOf_diff (ha.2 _ (hdom0 y hy)) (ar0_argOf (hne y hy))) ht htm
    simp only at this hn
    linarith
  -- all times
  have hall : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ioo t₁ 1, s < t → a s t = br W s (W t) + n * fullTurn := fun s hs t ht hst => by
    have hseg : ContinuousOn W (Icc 0 s) := hc.mono fun r hr => ⟨hr.1, hr.2.trans_lt hs.2⟩
    have htI : t ∈ Ico (0 : ℝ) 1 := ⟨(ht₁.1.trans ht.1).le, ht.2⟩
    have hnW : ∀ r ∈ Icc 0 s, W r ≠ W t := fun r hr e => (hr.2.trans_lt hst).ne (hi ⟨hr.1, hr.2.trans_lt hs.2⟩ htI e)
    have hp : ∀ r ∈ Icc 0 s, (r, t) ∈ secantDomain (Ico (0 : ℝ) 1) := fun r hr => ⟨⟨hr.1, hr.2.trans_lt hs.2⟩, htI, hr.2.trans_lt hst⟩
    refine N27_1Fin.lift_unique (X := ℝ) (S := Icc 0 s) (a := fun r => a r t) (b := fun r => br W r (W t) + n * fullTurn) (w := fun r => W t - W r)
      isPreconnected_Icc (ha.1.comp (f := fun r : ℝ => (r, t)) (by fun_prop) hp) ((br_time hs.1 hseg hnW).add continuousOn_const) (fun r hr => ha.2 _ (hp r hr))
      (fun r hr => (N29_1.argOf_add_int_mul n).2 (br_argOf hr.1 (hseg.mono (Icc_subset_Icc le_rfl hr.2)) fun q hq => hnW q ⟨hq.1, hq.2.trans hr.2⟩))
      (x₀ := 0) ⟨le_rfl, hs.1⟩ ?_ s ⟨hs.1, le_rfl⟩
    show a 0 t = br W 0 (W t) + _
    rw [br_zero]; exact hstart t ht
  refine ⟨fun s t => a s t - n * fullTurn, ⟨ha.1.sub continuousOn_const, fun q hq => ?_⟩, fun s hs => ?_⟩
  · have h1 := (N29_1.argOf_add_int_mul (x := a q.1 q.2) (z := W q.2 - W q.1) (-n)).2 (ha.2 q hq)
    have e : a q.1 q.2 - n * fullTurn = a q.1 q.2 + ((-n : ℤ) : ℝ) * fullTurn := by push_cast; ring
    show ArgOf (a q.1 q.2 - n * fullTurn) _
    rw [e]; exact h1
  · filter_upwards [hinf.eventually (br_far hs.1 (hc.mono fun r (hr : r ∈ Icc 0 s) => ⟨hr.1, hr.2.trans_lt hs.2⟩) (show (0 : ℝ) < 1 / 4 by norm_num)),
      Ioo_mem_nhdsLT (max_lt hs.2 ht₁.2)] with t h5 h6
    have ht : t ∈ Ioo t₁ 1 := ⟨(le_max_right _ _).trans_lt h6.1, h6.2⟩
    show a s t - n * fullTurn ∈ _
    rw [hall s hs t ht ((le_max_left _ _).trans_lt h6.1), add_sub_cancel_right]
    have h7 := (hev t ht).2
    have h8 := abs_lt.1 h5
    have hp := Real.pi_gt_three
    constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]

/-- **The secants of a curve which runs to the pole.** -/
theorem pole_sec {B : Curve} (hs : B.Simple) (hh : B.trace ⊆ closure half) (h1 : B.finish = pole) (h0 : B.start ≠ pt 0) : ∃ α, SecantLift B α := by
  have hrun := N17_2Window.continuous_run B
  have hnp : ∀ r ∈ Ico (0 : ℝ) 1, B.run r ≠ pole := fun r hr e => hr.2.ne (hs ⟨hr.1, hr.2.le⟩ ⟨zero_le_one, le_rfl⟩ (e.trans h1.symm))
  have hpt : ∀ r ∈ Ico (0 : ℝ) 1, pt (vl B r) = B.run r := fun r hr => N47_2Fin.Wal.pt_value' (hnp r hr)
  have hc : ContinuousOn (vl B) (Ico 0 1) :=
    (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.isInducing.continuousOn_iff.2 (hrun.continuousOn.congr fun r hr => hpt r hr)
  have hinf : Tendsto (vl B) (𝓝[<] (1 : ℝ)) (cobounded ℂ) := by
    have h2 : Tendsto B.run (𝓝[<] (1 : ℝ)) (𝓝 pole) := by
      have : Tendsto B.run (𝓝 1) (𝓝 (B.run 1)) := hrun.tendsto 1
      rw [show B.run 1 = pole from h1] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun r => pt (vl B r)) (𝓝[<] (1 : ℝ)) (𝓝 pole) := h2.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr using (hpt r ⟨hr.1.le, hr.2⟩).symm)
    rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h3
  obtain ⟨α, h5, h6⟩ := inf_sec hc (fun r hr t ht e => hs ⟨hr.1, hr.2.le⟩ ⟨ht.1, ht.2.le⟩ (by rw [← hpt r hr, ← hpt t ht, e]))
    (fun r hr => cl_iff.1 (cl_of_pt (by rw [hpt r hr]; exact hh ⟨r, ⟨hr.1, hr.2.le⟩, rfl⟩))) hinf
  exact ⟨α, h5, fun h => absurd h h0, fun _ => h6⟩

end IGBlueprint.Lib.N72_5Fin
