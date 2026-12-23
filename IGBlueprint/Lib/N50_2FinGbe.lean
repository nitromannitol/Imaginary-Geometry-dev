import IGBlueprint.Lib.N50_2FinGbd

/-!
# Node 50.2, `LaterStep` and `InnerStep`: the common disk

`Ctr W t g`: the chart `g` of a region which begins at a common point of the two walks `W s`, off the walks up to that point, and goes to infinity.
`Ctr.ground`: its secants have a lift which is at zero the argument along both walks. `real_lift_on`: `real_lift` for a map which is good near the edge.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 cl_iff isOpen_H convex_H)
open IGBlueprint.Lib.N59_2Fin (RH)

/-- The multiple of the period is constant near a real edge, for a map which is only good near the edge. -/
theorem real_lift_on {S : Set ℂ} (h1 : H ⊆ S) (h2 : S ⊆ closure H) {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ) (hc : ContinuousOn g (ball (x₀ : ℂ) δ ∩ closure H)) (hd : DifferentiableOn ℂ g H)
    (hi : InjOn g H) (hm : MapsTo g H H) (hr : ∀ x : ℝ, |x - x₀| < δ → (g x).im = 0) (hL : PairLift S g L) :
    ∃ (F : ℂ → ℂ) (r : ℝ) (n : ℤ), 0 < r ∧ r ≤ δ ∧ RH F x₀ r ∧ (∀ z ∈ ball (x₀ : ℂ) r, 0 ≤ z.im → F z = g z) ∧
      (∀ z ∈ ball (x₀ : ℂ) r, z.im < 0 → (F z).im < 0) ∧ (∀ z ∈ ball (x₀ : ℂ) r, 0 < (deriv F z).re) ∧
      (∀ z ∈ ball (x₀ : ℂ) r ∩ S, ∀ w ∈ ball (x₀ : ℂ) r ∩ S, z ≠ w →
        L z w = n * (2 * π) + Complex.arg (dslope F z w)) ∧
      ∀ z ∈ ball (x₀ : ℂ) r ∩ H, limUnder (𝓝[≠] z) (L z) = n * (2 * π) + Complex.arg (deriv F z) := by
  have hreal : ∀ z ∈ ball (x₀ : ℂ) δ, z.im = 0 → (g z).im = 0 := fun z hz h0 => by
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [e] at hz ⊢
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz
    exact hr _ hz
  obtain ⟨F, hF, hFu, hFl⟩ := N4_1.reflection_conj g x₀ δ hδ (hc.mono fun z hz => ⟨hz.1, cl_iff.2 hz.2⟩) (hd.mono fun z hz => hz.2) hreal
  have hFr : ∀ z ∈ ball (x₀ : ℂ) δ, z.im = 0 → (F z).im = 0 := fun z hz h0 => by rw [hFu z hz h0.ge]; exact hreal z hz h0
  have hFm : MapsTo F (ball (x₀ : ℂ) δ ∩ QuantumZipper.H) QuantumZipper.H := fun z hz => by
    rw [hFu z hz.1 (le_of_lt hz.2)]; exact hm hz.2
  have hFi : InjOn F (ball (x₀ : ℂ) δ ∩ QuantumZipper.H) := fun z hz w hw e => by
    rw [hFu z hz.1 (le_of_lt hz.2), hFu w hw.1 (le_of_lt hw.2)] at e; exact hi hz.2 hw.2 e
  obtain ⟨d, hd0, hde⟩ := N4_6PositiveReal.reflected_deriv_positive hδ hF hFr hFm hFi
  have hdc : ContinuousAt (deriv F) x₀ :=
    (hF.analyticOnNhd isOpen_ball).deriv.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  have hev : ∀ᶠ z in 𝓝 (x₀ : ℂ), 0 < (deriv F z).re := by
    have : ContinuousAt (fun z => (deriv F z).re) x₀ := Complex.continuous_re.continuousAt.comp hdc
    exact this.eventually (lt_mem_nhds (show 0 < (deriv F x₀).re by rw [hde]; simpa using hd0))
  obtain ⟨r', hr', hr0⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set r := min r' δ with hrd
  have hrp : 0 < r := lt_min hr' hδ
  have hrδ : ball (x₀ : ℂ) r ⊆ ball (x₀ : ℂ) δ := ball_subset_ball (min_le_right _ _)
  have hre : ∀ z ∈ ball (x₀ : ℂ) r, 0 < (deriv F z).re := fun z hz => hr0 z (ball_subset_ball (min_le_left _ _) hz)
  have hFd : DifferentiableOn ℂ F (ball (x₀ : ℂ) r) := hF.mono hrδ
  have hq : ∀ z ∈ ball (x₀ : ℂ) r, ∀ w ∈ ball (x₀ : ℂ) r, 0 < (dslope F z w).re := fun z hz w hw => by
    by_cases e : z = w
    · rw [← e, dslope_same]; exact hre z hz
    · rw [dslope_of_ne _ (Ne.symm e), slope_def_field]
      have := N27_4Fin.re_quot isOpen_ball (convex_ball _ _) hFd (u := 1) (fun z hz => by rw [one_mul]; exact hre z hz) hz hw e
      rwa [one_mul] at this
  have hds : ContinuousOn (fun p : ℂ × ℂ => Complex.arg (dslope F p.1 p.2)) (ball (x₀ : ℂ) r ×ˢ ball (x₀ : ℂ) r) := fun p hp =>
    ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg (Or.inl (hq _ hp.1 _ hp.2)))
      (N29_5Fin.continuousOn_dslope isOpen_ball hFd p hp)
  obtain ⟨Θ, hΘ, hΘa, hΘe⟩ := N29_7Fin.turn_diag hd hi (N27_3Fin.pairLift_mono hL h1)
  set U : Set ℂ := ball (x₀ : ℂ) r ∩ H with hU
  have hUo : IsOpen U := isOpen_ball.inter isOpen_H
  have hUc : Convex ℝ U := (convex_ball _ _).inter convex_H
  have hgF : EqOn g F U := fun z hz => (hFu z (hrδ hz.1) (le_of_lt hz.2)).symm
  have hdsl : ∀ z ∈ U, ∀ w ∈ U, dslope g z w = dslope F z w := fun z hz w hw => by
    by_cases e : z = w
    · rw [← e, dslope_same, dslope_same]
      exact (hgF.eventuallyEq_of_mem (hUo.mem_nhds hz)).deriv_eq
    · rw [dslope_of_ne _ (Ne.symm e), dslope_of_ne _ (Ne.symm e), slope_def_field, slope_def_field, hgF hz, hgF hw]
  have hmid : ((x₀ : ℂ) + (r / 2 : ℝ) * Complex.I) ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · show 0 < ((x₀ : ℂ) + (r / 2 : ℝ) * Complex.I).im
      simp; linarith
  have hint : ∀ p ∈ U ×ˢ U, ∃ j : ℤ, Θ p - Complex.arg (dslope F p.1 p.2) = j * fullTurn := fun p hp => by
    have k1 := hΘa p ⟨hp.1.2, hp.2.2⟩
    rw [hdsl _ hp.1 _ hp.2] at k1
    exact N27_1Fin.argOf_diff k1 (N25_6Fin.argOf_arg k1.1)
  set p₀ : ℂ × ℂ := ((x₀ : ℂ) + (r / 2 : ℝ) * Complex.I, (x₀ : ℂ) + (r / 2 : ℝ) * Complex.I) with hp₀
  have hp0 : p₀ ∈ U ×ˢ U := ⟨hmid, hmid⟩
  obtain ⟨n, hn⟩ := hint p₀ hp0
  have hcon : ∀ p ∈ U ×ˢ U, Θ p = n * (2 * π) + Complex.arg (dslope F p.1 p.2) := fun p hp => by
    have k := N29_1.connected_turn_constant (hUc.prod hUc).isPreconnected
      ((hΘ.mono (prod_mono inter_subset_right inter_subset_right)).sub (hds.mono (prod_mono inter_subset_left inter_subset_left))) hint hp hp0
    have k' : Θ p - Complex.arg (dslope F p.1 p.2) = Θ p₀ - Complex.arg (dslope F p₀.1 p₀.2) := k
    rw [hn] at k'
    unfold fullTurn at k'
    linarith
  refine ⟨F, r, n, hrp, min_le_right _ _, ⟨hFd, fun x hx => hFr _ (hrδ hx) (by simp)⟩, fun z hz h0 => hFu z (hrδ hz) h0, fun z hz h0 => ?_, hre, ?_, ?_⟩
  · rw [hFl z (hrδ hz) h0, Complex.conj_im]
    have : (starRingEnd ℂ) z ∈ H := by show 0 < ((starRingEnd ℂ) z).im; rw [Complex.conj_im]; linarith
    have : 0 < (g ((starRingEnd ℂ) z)).im := hm this
    linarith
  · intro z hz w hw hzw
    have hcl : ∀ v ∈ ball (x₀ : ℂ) r ∩ closure H, v ∈ closure U := fun v hv => isOpen_ball.inter_closure hv
    have hmem : (z, w) ∈ closure (U ×ˢ U) := by rw [closure_prod_eq]; exact ⟨hcl z ⟨hz.1, h2 hz.2⟩, hcl w ⟨hw.1, h2 hw.2⟩⟩
    have hne : (𝓝[U ×ˢ U] (z, w)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have hoff : ∀ᶠ p in 𝓝[U ×ˢ U] (z, w), p.1 ≠ p.2 :=
      nhdsWithin_le_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hzw)
    have c1 : Tendsto (fun p : ℂ × ℂ => L p.1 p.2) (𝓝[U ×ˢ U] (z, w)) (𝓝 (L z w)) := by
      refine (hL.1 (z, w) ⟨hz.2, hw.2, hzw⟩).tendsto.mono_left ?_
      refine tendsto_id'.1 (tendsto_nhdsWithin_iff.2 ⟨tendsto_id'.2 nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [hoff, self_mem_nhdsWithin] with p h3 h4 using ⟨h1 h4.1.2, h1 h4.2.2, h3⟩
    have c2 : Tendsto (fun p : ℂ × ℂ => n * (2 * π) + Complex.arg (dslope F p.1 p.2)) (𝓝[U ×ˢ U] (z, w))
        (𝓝 (n * (2 * π) + Complex.arg (dslope F z w))) :=
      ((hds.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hz.1, hw.1⟩)).tendsto.mono_left nhdsWithin_le_nhds).const_add _
    refine tendsto_nhds_unique c1 (c2.congr' ?_)
    filter_upwards [hoff, self_mem_nhdsWithin] with p h1 h2
    rw [← hcon p h2]
    exact (hΘe p ⟨h2.1.2, h2.2.2⟩ h1).symm
  · intro z hz
    rw [N29_7Fin.turn_lim hΘ hΘe hz.2, hcon (z, z) ⟨hz, hz⟩]
    simp only [dslope_same]

/-- The chart of a region which begins at the time `t s` of the walk `W s`. -/
structure Ctr (W : Side → ℝ → ℂ) (t : Side → ℝ) (g : ℂ → ℂ) : Prop where
  path : ∀ s, Path01 (W s)
  zero : ∀ s, W s 0 = 0
  time : ∀ s, t s ∈ Ico (0:ℝ) 1
  cont : ContinuousOn g (closure H)
  diff : DifferentiableOn ℂ g H
  inj : InjOn g (closure H)
  maps : MapsTo g H H
  beg : ∀ s, W s (t s) = g 0
  off : ∀ s, ∀ z ∈ H, ∀ r ∈ Icc 0 (t s), W s r ≠ g z
  inf : Tendsto g (cobounded ℂ ⊓ 𝓟 (closure H)) (cobounded ℂ)

/-- The lift of the secants with the argument along the walks at zero. -/
structure Crd (W : Side → ℝ → ℂ) (t : Side → ℝ) (g : ℂ → ℂ) (ρ : ℂ → ℂ → ℝ) : Prop where
  pair : PairLift (closure H) g ρ
  arg : ∀ s, ∀ z ∈ closure H, z ≠ 0 → (∀ r ∈ Icc 0 (t s), W s r ≠ g z) → br (W s) (t s) (g z) = ar0 z + ρ 0 z

variable {W : Side → ℝ → ℂ} {t : Side → ℝ} {g : ℂ → ℂ}

theorem zero_cl : (0 : ℂ) ∈ closure H := cl_iff.2 (by simp)

theorem real_cl' (x : ℝ) : (x : ℂ) ∈ closure H := cl_iff.2 (by simp)

theorem Ctr.cl (h : Ctr W t g) {z : ℂ} (hz : z ∈ closure H) : g z ∈ closure H :=
  ((h.cont z hz).mono subset_closure).mem_closure hz fun _ hw => h.maps hw

theorem far_I : Tendsto (fun r : ℝ => (r : ℂ) * Complex.I) atTop (cobounded ℂ ⊓ 𝓟 H) := by
  refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
  · have : (fun r : ℝ => ‖(r : ℂ) * Complex.I‖) = fun r => |r| := by ext r; simp
    rw [this]; exact tendsto_abs_atTop_atTop
  · filter_upwards [eventually_gt_atTop 0] with r hr
    show 0 < ((r : ℂ) * Complex.I).im
    simpa using hr

/-- **The lift of the common disk.** -/
theorem Ctr.ground (h : Ctr W t g) : ∃ ρ, Crd W t g ρ := by
  obtain ⟨τ₀, hτ₀⟩ := N29_5Fin.exists_pairLift convex_H isOpen_H ⟨Complex.I, I_mem⟩ subset_closure Subset.rfl h.diff h.cont h.inj
  have hinf : ∃ᶠ q in cobounded ℂ, q ∈ g '' H := by
    have h1 : Tendsto (fun r : ℝ => g ((r : ℂ) * Complex.I)) atTop (cobounded ℂ) :=
      h.inf.comp (far_I.mono_right (inf_le_inf_left _ (principal_mono.2 subset_closure)))
    refine h1.frequently (Eventually.frequently ?_)
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact ⟨_, by show 0 < ((r : ℂ) * Complex.I).im; simpa using hr, rfl⟩
  have two : ∀ z ∈ H, br (W .left) (t .left) (g z) = br (W .right) (t .right) (g z) := fun z hz =>
    two_br (h.path .left) (h.path .right) (h.zero .left) (h.zero .right) (h.time .left) (h.time .right) ((h.beg .left).trans (h.beg .right).symm)
      (Q := g '' H) (convex_H.isPreconnected.image _ (h.cont.mono subset_closure)) (by rintro _ ⟨w, hw, rfl⟩; exact (im_H (h.maps hw)).le)
      (by rintro _ ⟨w, hw, rfl⟩; exact h.off .left w hw) (by rintro _ ⟨w, hw, rfl⟩; exact h.off .right w hw) hinf _ ⟨z, hz, rfl⟩
  have two' : ∀ s, ∀ z ∈ H, br (W s) (t s) (g z) = br (W .left) (t .left) (g z) := fun s z hz => by
    cases s
    · rfl
    · exact (two z hz).symm
  have hne : ∀ z ∈ H, z ≠ 0 := fun z hz e => by rw [e] at hz; exact lt_irrefl (0:ℝ) hz
  -- the multiple of the period
  have hint : ∀ z ∈ H, ∃ j : ℤ, br (W .left) (t .left) (g z) - (ar0 z + τ₀ 0 z) = j * fullTurn := fun z hz => by
    have k1 := N47_2FinLaw.br_argOf (h.time .left).1 ((h.path .left).seg (h.time .left).2) (h.off .left z hz)
    have k4 := N27_3Fin.pairLift_add hτ₀ zero_cl (subset_closure hz) (x := ar0 z) (by rw [sub_zero]; exact N47_2FinLaw.ar0_argOf (hne z hz))
    rw [h.beg] at k1
    exact N27_1Fin.argOf_diff k1 k4
  obtain ⟨n, hn⟩ := hint _ I_mem
  have hcs : ContinuousOn (fun z => τ₀ 0 z) (closure H \ {0}) :=
    hτ₀.1.comp (f := fun z : ℂ => ((0:ℂ), z)) (continuous_const.prodMk continuous_id).continuousOn fun z hz => ⟨zero_cl, hz.1, fun e => hz.2 e.symm⟩
  have hcH : ContinuousOn (fun z => br (W .left) (t .left) (g z) - (ar0 z + τ₀ 0 z)) H := by
    refine ContinuousOn.sub (fun z hz => ?_) (ContinuousOn.add (fun z hz => ?_) (hcs.mono fun z hz => ⟨subset_closure hz, hne z hz⟩))
    · exact ContinuousAt.comp_continuousWithinAt (g := br (W .left) (t .left)) (N47_2FinLaw.br_cont (h.time .left).1
        ((h.path .left).seg (h.time .left).2) (h.path .left).zero (im_H (h.maps hz)).le (h.off .left z hz)) ((h.cont.mono subset_closure) z hz)
    · exact (N47_2FinLaw.ar0_cont (im_H hz).le (hne z hz)).continuousWithinAt
  have hcon : ∀ z ∈ H, br (W .left) (t .left) (g z) = ar0 z + τ₀ 0 z + n * (2 * π) := fun z hz => by
    have := N29_1.connected_turn_constant convex_H.isPreconnected hcH hint hz I_mem
    rw [hn] at this
    have h2 : br (W .left) (t .left) (g z) - (ar0 z + τ₀ 0 z) = n * (2 * π) := this
    linarith
  have hτ := N29_7Fin.pairLift_sub hτ₀ (-n)
  have hτe : ∀ z w, τ₀ z w - ((-n : ℤ) : ℝ) * (2 * π) = τ₀ z w + n * (2 * π) := fun z w => by push_cast; ring
  simp only [hτe] at hτ
  refine ⟨fun z w => τ₀ z w + n * (2 * π), hτ, fun s z hz hz0 hoff => ?_⟩
  have hnb : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz
  have c1 : Tendsto (fun v => br (W s) (t s) (g v)) (𝓝[H] z) (𝓝 (br (W s) (t s) (g z))) :=
    (N47_2FinLaw.br_cont (h.time s).1 ((h.path s).seg (h.time s).2) (h.path s).zero (cl_iff.1 (h.cl hz)) hoff).tendsto.comp
      (((h.cont z hz).mono subset_closure).tendsto)
  have c2 : Tendsto ar0 (𝓝[H] z) (𝓝 (ar0 z)) := (N47_2FinLaw.ar0_cont (cl_iff.1 hz) hz0).tendsto.mono_left nhdsWithin_le_nhds
  have c3 : Tendsto (fun v => τ₀ 0 v) (𝓝[H] z) (𝓝 (τ₀ 0 z)) :=
    ((hcs z ⟨hz, hz0⟩).mono fun w hw => ⟨subset_closure hw, hne w hw⟩).tendsto
  have := tendsto_nhds_unique (c1.congr' (by
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [two' s v hv, hcon v hv])) ((c2.add c3).add_const (n * (2 * π)))
  rw [this]; ring

end IGBlueprint.Lib.N50_2Fin
