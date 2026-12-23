import IGBlueprint.Lib.N50_2FinGbb
import IGBlueprint.Lib.N59_2FinRead
import IGBlueprint.Lib.N29_7FinPhase
import IGBlueprint.Lib.N4_6PositiveReal

/-!
# Node 50.2, `LaterStep` and `InnerStep`: the secants near a real edge

`real_lift`: a conformal map of the half-plane which is real on an interval has a real extension with positive derivative there, and a lift of its secants is,
near the interval, the principal argument plus one multiple of the period.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2FinLaw (cl_iff isOpen_H convex_H)
open IGBlueprint.Lib.N59_2Fin (RH)

/-- The multiple of the period is constant near a real edge. -/
theorem real_lift {g : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ) (hc : ContinuousOn g (closure H)) (hd : DifferentiableOn ℂ g H)
    (hi : InjOn g H) (hm : MapsTo g H H) (hr : ∀ x : ℝ, |x - x₀| < δ → (g x).im = 0) (hL : PairLift (closure H) g L) :
    ∃ (F : ℂ → ℂ) (r : ℝ) (n : ℤ), 0 < r ∧ r ≤ δ ∧ RH F x₀ r ∧ (∀ z ∈ ball (x₀ : ℂ) r, 0 ≤ z.im → F z = g z) ∧
      (∀ z ∈ ball (x₀ : ℂ) r, z.im < 0 → (F z).im < 0) ∧ (∀ z ∈ ball (x₀ : ℂ) r, 0 < (deriv F z).re) ∧
      (∀ z ∈ ball (x₀ : ℂ) r ∩ closure H, ∀ w ∈ ball (x₀ : ℂ) r ∩ closure H, z ≠ w →
        L z w = n * (2 * π) + Complex.arg (dslope F z w)) ∧
      ∀ z ∈ ball (x₀ : ℂ) r ∩ H, limUnder (𝓝[≠] z) (L z) = n * (2 * π) + Complex.arg (deriv F z) := by
  have hreal : ∀ z ∈ ball (x₀ : ℂ) δ, z.im = 0 → (g z).im = 0 := fun z hz h0 => by
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h0])
    rw [e] at hz ⊢
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] at hz
    exact hr _ hz
  obtain ⟨F, hF, hFu, hFl⟩ := N4_1.reflection_conj g x₀ δ hδ (hc.mono fun z hz => cl_iff.2 hz.2) (hd.mono fun z hz => hz.2) hreal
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
  obtain ⟨Θ, hΘ, hΘa, hΘe⟩ := N29_7Fin.turn_diag hd hi (N27_3Fin.pairLift_mono hL subset_closure)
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
    have hmem : (z, w) ∈ closure (U ×ˢ U) := by rw [closure_prod_eq]; exact ⟨hcl z hz, hcl w hw⟩
    have hne : (𝓝[U ×ˢ U] (z, w)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
    have hoff : ∀ᶠ p in 𝓝[U ×ˢ U] (z, w), p.1 ≠ p.2 :=
      nhdsWithin_le_nhds ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hzw)
    have c1 : Tendsto (fun p : ℂ × ℂ => L p.1 p.2) (𝓝[U ×ˢ U] (z, w)) (𝓝 (L z w)) := by
      refine (hL.1 (z, w) ⟨hz.2, hw.2, hzw⟩).tendsto.mono_left ?_
      refine tendsto_id'.1 (tendsto_nhdsWithin_iff.2 ⟨tendsto_id'.2 nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [hoff, self_mem_nhdsWithin] with p h1 h2 using ⟨subset_closure h2.1.2, subset_closure h2.2.2, h1⟩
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

end IGBlueprint.Lib.N50_2Fin
