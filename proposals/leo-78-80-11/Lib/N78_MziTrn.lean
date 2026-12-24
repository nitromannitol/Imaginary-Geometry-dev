import IGBlueprint.Lib.N78_MsmRec

/-!
# Node 78.1, `WorldStepC joinedH`: the turn of a chart near a real base point

`turn_small`: if the argument of the derivative of a chart tends to `0` at a real point `y`, then the pair lift with this diagonal is at most `π / 2` between `y` and the
points near `y`. So a chart which is real and increasing near `y` does not change the number of turns of a landing.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzi

open IGBlueprint IGBlueprint.Lib

/-- An argument with positive cosine. -/
theorem cos_of_arg {x : ℝ} {z : ℂ} (h : ArgOf x z) : z.re = ‖z‖ * Real.cos x := by
  have h1 := congrArg Complex.re h.2
  unfold cis at h1
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h1
  exact h1

/-- The real part of a divided difference, on a convex set where the derivative has positive real part. -/
theorem dd_pos {F : ℂ → ℂ} {D : Set ℂ} (hD : Convex ℝ D) (ho : IsOpen D) (hd : DifferentiableOn ℂ F D) (hp : ∀ z ∈ D, 0 < (deriv F z).re)
    {z w : ℂ} (hz : z ∈ D) (hw : w ∈ D) (hne : z ≠ w) : 0 < ((F w - F z) / (w - z)).re := by
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hne.symm
  let c : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z)
  have hc : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ D := fun t ht => by
    have h1 := hD hz hw (sub_nonneg.2 ht.2) ht.1 (by ring)
    have h2 : c t = (1 - t) • z + t • w := by simp only [c, Complex.real_smul]; push_cast; ring
    rw [h2]; exact h1
  have hder : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun t : ℝ => (F (c t) / (w - z)).re) ((deriv F (c t)).re) t := fun t ht => by
    have h1 : HasDerivAt F (deriv F (c t)) (c t) := (hd.differentiableAt (ho.mem_nhds (hc t ht))).hasDerivAt
    have h2 : HasDerivAt c (w - z) t := by
      have h3 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa [c] using (h3.mul_const (w - z)).const_add z
    have h4 : HasDerivAt (fun t : ℝ => F (c t) / (w - z)) (deriv F (c t) * (w - z) / (w - z)) t := (h1.comp_of_eq t h2 rfl).div_const _
    rw [mul_div_assoc, div_self hwz, mul_one] at h4
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h4)
  have hmono : StrictMonoOn (fun t : ℝ => (F (c t) / (w - z)).re) (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun t ht => (hder t ht).continuousAt.continuousWithinAt) fun t ht => ?_
    have ht' := interior_subset ht
    rw [(hder t ht').deriv]; exact hp _ (hc t ht')
  have h := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos
  have e0 : c 0 = z := by simp [c]
  have e1 : c 1 = w := by simp [c]
  simp only [e0, e1] at h
  rw [sub_div, Complex.sub_re]; linarith

/-- **The turn is small near a base point.** -/
theorem turn_small {F : ℂ → ℂ} {α : ℂ → ℝ} {L : ℂ → ℂ → ℝ} {y : ℝ} (hd : DifferentiableOn ℂ F H) (hl : Lift H F α) (hL : PairLift (closure H) F L)
    (hdg : ∀ w ∈ H, Tendsto (L w) (𝓝[≠] w) (𝓝 (α w))) (h0 : Tendsto α (𝓝[H] (y : ℂ)) (𝓝 0)) :
    ∀ᶠ z in 𝓝[H] (y : ℂ), |L z y| ≤ π / 2 := by
  have hpi := Real.pi_pos
  have hHo : IsOpen H := N27_1Fin.isOpen_H
  have hHv : Convex ℝ H := convex_halfSpace_im_gt 0
  have hyc : (y : ℂ) ∈ closure H := N29_7Fin.ofReal_clH y
  have hyH : (y : ℂ) ∉ H := fun h => lt_irrefl (0:ℝ) (by have h' : 0 < (y : ℂ).im := h; rwa [Complex.ofReal_im] at h')
  have h1 : ∀ᶠ z in 𝓝[H] (y : ℂ), |α z| < π / 2 := by
    have := h0.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const (by linarith)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
  set D : Set ℂ := ball (y : ℂ) δ ∩ H with hD
  have hDo : IsOpen D := isOpen_ball.inter hHo
  have hDv : Convex ℝ D := (convex_ball _ _).inter hHv
  have hcos : ∀ {x : ℝ}, |x| < π / 2 → 0 < Real.cos x := fun {x} hx => Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hx).1], (abs_lt.1 hx).2⟩
  have hp : ∀ z ∈ D, 0 < (deriv F z).re := fun z hz => by
    rw [cos_of_arg (hl.2 z hz.2)]
    exact mul_pos (norm_pos_iff.2 (hl.2 z hz.2).1) (hcos (h2 hz))
  have key : ∀ z ∈ D, ∀ w ∈ D, z ≠ w → |L z w| < π / 2 := by
    intro z hz w hw hne
    let c : ℝ → ℂ := fun t => z + (t : ℂ) * (w - z)
    have hcc : Continuous c := by fun_prop
    have hc : ∀ t ∈ Ioc (0:ℝ) 1, c t ∈ D ∧ z ≠ c t := fun t ht => by
      refine ⟨?_, fun e => ?_⟩
      · have h1 := hDv hz hw (sub_nonneg.2 ht.2) ht.1.le (by ring)
        have h2 : c t = (1 - t) • z + t • w := by simp only [c, Complex.real_smul]; push_cast; ring
        rw [h2]; exact h1
      · have h1 : (t : ℂ) * (w - z) = 0 := by
          have : z + (t : ℂ) * (w - z) = z + 0 := by rw [add_zero]; exact e.symm
          exact add_left_cancel this
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact ht.1.ne' (by exact_mod_cast h2)
        · exact hne (sub_eq_zero.1 h2).symm
    have c0 : c 0 = z := by simp [c]
    have c1 : c 1 = w := by simp [c]
    have hcon : ContinuousOn (fun t => L z (c t)) (Ioc 0 1) := hL.1.comp (f := fun t => (z, c t)) (continuousOn_const.prodMk hcc.continuousOn)
      fun t ht => ⟨subset_closure hz.2, subset_closure (hc t ht).1.2, (hc t ht).2⟩
    have hS : ((fun t => L z (c t)) '' Ioc 0 1).OrdConnected := (isPreconnected_Ioc.image _ hcon).ordConnected
    have hcp : ∀ x ∈ (fun t => L z (c t)) '' Ioc (0:ℝ) 1, 0 < Real.cos x := by
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨e1, e2⟩ := hc t ht
      have h3 := (hL.2 z (subset_closure hz.2) _ (subset_closure e1.2) e2).1
      have h4 := dd_pos hDv hDo (hd.mono inter_subset_right) hp hz e1 e2
      rw [cos_of_arg h3] at h4
      exact (pos_iff_pos_of_mul_pos h4).1 (norm_pos_iff.2 h3.1)
    -- a first small value
    obtain ⟨t₀, ht₀, h5⟩ : ∃ t ∈ Ioc (0:ℝ) 1, |L z (c t)| < π / 2 := by
      have l1 : Tendsto c (𝓝[>] 0) (𝓝[≠] z) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (hcc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
          rwa [c0] at this
        · filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht using (hc t ht).2.symm
      have l2 := ((hdg z hz.2).comp l1).abs
      obtain ⟨t, a1, a2⟩ := ((l2.eventually_lt_const (h2 hz)).and (Ioc_mem_nhdsGT one_pos)).exists
      exact ⟨t, a2, a1⟩
    have h6 := mem_image_of_mem (fun t => L z (c t)) ht₀
    have h7 : L z w ∈ (fun t => L z (c t)) '' Ioc (0:ℝ) 1 := ⟨1, ⟨one_pos, le_rfl⟩, by simp only [c1]⟩
    have h5' := abs_lt.1 h5
    by_contra hcon'
    rcases le_abs'.1 (not_lt.1 hcon') with h8 | h8
    · have := hcp (-(π / 2)) (hS.out h7 h6 ⟨by linarith, by simpa using h5'.1.le⟩)
      rw [Real.cos_neg, Real.cos_pi_div_two] at this; exact lt_irrefl _ this
    · have := hcp (π / 2) (hS.out h6 h7 ⟨h5'.2.le, h8⟩)
      rw [Real.cos_pi_div_two] at this; exact lt_irrefl _ this
  have hDm : D ∈ 𝓝[H] (y : ℂ) := by rw [hD, inter_comm]; exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hδ)
  filter_upwards [hDm] with z hz
  have hzy : z ≠ y := fun e => hyH (e ▸ hz.2)
  -- the end point
  have hne : (𝓝[H] (y : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hyc
  have l1 : Tendsto (fun w : ℂ => L z w) (𝓝[H] (y : ℂ)) (𝓝 (L z y)) := by
    have h3 : ContinuousWithinAt (Function.uncurry L) {q : ℂ × ℂ | q.1 ∈ closure H ∧ q.2 ∈ closure H ∧ q.1 ≠ q.2} (z, (y : ℂ)) :=
      hL.1 (z, (y : ℂ)) ⟨subset_closure hz.2, hyc, hzy⟩
    refine h3.tendsto.comp (f := fun w : ℂ => (z, w)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzy.symm)] with w hw hw'
      exact ⟨subset_closure hz.2, subset_closure hw, fun e => hw' e.symm⟩
  refine le_of_tendsto l1.abs ?_
  filter_upwards [hDm, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzy.symm)] with w hw hw'
  exact (key z hz w hw fun e => hw' e.symm).le

end IGBlueprint.Lib.N78_Mzi
