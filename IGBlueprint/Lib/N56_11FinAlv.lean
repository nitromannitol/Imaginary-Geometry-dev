import IGBlueprint.Lib.N56_11FinDefs

/-!
# Node 56.11: living points beside the force

`aliveStep`: `AliveStep`. A flow line `Θ` which starts at distance `ε` from the force `V` stays at distance at most `ε` from it, on the same
side, since the distance of two flow lines does not increase (`dist_step`). If `ε` is smaller than the gap, `Θ` does not meet the driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N56_11Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_3Fin (Live live_open)

/-- The cotangent decreases. -/
theorem cot_mono {p q : ℝ} (hp : p ∈ Ioo 0 π) (hq : q ∈ Ioo 0 π) : (p - q) * (Real.cot p - Real.cot q) ≤ 0 := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2
  have h2 := Real.sin_pos_of_pos_of_lt_pi hq.1 hq.2
  have e : Real.cot p - Real.cot q = Real.sin (q - p) / (Real.sin p * Real.sin q) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
    field_simp
  rw [e, mul_div_assoc']
  refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos h1 h2).le
  rcases le_total p q with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hp.1, hq.2]))
  · refine mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := p - q) (by linarith) (by linarith [hq.1, hp.2])
    rw [← neg_sub, Real.sin_neg]; linarith

/-- **The distance of two flow lines on one side of the driver.** `p`, `q` are the half gaps. -/
theorem dist_step {p q : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hp : ContinuousOn p (Icc 0 t)) (hq : ContinuousOn q (Icc 0 t))
    (hp0 : ∀ u ∈ Ioo 0 t, p u ∈ Ioo 0 π) (hq0 : ∀ u ∈ Ioo 0 t, q u ∈ Ioo 0 π)
    (hd : ∀ u ∈ Ioo 0 t, HasDerivAt (fun u => p u - q u) ((Real.cot (p u) - Real.cot (q u)) / 2) u) (h0 : q 0 ≤ p 0) :
    q t ≤ p t ∧ p t - q t ≤ p 0 - q 0 := by
  have hdc : ContinuousOn (fun u => p u - q u) (Icc 0 t) := hp.sub hq
  have hanti : AntitoneOn (fun u => (p u - q u) ^ 2) (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hdc.pow 2) (fun u hu => ?_) fun u hu => ?_
    · rw [interior_Icc] at hu
      exact ((hd u hu).pow 2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [show deriv (fun u => (p u - q u) ^ 2) u = _ from ((hd u hu).pow 2).deriv]
      have := cot_mono (hp0 u hu) (hq0 u hu)
      push_cast
      nlinarith
  have h1 : q t ≤ p t := by
    by_contra! h
    obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc' ht hdc (show (0 : ℝ) ∈ Icc (p t - q t) (p 0 - q 0) from ⟨by linarith, by linarith⟩)
    have h2 := hanti hτ (right_mem_Icc.2 ht) hτ.2
    simp only at he h2
    rw [he] at h2
    nlinarith
  refine ⟨h1, ?_⟩
  have h2 := hanti (left_mem_Icc.2 ht) (right_mem_Icc.2 ht) ht
  exact (abs_le_of_sq_le_sq' h2 (by linarith)).2

theorem sin_low {a b x : ℝ} (ha : 0 ≤ a) (hb : b ≤ π) (hx : x ∈ Icc a b) : min (Real.sin a) (Real.sin b) ≤ Real.sin x :=
  strictConcaveOn_sin_Icc.concaveOn.min_le_of_mem_Icc ⟨ha, hx.1.trans (hx.2.trans hb)⟩ ⟨ha.trans (hx.1.trans hx.2), hb⟩ hx

/-- Half gaps with a positive sine stay between `0` and `π`. -/
theorem stay {p : ℝ → ℝ} {t : ℝ} (hp : ContinuousOn p (Icc 0 t)) (h0 : p 0 ∈ Ioo 0 π) (hs : ∀ u ∈ Icc 0 t, 0 < Real.sin (p u)) :
    ∀ u ∈ Icc 0 t, p u ∈ Ioo 0 π := by
  intro u hu
  have hc := hp.mono (Icc_subset_Icc_right hu.2)
  constructor
  · by_contra! h
    obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc' hu.1 hc ⟨h, h0.1.le⟩
    have := hs τ ⟨hτ.1, hτ.2.trans hu.2⟩
    rw [he, Real.sin_zero] at this; exact lt_irrefl _ this
  · by_contra! h
    obtain ⟨τ, hτ, he⟩ := intermediate_value_Icc hu.1 hc ⟨h0.2.le, h⟩
    have := hs τ ⟨hτ.1, hτ.2.trans hu.2⟩
    rw [he, Real.sin_pi] at this; exact lt_irrefl _ this

theorem aliveStep : AliveStep := by
  intro W V hW hV h0 hgap hder T hT
  let g : ℝ → ℝ := fun x => W x.toNNReal
  have hg : Continuous g := hW.comp continuous_real_toNNReal
  let G : ℝ → ℝ := fun x => V x.toNNReal - W x.toNNReal
  have hG : Continuous G := (hV.comp continuous_real_toNNReal).sub hg
  have hπ := Real.pi_pos
  have hG0 : G 0 = 2 * π := by show V (0 : ℝ).toNNReal - W (0 : ℝ).toNNReal = _; rw [Real.toNNReal_zero, h0]; ring
  have hGt : ∀ x : ℝ, 0 < x → G x ∈ Ioo 0 (2 * π) := fun x hx => hgap _ (Real.toNNReal_pos.2 hx)
  -- the smallest gap
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) hG.continuousOn
  obtain ⟨m, hm⟩ : ∃ m, m = G x₀ := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    rcases hx₀.1.eq_or_lt with h | h
    · rw [← h, hG0]; positivity
    · exact (hGt _ h).1
  have hmG : ∀ x ∈ Icc 0 T, m ≤ G x := fun x hx => by rw [hm]; exact hmin hx
  have hm2 : m ≤ 2 * π := hG0 ▸ hmG 0 ⟨le_rfl, hT⟩
  let b : ℝ := W 0 - m / 2
  have hb0 : (W 0 - b) / 2 = m / 4 := by show (W 0 - (W 0 - m / 2)) / 2 = _; ring
  have hs0 : 0 < Real.sin (m / 4) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  -- a short time
  have hL0 : Live W b 0 := by
    refine ⟨fun _ => b, rfl, fun s hs => ?_, fun s hs => ?_⟩
    · have h : s = 0 := le_antisymm hs.2 hs.1
      subst h
      rw [Icc_self, hasDerivWithinAt_iff_tendsto_slope]
      simp
    · have h : s = 0 := le_antisymm hs.2 hs.1
      subst h
      rw [Real.toNNReal_zero]
      exact RadialChordal.sin_neg_half_ne (by rw [hb0]; exact hs0.ne')
  obtain ⟨δ₀, hδ₀, hL⟩ := live_open hW le_rfl hL0
  obtain ⟨θ, hθ0, hθ1, -⟩ := hL b (by rwa [sub_self, abs_zero])
  rw [zero_add] at hθ1
  have hθc : ContinuousOn θ (Icc 0 δ₀) := fun x hx => (hθ1 x hx).continuousWithinAt
  have h1 : ContinuousWithinAt (fun x => Real.sin ((g x - θ x) / 2)) (Icc 0 δ₀) 0 :=
    (Real.continuous_sin.comp_continuousOn ((hg.continuousOn.sub hθc).div_const 2)) 0 ⟨le_rfl, hδ₀.le⟩
  have h2 : ∀ᶠ x in 𝓝[Icc 0 δ₀] 0, Real.sin (m / 4) / 2 < Real.sin ((g x - θ x) / 2) := h1.eventually_const_lt (by
    show _ < Real.sin ((W (0 : ℝ).toNNReal - θ 0) / 2)
    rw [Real.toNNReal_zero, hθ0, hb0]; linarith)
  obtain ⟨e, he, heb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ < e := ⟨min δ₀ (e / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  have hθs : ∀ x ∈ Icc 0 δ, Real.sin (m / 4) / 2 ≤ Real.sin ((g x - θ x) / 2) := fun x hx =>
    (heb (y := x) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2]) ⟨hx.1, hx.2.trans hδ1⟩).le
  -- the largest gap after it
  obtain ⟨c, hc0, hcπ, hc⟩ : ∃ c > 0, c < 2 * π ∧ ∀ x ∈ Icc δ T, G x ≤ 2 * π - c := by
    rcases le_or_gt δ T with h | h
    · obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h) hG.continuousOn
      have hy' := hGt y (hδ.trans_le hy.1)
      exact ⟨2 * π - G y, by linarith [hy'.2], by linarith [hy'.1], fun x hx => by rw [sub_sub_cancel]; exact hmax hx⟩
    · exact ⟨π, hπ, by linarith, fun x hx => absurd (hx.1.trans hx.2) (not_le.2 h)⟩
  have hsc : 0 < Real.sin (c / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨k, hk, hk1, hk2⟩ : ∃ k > 0, 3 * k ≤ Real.sin (m / 4) / 2 ∧ 3 * k ≤ min (Real.sin (c / 2)) (Real.sin (m / 4)) :=
    ⟨min (Real.sin (m / 4) / 2) (min (Real.sin (c / 2)) (Real.sin (m / 4))) / 3, by positivity,
      by rw [mul_div_cancel₀ _ (by norm_num)]; exact min_le_left _ _, by rw [mul_div_cancel₀ _ (by norm_num)]; exact min_le_right _ _⟩
  -- the flow line with a bounded field
  obtain ⟨Θ, hΘ0, hΘ⟩ := SW.pole_exists (w := g) hT hg.continuousOn hk b
  have hΘc : ContinuousOn Θ (Icc 0 T) := fun r hr => (hΘ r hr).continuousWithinAt
  let p : ℝ → ℝ := fun x => (g x - Θ x) / 2
  let q : ℝ → ℝ := fun x => π - G x / 2
  have hpc : ContinuousOn p (Icc 0 T) := (hg.continuousOn.sub hΘc).div_const 2
  have hqc : Continuous q := continuous_const.sub (hG.div_const 2)
  have hp00 : p 0 = m / 4 := by show (W (0 : ℝ).toNNReal - Θ 0) / 2 = _; rw [Real.toNNReal_zero, hΘ0, hb0]
  have hq00 : q 0 = 0 := by show π - G 0 / 2 = 0; rw [hG0]; ring
  have key : ∀ t ∈ Icc 0 T, (∀ u ∈ Icc 0 t, 2 * k ≤ Real.sin (p u)) → 3 * k ≤ Real.sin (p t) := by
    intro t ht hall
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hΘd : ∀ u ∈ Ico 0 t, HasDerivWithinAt Θ (clampF g k u (Θ u)) (Ici u) u := fun u hu =>
      ((hΘ u ⟨hu.1, hu.2.le.trans ht.2⟩).mono (Icc_subset_Icc_left hu.1)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (hu.2.trans_le ht.2))
    rcases le_or_gt t δ with htδ | htδ
    · have hd := dist_le_of_trajectories_ODE (v := fun t => clampF g k t) (K := Real.toNNReal (1 / k + 1 / (k * k))) (δ := 0)
        (fun t => clampF_lipschitz g hk t) (hΘc.mono hsub) hΘd
        (hθc.mono (Icc_subset_Icc_right (htδ.trans hδ1))) (fun r hr => by
          have hr' : r ∈ Icc 0 δ := ⟨hr.1, hr.2.le.trans htδ⟩
          have e : clampF g k r (θ r) = Real.cot ((θ r - W r.toNNReal) / 2) := by
            rw [clampF_eq (by linarith [hθs r hr']), ← RadialChordal.cot_neg_half]
          rw [e]
          exact ((hθ1 r ⟨hr.1, hr'.2.trans hδ1⟩).mono (Icc_subset_Icc_left hr.1)).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE (hr.2.trans_le (htδ.trans hδ1))))
        (by rw [hΘ0, hθ0, dist_self]) t ⟨ht.1, le_rfl⟩
      rw [zero_mul] at hd
      show 3 * k ≤ Real.sin ((g t - Θ t) / 2)
      rw [dist_le_zero.1 hd]
      exact hk1.trans (hθs t ⟨ht.1, htδ⟩)
    · have hst := stay (hpc.mono hsub) (by rw [hp00]; exact ⟨by linarith, by linarith⟩) fun u hu => by linarith [hall u hu]
      obtain ⟨d1, d2⟩ := dist_step ht.1 (hpc.mono hsub) hqc.continuousOn (fun u hu => hst u ⟨hu.1.le, hu.2.le⟩)
        (fun u hu => by
          have := hGt u hu.1
          exact ⟨by show 0 < π - G u / 2; linarith [this.2], by show π - G u / 2 < π; linarith [this.1]⟩)
        (fun u hu => by
          have hu' : u ∈ Icc 0 t := ⟨hu.1.le, hu.2.le⟩
          have hT' : Icc 0 T ∈ 𝓝 u := Icc_mem_nhds hu.1 (hu.2.trans_le ht.2)
          have a1 := (hΘ u (hsub hu')).hasDerivAt hT'
          have a2 : clampF g k u (Θ u) = -Real.cot (p u) := clampF_eq (by
            have := hall u hu'
            show k ≤ Real.sin (p u)
            linarith)
          rw [a2] at a1
          have a3 := hder u hu.1
          have a4 : Real.cot (G u / 2) = -Real.cot (q u) := by
            show _ = -Real.cot (π - G u / 2)
            rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub]; ring
          have a5 := ((a3.sub_const (2 * π)).sub a1).div_const 2
          rw [show Real.cot ((V u.toNNReal - W u.toNNReal) / 2) = _ from a4] at a5
          have e1 : (fun u => p u - q u) = fun u => (V u.toNNReal - 2 * π - Θ u) / 2 := by
            funext u
            show (W u.toNNReal - Θ u) / 2 - (π - (V u.toNNReal - W u.toNNReal) / 2) = _
            ring
          rw [e1]
          refine a5.congr_deriv ?_
          linarith) (by rw [hp00, hq00]; linarith)
      rw [hp00, hq00] at d2
      refine hk2.trans ?_
      have h3 := hc t ⟨htδ.le, ht.2⟩
      have h4 := hmG t ht
      have h5 : q t = π - G t / 2 := rfl
      have h6 := sin_low (a := c / 2) (b := π - m / 4) (x := p t) (by linarith) (by linarith) ⟨by linarith, by linarith⟩
      rwa [Real.sin_pi_sub] at h6
  have hsin : ContinuousOn (fun x => Real.sin (p x)) (Icc 0 T) := Real.continuous_sin.comp_continuousOn hpc
  have hall : ∀ t ∈ Icc 0 T, 2 * k ≤ Real.sin (p t) := by
    by_contra! hcon
    obtain ⟨t₂, ht₂, hlt⟩ := hcon
    have hcl : IsCompact {t ∈ Icc 0 T | Real.sin (p t) ≤ 2 * k} :=
      isCompact_Icc.of_isClosed_subset (hsin.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) fun x hx => hx.1
    obtain ⟨t₁, ⟨ht₁, hle⟩, hleast⟩ := hcl.exists_isLeast ⟨t₂, ht₂, hlt.le⟩
    have h00 : 2 * k ≤ Real.sin (p 0) := by rw [hp00]; linarith
    obtain ⟨τ, hτ, hτe⟩ := intermediate_value_Icc' ht₁.1 (hsin.mono (Icc_subset_Icc_right ht₁.2)) ⟨hle, h00⟩
    have h3 : t₁ ≤ τ := hleast ⟨⟨hτ.1, hτ.2.trans ht₁.2⟩, le_of_eq hτe⟩
    have h4 := key τ ⟨hτ.1, hτ.2.trans ht₁.2⟩ fun u hu => by
      by_contra! h
      have h5 : t₁ ≤ u := hleast ⟨⟨hu.1, hu.2.trans (hτ.2.trans ht₁.2)⟩, h.le⟩
      have h6 : u = τ := le_antisymm hu.2 (hτ.2.trans h5)
      rw [h6] at h
      exact absurd hτe h.ne
    simp only at hτe
    linarith
  refine ⟨b, Θ, hΘ0, SW.pole_of_clamp hΘ fun r hr => ?_, fun r hr => ?_⟩
  · have := hall r hr
    show k ≤ Real.sin (p r); linarith
  · refine RadialChordal.sin_neg_half_ne ?_
    have := hall r hr
    exact (show 0 < Real.sin (p r) by linarith).ne'

end IGBlueprint.Lib.N56_11Fin
