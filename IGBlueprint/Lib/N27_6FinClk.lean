import IGBlueprint.Lib.N27_6FinBrd

/-!
# Node 27.6: the clock of the flank

`flank_clock`: a path which runs to the end point of a simple arc along this arc has a continuous strictly decreasing clock on it.
`clock_lower`: the ray up to a live time is the ray up to a later time, stopped. `osc_late`: near the landing the logarithm of the ray
turns by less than `π`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_6Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N2_2Integrand
open IGBlueprint.Lib.N25_6Fin (Alive posAt)

theorem flank_clock {J : Set ℝ} (hJo : IsOpen J) (hJc : J.OrdConnected) {β : ℝ → ℂ} (hβc : ContinuousOn β J) (hβi : InjOn β J)
    {R : ℝ} {σ : ℝ → ℂ} (hσc : ContinuousOn σ (Icc 0 R)) (hσi : InjOn σ (Icc 0 R)) (him : β '' J = σ '' Ioo 0 R)
    (hR : 0 < R) (hlate : ∀ t ∈ J, J ∩ Ioi t ∈ late J) [(late J).NeBot] (hlim : Tendsto β (late J) (𝓝 (σ 0))) :
    ∃ ω : ℝ → ℝ, StrictAntiOn ω (Ioo 0 R) ∧ ContinuousOn ω (Ioo 0 R) ∧ (∀ w ∈ Ioo 0 R, ω w ∈ J ∧ β (ω w) = σ w) ∧
      (∀ t ∈ J, ∃ w ∈ Ioo 0 R, ω w = t) ∧ ∀ δ > 0, ∃ T ∈ J, ∀ t ∈ J, T < t → ∃ w ∈ Ioo 0 δ, w < R ∧ ω w = t := by
  have hinv : ContinuousOn (Function.invFunOn σ (Icc 0 R)) (σ '' Icc 0 R) :=
    N29_5Fin.continuousOn_invFunOn isCompact_Icc hσc hσi
  set h : ℝ → ℝ := fun t => Function.invFunOn σ (Icc 0 R) (β t) with hh
  have hmem : ∀ t ∈ J, h t ∈ Ioo 0 R ∧ σ (h t) = β t := fun t ht => by
    obtain ⟨w, hw, he⟩ := (him ▸ mem_image_of_mem β ht : β t ∈ σ '' Ioo 0 R)
    have h1 : ∃ a ∈ Icc 0 R, σ a = β t := ⟨w, Ioo_subset_Icc_self hw, he⟩
    have h2 := Function.invFunOn_mem h1
    have h3 := Function.invFunOn_eq h1
    have h4 : h t = w := hσi h2 (Ioo_subset_Icc_self hw) (h3.trans he.symm)
    exact ⟨h4 ▸ hw, h3⟩
  have hsub : MapsTo β J (σ '' Icc 0 R) := fun t ht => ⟨h t, Ioo_subset_Icc_self (hmem t ht).1, (hmem t ht).2⟩
  have hc : ContinuousOn h J := hinv.comp hβc hsub
  have hi : InjOn h J := fun t ht u hu he => hβi ht hu (by rw [← (hmem t ht).2, ← (hmem u hu).2, he])
  have h0 : Tendsto h (late J) (𝓝 0) := by
    have h00 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
    have h1 : Function.invFunOn σ (Icc 0 R) (σ 0) = 0 :=
      hσi (Function.invFunOn_mem ⟨0, h00, rfl⟩) h00 (Function.invFunOn_eq ⟨0, h00, rfl⟩)
    obtain ⟨t₀, ht₀⟩ : J.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      have : σ '' Ioo 0 R = ∅ := by rw [← him, hn, image_empty]
      rw [image_eq_empty, Ioo_eq_empty_iff] at this
      exact this hR
    have h2 := (hinv (σ 0) (mem_image_of_mem σ h00)).tendsto
    rw [h1] at h2
    refine h2.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩)
    filter_upwards [hlate t₀ ht₀] with t ht using hsub ht.1
  have hanti : StrictAntiOn h J := by
    intro u hu v hv huv
    by_contra hn
    have h1 : h u < h v := lt_of_le_of_ne (not_lt.1 hn) fun he => huv.ne (hi hu hv he)
    have h2 := h0.eventually (gt_mem_nhds (hmem u hu).1.1)
    obtain ⟨t, h3, h4⟩ := (h2.and (hlate v hv)).exists
    have h5 : Icc v t ⊆ J := hJc.out hv h4.1
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' (le_of_lt h4.2) (hc.mono h5) ⟨h3.le, h1.le⟩
    have := hi (h5 hc1) hu hc2
    linarith [hc1.1]
  have hsurj : ∀ w ∈ Ioo 0 R, ∃ t ∈ J, h t = w := fun w hw => by
    obtain ⟨t, ht, he⟩ := (him.symm ▸ mem_image_of_mem σ hw : σ w ∈ β '' J)
    exact ⟨t, ht, hσi (Ioo_subset_Icc_self (hmem t ht).1) (Ioo_subset_Icc_self hw) ((hmem t ht).2.trans he)⟩
  choose! ω hω using hsurj
  have hωh : ∀ t ∈ J, ω (h t) = t := fun t ht => hi (hω _ (hmem t ht).1).1 ht (hω _ (hmem t ht).1).2
  have hωa : StrictAntiOn ω (Ioo 0 R) := by
    intro u hu v hv huv
    by_contra hn
    have := hanti.antitoneOn (hω u hu).1 (hω v hv).1 (not_lt.1 hn)
    rw [(hω u hu).2, (hω v hv).2] at this
    linarith
  refine ⟨ω, hωa, fun w hw => ?_, fun w hw => ⟨(hω w hw).1, ?_⟩, fun t ht => ⟨h t, (hmem t ht).1, hωh t ht⟩, fun δ hδ => ?_⟩
  · have h1 : ContinuousAt (fun w => -ω w) w := by
      refine continuousAt_of_monotoneOn_of_image_mem_nhds (s := Ioo 0 R) (fun u hu v hv huv => neg_le_neg (hωa.antitoneOn hu hv huv))
        (isOpen_Ioo.mem_nhds hw) ?_
      have h2 : (fun w => -ω w) '' Ioo 0 R = Neg.neg ⁻¹' J := by
        ext y
        constructor
        · rintro ⟨u, hu, rfl⟩
          show - -ω u ∈ J
          rw [neg_neg]; exact (hω u hu).1
        · intro hy
          exact ⟨h (-y), (hmem _ hy).1, by show -ω (h (-y)) = y; rw [hωh _ hy, neg_neg]⟩
      rw [h2]
      exact (hJo.preimage continuous_neg).mem_nhds (by show - -ω w ∈ J; rw [neg_neg]; exact (hω w hw).1)
    have h3 : ContinuousAt ω w := h1.neg.congr (Eventually.of_forall fun u => neg_neg (ω u))
    exact h3.continuousWithinAt
  · rw [← (hmem _ (hω w hw).1).2, (hω w hw).2]
  · have h1 : (0 : ℝ) < min δ R / 2 := by have := lt_min hδ hR; linarith
    have h2 : min δ R / 2 ∈ Ioo 0 R := ⟨h1, by have := min_le_right δ R; linarith [lt_min hδ hR]⟩
    refine ⟨ω (min δ R / 2), (hω _ h2).1, fun t ht hlt => ⟨h t, ⟨(hmem t ht).1.1, ?_⟩, (hmem t ht).1.2, hωh t ht⟩⟩
    have h3 := hanti (hω _ h2).1 ht hlt
    rw [(hω _ h2).2] at h3
    linarith [min_le_left δ R]

/-- The ray up to a time is read from the ray up to a later time. -/
theorem clock_lower {V : Window} {γ : Ray} (h : N25_6Fin.Walks V γ) {q q' : ℝ} (hq : q ≤ q') (hq' : q' ∈ Alive V γ) {e : PlaneRay}
    (hc : Ray.atClock V γ q' = e.absolute q') : Ray.atClock V γ q = e.absolute q := by
  have hstep : ∀ i : ℕ, q ≤ Ray.endTime V γ i → (γ i).absolute q = (γ (i + 1)).absolute q := by
    intro i hi
    set τ := (γ (i+1)).exitTime (exhauster V i)
    have he : (γ (i+1)).absolute τ = γ i := (h.cons i).2
    have h1 : q ≤ τ := by
      by_contra! hlt
      have h2 := h.tipLog_succ hi
      have h1 := (h.cons i).1.2.1 τ (hlt.trans_le hi)
      have h2 : ∀ u, (γ i).η u = (γ (i+1)).η (min τ u) := fun u =>
        (congrArg (fun a : PlaneRay => a.η u) he).symm
      apply (h.cons i).1.1
      change (γ i).η (Ray.endTime V γ i) ∈ _
      rw [h2, min_eq_left (hlt.trans_le hi).le, ← min_self τ, ← h2]
      exact h1
    rw [← he, N22_1Fin.absolute_absolute _ h1]
  have hup : ∀ i n : ℕ, i ≤ n → q ≤ Ray.endTime V γ i → (γ i).absolute q = (γ n).absolute q := by
    intro i n hin hi
    induction n, hin using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ih.trans (hstep n (hi.trans (h.past hn).1))
  have hl' := N30_1SelectedCut.selected_level_live hq'
  have hl : Ray.live V γ q := ⟨_, hq.trans hl'⟩
  have hn := N30_1SelectedCut.selected_level_live hl
  have h1 : (γ (sInf {n | q' ≤ Ray.endTime V γ n})).absolute q' = e.absolute q' := hc
  show (γ (sInf {n | q ≤ Ray.endTime V γ n})).absolute q = _
  rw [hup _ _ (Nat.sInf_le (hq.trans hl')) hn, ← N22_1Fin.absolute_absolute _ hq, h1, N22_1Fin.absolute_absolute _ hq]

/-- The logarithm of the ray up to the time `q`. -/
theorem log_clock {V : Window} {γ : Ray} (h : N25_6Fin.Walks V γ) {q t : ℝ} (hq : q ∈ Alive V γ) {e : PlaneRay}
    (hc : Ray.atClock V γ q = e.absolute q) (ht : t ≤ q) : Ray.logPath V γ t = e.tipLog t := by
  unfold Ray.logPath
  rw [clock_lower h ht hq hc, N29_1.tipLog_absolute le_rfl]

/-- A continuous logarithm whose exponentials have ratios near one turns by less than `π`. -/
theorem osc_small {J : Set ℝ} (hJ : IsPreconnected J) {v : ℝ → ℂ} (hv : ContinuousOn v J)
    (hr : ∀ t ∈ J, ∀ u ∈ J, ‖Complex.exp (v t - v u) - 1‖ < 1) : ∀ t ∈ J, ∀ u ∈ J, |(v t - v u).im| < π / 2 := by
  intro t ht u hu
  have hcos : ∀ w ∈ J, 0 < Real.cos (v w - v u).im := fun w hw => by
    have h1 := (Complex.abs_re_le_norm _).trans_lt (hr w hw u hu)
    rw [Complex.sub_re, Complex.one_re, Complex.exp_re] at h1
    have h2 := (abs_lt.1 h1).1
    exact (pos_iff_pos_of_mul_pos (show 0 < Real.exp (v w - v u).re * Real.cos (v w - v u).im by linarith)).1 (Real.exp_pos _)
  have hc : ContinuousOn (fun w => (v w - v u).im) J := Complex.continuous_im.comp_continuousOn (hv.sub continuousOn_const)
  have hS := (hJ.image _ hc).ordConnected
  have h0 : (0 : ℝ) ∈ (fun w => (v w - v u).im) '' J := ⟨u, hu, by simp⟩
  have ht' : (v t - v u).im ∈ (fun w => (v w - v u).im) '' J := ⟨t, ht, rfl⟩
  by_contra hn
  push Not at hn
  rcases le_total 0 (v t - v u).im with h | h
  · rw [abs_of_nonneg h] at hn
    obtain ⟨w, hw, h2⟩ := hS.out h0 ht' ⟨by positivity, hn⟩
    have := hcos w hw
    simp only at h2
    rw [h2, Real.cos_pi_div_two] at this
    exact lt_irrefl _ this
  · rw [abs_of_nonpos h] at hn
    obtain ⟨w, hw, h2⟩ := hS.out ht' h0 (show -(π / 2) ∈ Icc _ _ from ⟨by linarith, by linarith [Real.pi_pos]⟩)
    have := hcos w hw
    simp only at h2
    rw [h2, Real.cos_neg, Real.cos_pi_div_two] at this
    exact lt_irrefl _ this

end IGBlueprint.Lib.N27_6Fin
