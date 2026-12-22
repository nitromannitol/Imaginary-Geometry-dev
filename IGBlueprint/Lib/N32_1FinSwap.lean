import IGBlueprint.Lib.N32_1FinChart

/-!
# Node 32.1: the comparison at a merger

* `side_swap`: if `x` arrives on the side `σ ≥ 0` of a line, then nearby `σ ≤ 0` in the chart of the line gives `σ ≤ 0` in
  the chart of `x`.
* `run_back`: a path which arrives inside the real axis of the chart of `x` has merged with `x` before.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N32_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {x y f : ℝ → ℂ} {z v w : ℂ} {s t : ℝ}

/-- A small step to the side `σ < 0`. -/
theorem step_tendsto (σ : ℝ) (p : ℂ) :
    Tendsto (fun ε : ℝ => p - ((σ * ε : ℝ) : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 p) := by
  have hc : Continuous fun ε : ℝ => p - ((σ * ε : ℝ) : ℂ) * Complex.I := by fun_prop
  have := hc.tendsto 0
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, sub_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem step_im (σ ε : ℝ) (p : ℂ) : (p - ((σ * ε : ℝ) : ℂ) * Complex.I).im = p.im - σ * ε := by
  simp

/-- A point on the negative side of both charts, near the origin. -/
theorem common_side (hf : ProperLine f) (hx : Continuous x) (hm : Mat x (prj z f) s t) {F G : Flattening}
    (hF : F.straight (pass (prj z f)) t) (hG : G.straight (pass x) s) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ q, F.F q ∈ ball (0 : ℂ) ρ ∧ σ * (F.F q).im < 0 ∧ σ * (G.F q).im < 0 := by
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have F0 : F.F (x s) = 0 := by rw [hm.pos]; exact hF.2.1
  obtain ⟨τ, hτ, hg⟩ := germ_of_mat hm
  have e1 := hτ.eventually (straight_mv hF)
  have e2 := (straight_mv hG).filter_mono (nhdsWithin_le_nhds (s := Ioi s))
  have e3 : ∀ᶠ r in 𝓝[>] s, F.F (x r) ∈ ball (0 : ℂ) ρ := nhdsWithin_le_nhds
    ((F.F.continuous.comp hx).continuousAt.preimage_mem_nhds (by
      show ball (0 : ℂ) ρ ∈ 𝓝 (F.F (x s)); rw [F0]; exact ball_mem_nhds _ hρ))
  obtain ⟨r, ⟨⟨⟨hF', hF0⟩, hG', hG0⟩, hρr⟩, hr⟩ :=
    (((e1.and e2).and e3).and (self_mem_nhdsWithin (a := s) (s := Ioi s))).exists
  have hgr := hg r hr
  have hxr : prj z f (τ r) = x r := hgr.pos
  have hs := chart_sides hf hF' ((Germ.symm hgr).straight hG')
  rw [hxr] at hs hF0
  have ht : Tendsto F.F.symm (𝓝 (F.F (x r))) (𝓝 (x r)) := by
    have := F.F.symm.continuous.tendsto (F.F (x r))
    rwa [F.F.symm_apply_apply] at this
  obtain ⟨ε, ⟨h4, h5⟩, h6⟩ := (((step_tendsto σ (F.F (x r))).eventually
    ((ht.eventually hs).and (isOpen_ball.mem_nhds hρr))).and (self_mem_nhdsWithin (a := (0 : ℝ)))).exists
  have h6 : 0 < ε := h6
  set ζ := F.F (x r) - ((σ * ε : ℝ) : ℂ) * Complex.I with hζ
  have hi : ζ.im = -(σ * ε) := by rw [hζ, step_im, hF0, zero_sub]
  rw [mv_apply, mv_apply, F.F.apply_symm_apply, Complex.sub_im ζ, Complex.sub_im (G.F (F.F.symm ζ)), hF0, hG0, sub_zero, sub_zero] at h4
  refine ⟨F.F.symm ζ, by rwa [F.F.apply_symm_apply], ?_, ?_⟩
  · rw [F.F.apply_symm_apply, hi]; nlinarith
  · rcases hσ with rfl | rfl
    · have := h4.2.1 (by rw [hi]; linarith); linarith
    · have := h4.1.1 (by rw [hi]; linarith); linarith

/-- **The comparison of the two charts at the merger.** -/
theorem side_swap (hf : ProperLine f) (hx : Continuous x) (hm : Mat x (prj z f) s t) {F G : Flattening}
    (hF : F.straight (pass (prj z f)) t) (hG : G.straight (pass x) s) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ᶠ r in 𝓝 s, 0 ≤ σ * (F.F (x r)).im) :
    ∀ᶠ q in 𝓝 (x s), σ * (F.F q).im ≤ 0 → σ * (G.F q).im ≤ 0 := by
  have hσ' : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ'
  have F0 : F.F (x s) = 0 := by rw [hm.pos]; exact hF.2.1
  have G0 : G.F (x s) = 0 := hG.2.1
  obtain ⟨η, hη, hax⟩ := axis_arc hx hG h
  have h1 : ∀ᶠ ζ in 𝓝 (0 : ℂ), ‖G.F (F.F.symm ζ)‖ < η := by
    have hc : ContinuousAt (fun ζ => ‖G.F (F.F.symm ζ)‖) 0 :=
      (G.F.continuous.comp F.F.symm.continuous).norm.continuousAt
    refine hc.eventually_lt continuousAt_const ?_
    rw [← F0, F.F.symm_apply_apply, G0, norm_zero]; exact hη
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  let Q : Set ℂ := ball 0 ρ ∩ {ζ | σ * ζ.im < 0}
  have hQc : IsPreconnected Q := by
    refine ((convex_ball (0 : ℂ) ρ).inter ?_).isPreconnected
    exact convex_halfSpace_lt (f := fun ζ : ℂ => σ * ζ.im)
      ⟨fun a b => by simp [mul_add], fun a b => by simp; ring⟩ 0
  let φ : ℂ → ℝ := fun ζ => σ * (G.F (F.F.symm ζ)).im
  have hφ : Continuous φ :=
    continuous_const.mul (Complex.continuous_im.comp (G.F.continuous.comp F.F.symm.continuous))
  have hne : ∀ ζ ∈ Q, φ ζ ≠ 0 := fun ζ hζ h0 => by
    obtain ⟨r, hr, h3, -⟩ := hax _ (hb ζ hζ.1) ((mul_eq_zero.1 h0).resolve_left hσ0)
    have h4 : 0 ≤ σ * (F.F (x r)).im := hr
    rw [h3, F.F.apply_symm_apply] at h4
    exact absurd h4 (not_le.2 hζ.2)
  obtain ⟨q₀, h2, h3, h4⟩ := common_side hf hx hm hF hG hσ hρ
  have hneg : ∀ ζ ∈ Q, φ ζ < 0 := fun ζ hζ => by
    by_contra hcon
    have h5 : φ (F.F q₀) < 0 := by
      show σ * (G.F (F.F.symm (F.F q₀))).im < 0
      rw [F.F.symm_apply_apply]; exact h4
    obtain ⟨ξ, hξ, h6⟩ := hQc.intermediate_value (show F.F q₀ ∈ Q from ⟨h2, h3⟩) hζ hφ.continuousOn
      ⟨h5.le, not_lt.1 hcon⟩
    exact hne ξ hξ h6
  have h5 : ∀ᶠ q in 𝓝 (x s), F.F q ∈ ball (0 : ℂ) ρ := F.F.continuous.continuousAt.preimage_mem_nhds (by
    rw [F0]; exact ball_mem_nhds _ hρ)
  filter_upwards [h5] with q hq hqσ
  have h6 : Tendsto (fun ε : ℝ => φ (F.F q - ((σ * ε : ℝ) : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (φ (F.F q))) :=
    (hφ.tendsto _).comp (step_tendsto σ (F.F q))
  have h7 : φ (F.F q) ≤ 0 := by
    refine le_of_tendsto h6 ?_
    filter_upwards [(step_tendsto σ (F.F q)).eventually (isOpen_ball.mem_nhds hq), self_mem_nhdsWithin] with ε h8 h9
    have h9 : 0 < ε := h9
    refine (hneg _ ⟨h8, ?_⟩).le
    show σ * (F.F q - ((σ * ε : ℝ) : ℂ) * Complex.I).im < 0
    rw [step_im]; nlinarith
  have h8 : φ (F.F q) = σ * (G.F q).im := by
    show σ * (G.F (F.F.symm (F.F q))).im = _
    rw [F.F.symm_apply_apply]
  rwa [h8] at h7

/-- **A path which arrives inside the arc of `x` has merged with it before.** -/
theorem run_back (hx : Ridge x z) (hy : Ridge y w) (hr : ∀ s t, x s = y t → CR x y s t) (h0 : x s = y t)
    {G : Flattening} (hG : G.straight (pass x) s) (h : ∀ᶠ r in 𝓝[<] t, (G.F (y r)).im = 0) :
    ∃ s' < s, ∃ t' < t, Mat x y s' t' := by
  obtain ⟨d, hd, hcx, hix⟩ := hx.arc s
  obtain ⟨d', hd', hcy, hiy⟩ := hy.arc t
  have G0 : G.F (y t) = 0 := by rw [← h0]; exact hG.2.1
  obtain ⟨η, hη, hax⟩ := axis_arc hx.cont hG (Icc_mem_nhds (by linarith : s - d < s) (by linarith : s < s + d))
  have h1 : ∀ᶠ r in 𝓝[<] t, ‖G.F (y r)‖ < η := nhdsWithin_le_nhds
    ((G.F.continuous.comp hy.cont).norm.continuousAt.eventually_lt continuousAt_const (by
      show ‖G.F (y t)‖ < η; rw [G0, norm_zero]; exact hη))
  obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h.and h1)
  have ha : a < t := ha
  set m := (max a (t - d') + t) / 2 with hmd
  have hm0 : max a (t - d') < t := max_lt ha (by linarith)
  have hm : m < t := by rw [hmd]; linarith
  have hma : max a (t - d') < m := by rw [hmd]; linarith
  have hma1 : a < m := (le_max_left _ _).trans_lt hma
  have hma2 : t - d' < m := (le_max_right _ _).trans_lt hma
  have hI : ∀ r ∈ Icc m t, (G.F (y r)).im = 0 ∧ ‖G.F (y r)‖ < η := fun r hr => by
    rcases hr.2.lt_or_eq with h2 | rfl
    · exact hsub ⟨hma1.trans_le hr.1, h2⟩
    · rw [G0, norm_zero]; exact ⟨rfl, hη⟩
  have hin : Icc m t ⊆ Icc (t - d') (t + d') := fun r hr => ⟨hma2.le.trans hr.1, by linarith [hr.2]⟩
  let φ : ℝ → ℝ := fun r => (G.F (y r)).re
  have hφ : Continuous φ := Complex.continuous_re.comp (G.F.continuous.comp hy.cont)
  have hne : ∀ r ∈ Ico m t, φ r ≠ 0 := fun r hr h2 => by
    have h3 : G.F (y r) = G.F (y t) := by
      rw [G0]; exact Complex.ext h2 (hI r ⟨hr.1, hr.2.le⟩).1
    exact hr.2.ne (hiy (hin ⟨hr.1, hr.2.le⟩) (hin ⟨hm.le, le_rfl⟩) (G.F.injective h3))
  have hsgn : (∀ r ∈ Ico m t, φ r < 0) ∨ ∀ r ∈ Ico m t, 0 < φ r := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨p, hp, h2⟩, q, hq, h3⟩ := hcon
    obtain ⟨r, hr, h4⟩ := isPreconnected_Ico.intermediate_value hq hp hφ.continuousOn ⟨h3, h2⟩
    exact hne r hr h4
  have hnn : ∀ u : ℝ → ℂ, neg (neg u) = u := fun u => by funext r; simp [neg]
  have hnm : ∀ r ∈ Icc (-t) (-m), -r ∈ Icc m t := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have cy : ContinuousOn (neg y) (Icc (-t) (-m)) := (hy.cont.comp continuous_neg).continuousOn
  have iy : InjOn (neg y) (Icc (-t) (-m)) := fun p hp q hq he =>
    neg_injective (hiy (hin (hnm p hp)) (hin (hnm q hq)) he)
  rcases hsgn with hs | hs
  · have h2 : ∀ r ∈ Icc (-t) (-m), ∃ q ∈ Icc (-s) (-(s - d)), neg x q = neg y r := fun r hr => by
      rcases (hnm r hr).2.lt_or_eq with h3 | h3
      · obtain ⟨q, hq, h4, h5, -⟩ := hax _ (hI _ (hnm r hr)).2 (hI _ (hnm r hr)).1
        have h6 := h5 (hs _ ⟨(hnm r hr).1, h3⟩)
        exact ⟨-q, ⟨by linarith, by linarith [hq.1]⟩, by simpa [neg] using h4⟩
      · refine ⟨-s, ⟨le_rfl, by linarith⟩, ?_⟩
        show x (- -s) = y (-r)
        rw [neg_neg, h3, h0]
    obtain ⟨σ, c1, c2, c3, -, c5⟩ := follow_of_subset (α := neg y) (β := neg x) (by linarith : -t < -m)
      (by linarith : -s ≤ -(s - d)) cy (hx.cont.comp continuous_neg).continuousOn iy
      (fun p hp q hq he => neg_injective (hix ⟨by linarith [hp.2], by linarith [hp.1]⟩
        ⟨by linarith [hq.2], by linarith [hq.1]⟩ he)) (by simp [neg, h0]) h2
    have h3 := fol_neg (⟨c1, c2, c5⟩ : Fol (neg y) (neg x) (-t) (-m) σ)
    rw [hnn, hnn, neg_neg, neg_neg] at h3
    have h4 : Co y x m (-σ (-m)) := ⟨t, hm, fun r => -σ (-r), rfl, h3⟩
    have h5 := c2 ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : -t < -m)
    exact ⟨-σ (-m), by linarith, m, hm, mat_of_rule hx hy hr h4.symm⟩
  · have h2 : ∀ r ∈ Icc (-t) (-m), ∃ q ∈ Icc s (s + d), x q = neg y r := fun r hr => by
      rcases (hnm r hr).2.lt_or_eq with h3 | h3
      · obtain ⟨q, hq, h4, -, h5⟩ := hax _ (hI _ (hnm r hr)).2 (hI _ (hnm r hr)).1
        have h6 := h5 (hs _ ⟨(hnm r hr).1, h3⟩)
        exact ⟨q, ⟨h6.le, hq.2⟩, h4⟩
      · refine ⟨s, ⟨le_rfl, by linarith⟩, ?_⟩
        show x s = y (-r)
        rw [h3, h0]
    obtain ⟨σ, c1, c2, c3, -, c5⟩ := follow_of_subset (α := neg y) (β := x) (by linarith : -t < -m)
      (by linarith : s ≤ s + d) cy hx.cont.continuousOn iy
      (hix.mono (Icc_subset_Icc (by linarith) le_rfl)) (by simp [neg, h0]) h2
    exact absurd (Co.symm ⟨-m, by linarith, σ, c3, c1, c2, c5⟩) (hr s t h0).norev

end IGBlueprint.Lib.N32_1Fin
