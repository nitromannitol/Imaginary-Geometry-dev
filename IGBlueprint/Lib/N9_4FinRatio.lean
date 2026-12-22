import IGBlueprint.Lib.N9_4FinRat

/-!
# Node 9.4: the side derivative near the ends depends on the end stubs only

`ratio_zero`: the quotient of the side derivatives of two paths with the same initial stub tends to one
at the start.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint IGBlueprint.Lib.N7_3Fin IGBlueprint.Lib.N9_3Fin
open IGBlueprint.Lib.N7_2Fin (Nrm gS pk)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {c c' : Curve} {s : Side}

/-- **The quotient of the side derivatives tends to one at the start.** -/
theorem ratio_zero (hM : Middle c) (hM' : Middle c') (hn : Nrm c s) (hn' : Nrm c' s)
    (hsame : ∀ᶠ p in 𝓝 (pt 0), (p ∈ c.trace → p ∈ c'.trace) ∧ (p ∈ c'.trace → p ∈ c.trace)) :
    Tendsto (fun x => sideD c x / sideD c' x) (𝓝[s.ray] 0) (𝓝 1) := by
  obtain ⟨δ, G, hδ, hGd, hGi, hG0, hG⟩ := transfer (s := s) hM hM' hsame
  have hE := (middle_opp hM s).emb
  have hE' := (middle_opp hM' s).emb
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  -- the reading of the ray is continuous at the start
  have hg0 : Tendsto (gS c s) (𝓝[s.ray] 0) (𝓝 0) := by
    have h1 : ContinuousOn (InverseOn (incident c s.sign).chart (closure half))
        ((incident c s.sign).chart '' closure half) := by
      refine inv_cont hK hE.cont ?_ ?_ fun x hx => N6_4Fin.inverseOn_eq hE.inj hx
      · rintro _ ⟨x, hx, rfl⟩; rw [N6_4Fin.inverseOn_eq hE.inj hx]; exact hx
      · rintro _ ⟨x, hx, rfl⟩; rw [N6_4Fin.inverseOn_eq hE.inj hx]
    have h2 : Tendsto (fun x : ℝ => realPt x) (𝓝[s.ray] 0)
        (𝓝[(incident c s.sign).chart '' closure half] (realPt 0)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(N8_1Fin.continuous_realPt.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨_, realPt_mem _, (hn.inv x hx).2⟩
    have h0 : (incident c s.sign).chart (realPt 0) = realPt 0 := hn.chart0
    have h3 := (h1 _ ⟨_, realPt_mem 0, h0⟩).tendsto.comp h2
    have h4 : InverseOn (incident c s.sign).chart (closure half) (realPt 0) = realPt 0 := by
      conv_lhs => rw [← h0]
      exact N6_4Fin.inverseOn_eq hE.inj (realPt_mem 0)
    rw [h4] at h3
    refine N8_1Fin.tendsto_realPt (h3.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    show InverseOn _ _ (realPt x) = realPt (gS c s x)
    conv_lhs => rw [← (hn.inv x hx).2]
    exact N6_4Fin.inverseOn_eq hE.inj (realPt_mem _)
  -- the real function behind the change of charts
  have hbn : ball ((0 : ℝ) : ℂ) δ ∈ 𝓝 ((0 : ℝ) : ℂ) := ball_mem_nhds _ hδ
  have hrd : ∀ y : ℝ, |y| < δ → HasDerivAt (fun y : ℝ => (G y).re) (deriv G y).re y := fun y hy => by
    have h1 : (y : ℂ) ∈ ball ((0 : ℝ) : ℂ) δ := by
      rw [mem_ball, Complex.ofReal_zero, dist_zero_right, Complex.norm_real]; exact hy
    exact ((hGd.differentiableAt (isOpen_ball.mem_nhds h1)).hasDerivAt).real_of_complex
  have hyin : ∀ᶠ x in 𝓝[s.ray] (0 : ℝ), |gS c s x| < δ := by
    have h1 := hg0.abs
    rw [abs_zero] at h1
    exact h1.eventually (gt_mem_nhds hδ)
  -- the second reading
  have hrel : ∀ x ∈ s.ray, |gS c s x| < δ → gS c' s x = (G (gS c s x)).re := fun x hx hxδ => by
    obtain ⟨h1, h2⟩ := hG _ hxδ
    have h3 : (G (gS c s x)) = (((G (gS c s x)).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1])
    have h4 : (incident c' s.sign).chart (realPt (G (gS c s x)).re) =
        (incident c' s.sign).chart (realPt (gS c' s x)) := by
      have h5 : (incident c' s.sign).chart (realPt (gS c' s x)) = realPt x := (hn'.inv x hx).2
      rw [h5]
      show (incident c' s.sign).chart (pt (((G (gS c s x)).re : ℝ) : ℂ)) = _
      rw [← h3, h2]
      exact (hn.inv x hx).2
    exact (realPt_inj (hE'.inj (realPt_mem _) (realPt_mem _) h4)).symm
  have hd0 : deriv G 0 ≠ 0 := by
    have := QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn isOpen_ball hGd hGi (mem_ball_self hδ)
    rwa [Complex.ofReal_zero] at this
  have hdi : (deriv G 0).im = 0 := by
    have h1 : HasDerivAt (fun y : ℝ => G y) (deriv G 0) 0 := by
      have h2 := (hGd.differentiableAt hbn).hasDerivAt
      rw [Complex.ofReal_zero] at h2
      exact HasDerivAt.comp_ofReal (z := 0) (by rw [Complex.ofReal_zero]; exact h2)
    have h3 : HasDerivAt (fun y : ℝ => (G y).im) (deriv G 0).im 0 :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
    have h4 : (fun y : ℝ => (G y).im) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with y hy
      exact (hG y (by simpa using hy)).1
    exact (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_const _ _)
  set D : ℝ := (deriv G 0).re with hD
  have hD0 : D ≠ 0 := fun e => hd0 (Complex.ext e hdi)
  have hrd0 : HasDerivAt (fun y : ℝ => (G y).re) D 0 := by
    have := hrd 0 (by simpa using hδ)
    rwa [Complex.ofReal_zero] at this
  have hslope : Tendsto (fun y : ℝ => (G y).re / y) (𝓝[≠] 0) (𝓝 D) := by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hrd0
    refine h1.congr fun y => ?_
    simp only [zero_add, Complex.ofReal_zero, hG0, Complex.zero_re, sub_zero, smul_eq_mul]
    rw [inv_mul_eq_div]
  have hDc : Tendsto (fun y : ℝ => (deriv G y).re) (𝓝 0) (𝓝 D) := by
    have h1 : ContinuousAt (deriv G) ((0 : ℝ) : ℂ) :=
      ((hGd.deriv isOpen_ball).differentiableAt hbn).continuousAt
    have h2 : Tendsto (fun y : ℝ => deriv G y) (𝓝 0) (𝓝 (deriv G ((0 : ℝ) : ℂ))) :=
      h1.tendsto.comp (Complex.continuous_ofReal.tendsto 0)
    rw [Complex.ofReal_zero] at h2
    exact (Complex.continuous_re.tendsto _).comp h2
  -- the quotient near the start
  have hkey : ∀ᶠ x in 𝓝[s.ray] (0 : ℝ), 0 < (deriv G (gS c s x)).re ∧
      sideD c x / sideD c' x = |(G (gS c s x)).re / gS c s x| / (deriv G (gS c s x)).re := by
    filter_upwards [hyin, self_mem_nhdsWithin] with x hxδ hx
    set u := gS c s x with hu
    have hu0 : u ≠ 0 := N7_2Fin.ray_ne (hn.inv x hx).1
    have hv0 : gS c' s x ≠ 0 := N7_2Fin.ray_ne (hn'.inv x hx).1
    have hx0 : x ≠ 0 := N7_2Fin.ray_ne hx
    obtain ⟨d, hd, hdd⟩ := hn.hasDeriv hx
    have hev : gS c' s =ᶠ[𝓝 x] fun y => (G (gS c s y)).re := by
      have h1 : ∀ᶠ y in 𝓝 x, |gS c s y| < δ :=
        (hdd.continuousAt.abs.eventually (gt_mem_nhds hxδ))
      filter_upwards [h1, (N7_2Fin.ray_open s).mem_nhds hx] with y h2 h3 using hrel y h3 h2
    have hd' : HasDerivAt (gS c' s) ((deriv G u).re * d) x :=
      (HasDerivAt.comp (h₂ := fun y : ℝ => (G y).re) x (hrd u hxδ) hdd).congr_of_eventuallyEq hev
    have hpos := hn'.der hx
    rw [hd'.deriv] at hpos
    have hDu : 0 < (deriv G u).re := (pos_iff_pos_of_mul_pos hpos).2 hd
    refine ⟨hDu, ?_⟩
    rw [hn.dEq hx, hn'.dEq hx, hdd.deriv, hd'.deriv, hrel x hx hxδ, ← hu, abs_div]
    have hv1 : |(G u).re| ≠ 0 := by rw [← hrel x hx hxδ]; exact abs_ne_zero.2 hv0
    have := abs_ne_zero.2 hx0
    have := abs_ne_zero.2 hu0
    have := hDu.ne'
    have := hd.ne'
    field_simp
  have hgn : Tendsto (gS c s) (𝓝[s.ray] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hg0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx using N7_2Fin.ray_ne (hn.inv x hx).1
  have t1 := (hslope.comp hgn).abs
  have t2 := hDc.comp hg0
  have hDpos : 0 < D := by
    have hne : (𝓝[s.ray] (0 : ℝ)).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ⟨s.sign * (ε / 2), ?_, ?_⟩)
      · show 0 < s.sign * (s.sign * (ε / 2)); rw [← mul_assoc, sign_sq]; linarith
      · rw [dist_zero_left, Real.norm_eq_abs, abs_mul, N6_5Fin.abs_sign, one_mul, abs_of_pos (by linarith)]
        linarith
    exact lt_of_le_of_ne (ge_of_tendsto t2 (hkey.mono fun x hx => hx.1.le)) hD0.symm
  have t3 := t1.div t2 hD0
  rw [abs_of_pos hDpos, div_self hD0] at t3
  exact t3.congr' (hkey.mono fun x hx => hx.2.symm)

/-- The exchange of the ends preserves middle paths. -/
theorem middle_ends (hM : Middle c) : Middle (changeEnds c) := by
  have hs := N6_6Pocket.simple_changeEnds hM.2.1
  refine ⟨⟨?_, ?_, N17_2Ends.trace_changeEnds_subset hM.1.2.2⟩, hs, ?_⟩
  · rw [N17_2Ends.start_changeEnds, hM.1.2.1, N17_2Ends.exchange_pole]
  · rw [N17_2Ends.finish_changeEnds, hM.1.1, N7_1C.exchange_zero]
  · intro p hp
    rw [openTrace_simple hs, N6_6Pocket.trace_changeEnds, N17_2Ends.start_changeEnds,
      N17_2Ends.finish_changeEnds] at hp
    obtain ⟨⟨q, hq, rfl⟩, h2⟩ := hp
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h2
    have h3 : q ∈ c.openTrace := by
      rw [openTrace_simple hM.2.1]
      refine ⟨hq, ?_⟩
      rintro (h | h)
      · exact h2.2 (by rw [h])
      · exact h2.1 (by rw [h])
    exact N17_2Raw.mapsTo_exchange_half (hM.2.2 h3)

theorem same_ends {q : Sph}
    (h : ∀ᶠ p in 𝓝 (exchange q), (p ∈ c.trace → p ∈ c'.trace) ∧ (p ∈ c'.trace → p ∈ c.trace)) :
    ∀ᶠ p in 𝓝 q, (p ∈ (changeEnds c).trace → p ∈ (changeEnds c').trace) ∧
      (p ∈ (changeEnds c').trace → p ∈ (changeEnds c).trace) := by
  have hex : ∀ {d : Curve} {p : Sph}, p ∈ (changeEnds d).trace ↔ exchange p ∈ d.trace := fun {d p} => by
    rw [N6_6Pocket.trace_changeEnds]
    exact ⟨by rintro ⟨q, hq, rfl⟩; rwa [N3_2.exchange_exchange], fun h => ⟨_, h, N3_2.exchange_exchange p⟩⟩
  filter_upwards [(N17_2Rev.continuous_exchange.tendsto q).eventually h] with p hp
  rwa [hex, hex]

/-- **At the far end.** -/
theorem ratio_top (hM : Middle c) (hM' : Middle c') (hn : Nrm c s) (hn' : Nrm c' s)
    (hsame : ∀ᶠ p in 𝓝 pole, (p ∈ c.trace → p ∈ c'.trace) ∧ (p ∈ c'.trace → p ∈ c.trace))
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ s.ray) (hl : Tendsto (fun n => |x n|) atTop atTop) :
    Tendsto (fun n => sideD c (x n) / sideD c' (x n)) atTop (𝓝 1) := by
  have h0 : exchange (pt 0) = pole := N7_1C.exchange_zero
  have h1 := ratio_zero (middle_ends hM) (middle_ends hM') (hn.turn hM.2.1 hM.1).1
    (hn'.turn hM'.2.1 hM'.1).1 (same_ends (q := pt 0) (by rwa [h0]))
  have h2 : Tendsto (fun n => -(x n)⁻¹) atTop (𝓝[s.opp.ray] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => N7_2Fin.neg_inv_ray (hx n)⟩
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 ?_
    refine (tendsto_inv_atTop_zero.comp hl).congr fun n => ?_
    simp [abs_inv]
  refine (h1.comp h2).congr fun n => ?_
  show sideD (changeEnds c) (-(x n)⁻¹) / sideD (changeEnds c') (-(x n)⁻¹) = _
  rw [hn.turn_d hM.2.1 hM.1 (hx n), hn'.turn_d hM'.2.1 hM'.1 (hx n)]

/-- **At the near end.** -/
theorem ratio_bot (hM : Middle c) (hM' : Middle c') (hn : Nrm c s) (hn' : Nrm c' s)
    (hsame : ∀ᶠ p in 𝓝 (pt 0), (p ∈ c.trace → p ∈ c'.trace) ∧ (p ∈ c'.trace → p ∈ c.trace))
    {x : ℕ → ℝ} (hx : ∀ n, x n ∈ s.ray) (hl : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n => sideD c (x n) / sideD c' (x n)) atTop (𝓝 1) :=
  (ratio_zero hM hM' hn hn' hsame).comp (tendsto_nhdsWithin_iff.2 ⟨hl, .of_forall hx⟩)

end IGBlueprint.Lib.N9_4Fin
