import IGBlueprint.Lib.N11_4ChartChange
import IGBlueprint.Lib.N14_1FinTrcFwdEmb
import IGBlueprint.Lib.N4_2Reflect

/-!
# Node 11.4: the change of charts along the line, near one point

`monotoneOn_of_upper`: a map of a half disc which is real on the line and sends the half disc up increases on the line.
`exists_line`: where the chart `g` stays in the region of the chart `f`, the change of charts is a continuous increasing map of an interval of the line.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.N11_4Rmt

open IGBlueprint IGBlueprint.Lib.N11_4
open IGBlueprint.Lib.N14_1FinTrcFwd (real_closed real_not pole_not half_cases)

theorem monotoneOn_of_upper {f : ℂ → ℂ} {c δ : ℝ}
    (hc : ContinuousOn f (ball (c : ℂ) δ ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball (c : ℂ) δ ∩ {z | 0 < z.im}))
    (hr : ∀ z ∈ ball (c : ℂ) δ, z.im = 0 → (f z).im = 0)
    (hu : ∀ z ∈ ball (c : ℂ) δ, 0 < z.im → 0 < (f z).im) :
    MonotoneOn (fun t : ℝ => (f t).re) (Ioo (c - δ) (c + δ)) := by
  obtain ⟨g, hg, hgf⟩ := N4_2.reflection f c δ hc hd hr
  set h : ℝ → ℝ := fun t => (f t).re with hh
  have hmem : ∀ t ∈ Ioo (c - δ) (c + δ), (t : ℂ) ∈ ball (c : ℂ) δ := by
    intro t ht
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hgr : ∀ t ∈ Ioo (c - δ) (c + δ), g t = f t := fun t ht => hgf _ (hmem t ht) (by simp)
  have hder : ∀ t ∈ Ioo (c - δ) (c + δ), HasDerivAt h (deriv g t).re t := by
    intro t ht
    have h1 : HasDerivAt g (deriv g t) t :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
    refine h1.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu'
    rw [hh]
    exact congrArg re (hgr u hu').symm
  have hcont : ContinuousOn h (Ioo (c - δ) (c + δ)) := fun t ht =>
    (hder t ht).continuousAt.continuousWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) hcont ?_ ?_
  · rw [interior_Ioo]; exact fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  rw [interior_Ioo]
  intro t ht
  rw [(hder t ht).deriv]
  by_contra hcon
  have hneg : (deriv g t).re < 0 := not_le.1 hcon
  have h1 : HasDerivAt g (deriv g t) t :=
    (hg.differentiableAt (isOpen_ball.mem_nhds (hmem t ht))).hasDerivAt
  have h2 : HasDerivAt (fun e : ℝ => (t : ℂ) + e * I) I 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (t : ℂ)
    simpa using this
  have h3 : HasDerivAt (fun e : ℝ => (g ((t : ℂ) + e * I)).im) (deriv g t).re 0 := by
    have h1' : HasDerivAt g (deriv g t) ((t : ℂ) + ((0 : ℝ) : ℂ) * I) := by
      simpa using h1
    have h4 := h1'.comp (0 : ℝ) h2
    have h5 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
    simpa [Function.comp_def, mul_im] using h5
  have hg0 : (g t).im = 0 := by
    rw [hgr t ht]
    exact hr _ (hmem t ht) (by simp)
  have h6 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), (g ((t : ℂ) + e * I)).im < 0 := by
    have := h3.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with e he hpos
    have hpos' : (0 : ℝ) < e := hpos
    simp only [zero_add, ofReal_zero, zero_mul, add_zero, hg0, sub_zero, smul_eq_mul] at he
    by_contra hcon
    exact absurd he (not_lt.2 (mul_nonneg (inv_nonneg.2 hpos'.le) (not_lt.1 hcon)))
  have h7 : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), (t : ℂ) + e * I ∈ ball (c : ℂ) δ := by
    have hct : Continuous fun e : ℝ => (t : ℂ) + e * I := by fun_prop
    refine nhdsWithin_le_nhds (hct.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds ?_))
    simpa using hmem t ht
  obtain ⟨e, he1, he2, he3⟩ := (h6.and (h7.and self_mem_nhdsWithin)).exists
  have hpos : 0 < ((t : ℂ) + e * I).im := by simpa using he3
  rw [hgf _ he2 hpos.le] at he1
  exact lt_asymm he1 (hu _ he2 hpos)

theorem pt_value {q : Sph} (hq : q ≠ pole) : pt (value q) = q := by
  induction q using OnePoint.rec with
  | infty => exact absurd rfl hq
  | coe z => rfl

theorem mem_half {w : ℂ} (h : pt w ∈ half) : 0 < w.im := by
  obtain ⟨v, hv, e⟩ := h
  exact OnePoint.coe_injective e ▸ hv

/-- **The change of charts on the line.** -/
theorem exists_line {f g : SphereMap} {U V : Region} (hf : Extended f half U) (hU : U ⊆ half) (hg : Extended g half V) (hV : V ⊆ half)
    {x : ℝ} (hloc : ∀ᶠ z in 𝓝[half] (realPt x), g z ∈ U) (hb : ∀ᶠ t in 𝓝 x, g (realPt t) ∉ U) (hp : f pole ≠ g (realPt x)) :
    ∃ ε > 0, ∃ T : ℝ → ℝ, ContinuousOn T (Ioo (x - ε) (x + ε)) ∧ MonotoneOn T (Ioo (x - ε) (x + ε)) ∧
      (∀ t ∈ Ioo (x - ε) (x + ε), f (realPt (T t)) = g (realPt t)) ∧
      Tendsto (InverseOn f half ∘ g) (𝓝[half] (realPt x)) (𝓝 (realPt (T x))) := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  have hbij := hf.1.2.2.1
  obtain ⟨δ, hδ, hin, hout⟩ : ∃ δ > 0, (∀ z ∈ ball (x : ℂ) δ, 0 < z.im → g (pt z) ∈ U) ∧ ∀ t ∈ Ioo (x - δ) (x + δ), g (realPt t) ∉ U := by
    obtain ⟨a, ha, h1⟩ := Metric.eventually_nhds_iff_ball.1 (hpt.continuousAt.eventually (eventually_nhdsWithin_iff.1 hloc))
    obtain ⟨b, hb', h2⟩ := Metric.eventually_nhds_iff_ball.1 hb
    refine ⟨min a b, lt_min ha hb', fun z hz hzi => h1 z (ball_subset_ball (min_le_left _ _) hz) ⟨z, hzi, rfl⟩, fun t ht => h2 t ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1, min_le_right a b], by linarith [ht.2, min_le_right a b]⟩
  set S : Set Sph := realPt '' Ioo (x - δ) (x + δ) with hS
  have rmem : ∀ {δ' t : ℝ}, t ∈ Ioo (x - δ') (x + δ') → (t : ℂ) ∈ ball (x : ℂ) δ' := by
    intro δ' t ht
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨φ, hc, he, hm, hmS, hd⟩ := chart_change hf hU hg.2
    (fun z hz => hg.1.2.2.2.2 z hz.1 fun h1 => pole_not (h1 ▸ hV (hg.1.2.2.1.mapsTo hz.1))) (S := S)
    (by rintro _ ⟨t, -, rfl⟩; exact real_closed t) (by
      rintro _ ⟨t, ht, rfl⟩
      refine eventually_nhdsWithin_iff.2 ?_
      filter_upwards [(OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds (mem_image_of_mem pt (rmem ht))]
      rintro _ ⟨z, hz, rfl⟩ hzh
      exact hin z hz (mem_half hzh))
  set Dm : Set Sph := S ∪ (half ∩ g ⁻¹' U) with hDm
  have dom : ∀ z ∈ ball (x : ℂ) δ, 0 ≤ z.im → pt z ∈ Dm := by
    intro z hz hzi
    rcases hzi.lt_or_eq with h | h
    · exact Or.inr ⟨⟨z, h, rfl⟩, hin z hz h⟩
    · refine Or.inl ⟨z.re, ?_, congrArg pt (Complex.ext rfl (by simpa using h))⟩
      have h1 : |z.re - x| < δ := by
        have := (abs_re_le_norm (z - x)).trans_lt (by simpa [dist_eq_norm] using hz)
        simpa using this
      exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
  have hxD : realPt x ∈ Dm := dom x (mem_ball_self hδ) (by simp)
  -- finite near `x`
  obtain ⟨ε, hε, hεδ, hfin⟩ : ∃ ε > 0, ε ≤ δ ∧ ∀ z ∈ ball (x : ℂ) ε, pt z ∈ Dm → φ (pt z) ≠ pole := by
    have h1 : ∀ᶠ q in 𝓝[Dm] (realPt x), φ q ≠ pole :=
      hc _ hxD (isOpen_ne.mem_nhds fun h => hp (by rw [← he hxD]; exact congrArg f h.symm))
    rw [eventually_nhdsWithin_iff] at h1
    obtain ⟨a, ha, h3⟩ := Metric.eventually_nhds_iff_ball.1 (hpt.continuousAt.eventually h1)
    exact ⟨min a δ, lt_min ha hδ, min_le_right _ _, fun z hz hzd => h3 z (ball_subset_ball (min_le_left _ _) hz) hzd⟩
  have dom' : ∀ z ∈ ball (x : ℂ) ε, 0 ≤ z.im → pt z ∈ Dm := fun z hz => dom z (ball_subset_ball hεδ hz)
  set F : ℂ → ℂ := fun z => value (φ (pt z)) with hF
  have hval : ∀ z ∈ ball (x : ℂ) ε, 0 ≤ z.im → pt (F z) = φ (pt z) := fun z hz hzi => pt_value (hfin z hz (dom' z hz hzi))
  have hFc : ContinuousOn F (ball (x : ℂ) ε ∩ {z | 0 ≤ z.im}) := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff.2 ?_
    exact (hc.comp hpt.continuousOn fun z hz => dom' z hz.1 hz.2).congr fun z hz => hval z hz.1 hz.2
  have hFd : DifferentiableOn ℂ F (ball (x : ℂ) ε ∩ {z | 0 < z.im}) := fun z hz =>
    (hd z ⟨⟨z, hz.2, rfl⟩, hin z (ball_subset_ball hεδ hz.1) hz.2⟩).differentiableWithinAt
  have hup : ∀ z ∈ ball (x : ℂ) ε, 0 < z.im → 0 < (F z).im := fun z hz hzi =>
    mem_half (hval z hz hzi.le ▸ hm ⟨⟨z, hzi, rfl⟩, hin z (ball_subset_ball hεδ hz) hzi⟩)
  have sub : ∀ {t : ℝ}, t ∈ Ioo (x - ε) (x + ε) → t ∈ Ioo (x - δ) (x + δ) := fun ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hreal : ∀ t ∈ Ioo (x - ε) (x + ε), φ (realPt t) = realPt (F t).re := by
    intro t ht
    have htS : realPt t ∈ S := mem_image_of_mem _ (sub ht)
    rcases half_cases (hmS htS) with h | h | ⟨y, h⟩
    · refine absurd ?_ (hout t (sub ht))
      have h1 : f (φ (realPt t)) = g (realPt t) := he (Or.inl htS)
      exact h1 ▸ hbij.mapsTo h
    · exact absurd h (hfin t (rmem ht) (Or.inl htS))
    · have h1 : F t = y := by
        show value (φ (realPt t)) = y
        rw [h]; rfl
      rw [h1, h]; rfl
  have hline : ∀ z ∈ ball (x : ℂ) ε, z.im = 0 → z = (z.re : ℂ) ∧ z.re ∈ Ioo (x - ε) (x + ε) := by
    intro z hz hzi
    have h1 : |z.re - x| < ε := by
      have := (abs_re_le_norm (z - x)).trans_lt (by simpa [dist_eq_norm] using hz)
      simpa using this
    exact ⟨Complex.ext rfl (by simpa using hzi), by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
  have hFr : ∀ z ∈ ball (x : ℂ) ε, z.im = 0 → (F z).im = 0 := by
    intro z hz hzi
    obtain ⟨e, h1⟩ := hline z hz hzi
    have h2 : F z = value (φ (realPt z.re)) := by rw [e]; rfl
    rw [h2, hreal _ h1]
    exact ofReal_im _
  have hx : x ∈ Ioo (x - ε) (x + ε) := ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, fun t => (F t).re, ?_, monotoneOn_of_upper hFc hFd hFr hup, fun t ht => ?_, ?_⟩
  · exact continuous_re.comp_continuousOn (hFc.comp continuous_ofReal.continuousOn fun t ht => ⟨rmem ht, by simp⟩)
  · rw [← hreal t ht]
    exact he (Or.inl (mem_image_of_mem _ (sub ht)))
  · show Tendsto _ _ (𝓝 (realPt (F x).re))
    rw [← hreal x hx]
    have h1 : ∀ᶠ z in 𝓝[half] (realPt x), z ∈ half ∩ g ⁻¹' U := by
      filter_upwards [hloc, self_mem_nhdsWithin] with z h1 h2 using ⟨h2, h1⟩
    have h2 : Tendsto φ (𝓝[half] (realPt x)) (𝓝 (φ (realPt x))) :=
      (hc _ hxD).mono_left (nhdsWithin_le_iff.2 (h1.mono fun z hz => Or.inr hz))
    refine h2.congr' ?_
    filter_upwards [h1] with z hz
    have h3 : f (φ z) = g z := he (Or.inr hz)
    have h4 := Classical.epsilon_spec (p := fun y => y ∈ half ∧ f y = g z) ⟨φ z, hm hz, h3⟩
    exact hbij.injOn (hm hz) h4.1 (h3.trans h4.2.symm)

end IGBlueprint.Lib.N11_4Rmt
