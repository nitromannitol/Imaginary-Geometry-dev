import IGBlueprint.Lib.N14_1Given

/-!
# Node 14.1: the conditional law of the right path given the left path

Mirror of cards 143 and 144 for the right ray.

* `chart_right_real`, `localCoord_right`, `right_strictMono_of`, `right_strictMono_Ioi`,
  `reaches_upper_right`: a strip chart whose right bank is the right ray increases there and
  reaches into `ℍ` next to it (Schwarz reflection across `(0, 2)`).
* `region_eq_pocket_side`: the side-generic form of `region_eq_pocket`.
* `isBetween_pocket_right`, `betweenChart_right`, `betweenChart_strip_right`.
* `pmR`, `abs_pmR_le`, `pmR_mono`, `ordered_rechart_right`, `cum_rechart_right`.
* **`holder_eq_shoreLaw_right`** and **`pair_given_right`**: the right clause of `Bichord` for the
  pair of flow lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

section ChartR

variable {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
  (hbr : bank f .right = Side.right.physicalRay)

include hbr in
theorem chart_right_real {t : ℝ} (ht : 0 < t) : ∃ s : ℝ, 0 < s ∧ f (realPt t) = realPt s := by
  have hmem : f (realPt t) ∈ bank f .right :=
    ⟨realPt t, ⟨t, show 0 < Side.right.sign * t by simp [Side.sign]; linarith, rfl⟩, rfl⟩
  rw [hbr] at hmem
  obtain ⟨s, hs, he⟩ := hmem
  refine ⟨s, ?_, he.symm⟩
  have : 0 < 1 * s := hs
  linarith

include hf hbr in
theorem localCoord_right {t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ, 0 < s ∧ localCoord f t = s ∧ f (realPt t) = realPt s := by
  obtain ⟨s, hs, he⟩ := chart_right_real hbr ht
  refine ⟨s, hs, ?_, he⟩
  show value (f (pt (t : ℂ))) = s
  have : f (pt (t : ℂ)) = realPt s := he
  rw [this]
  rfl

include hf hbr in
/-- **The chart increases along the right ray** (on `(0, c)` for `c > 1`). -/
theorem right_strictMono_of (c : ℝ) (hc1 : 1 < c) :
    StrictMonoOn (fun t : ℝ => (localCoord f t).re) (Ioo 0 c) := by
  set φ := fun t : ℝ => (localCoord f t).re with hφ
  have hne : ∀ t : ℝ, 0 < t → f (pt (t : ℂ)) ≠ pole := fun t ht => by
    obtain ⟨s, -, -, he⟩ := localCoord_right hf hbr ht
    show f (realPt t) ≠ pole
    rw [he]
    exact OnePoint.coe_ne_infty _
  have hcont : ∀ t : ℝ, 0 < t → ContinuousAt φ t := fun t ht => by
    have h := continuousWithinAt_localCoord hf (z := t) (by simp) (hne t ht)
    exact Complex.continuous_re.continuousAt.comp (tendsto_ofReal_within hf h)
  have hc : ContinuousOn φ (Ioo 0 c) := fun t ht => (hcont t ht.1).continuousWithinAt
  have hi : InjOn φ (Ioo 0 c) := by
    intro t1 ht1 t2 ht2 he
    obtain ⟨s1, -, h1, e1⟩ := localCoord_right hf hbr ht1.1
    obtain ⟨s2, -, h2, e2⟩ := localCoord_right hf hbr ht2.1
    have hs : s1 = s2 := by
      have := he
      simp only [hφ, h1, h2, Complex.ofReal_re] at this
      exact this
    have : f (realPt t1) = f (realPt t2) := by rw [e1, e2, hs]
    have := hf.2 (N9_8.realPt_mem_closure_half t1) (N9_8.realPt_mem_closure_half t2) this
    exact Complex.ofReal_injective (OnePoint.coe_injective this)
  rcases hc.strictMonoOn_of_injOn_Ioo (by linarith) hi with h | h
  · exact h
  · exfalso
    have hlim : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
      have hne0 : f (pt 0) ≠ pole := by
        rw [hf.1.2.1]
        exact OnePoint.coe_ne_infty _
      have h0 := continuousWithinAt_localCoord hf (z := 0) (by simp) hne0
      rw [ContinuousWithinAt, localCoord_zero hf] at h0
      have := (Complex.continuous_re.tendsto 0).comp
        (tendsto_ofReal_within hf (x := 0) (by simpa using h0))
      exact this.mono_left nhdsWithin_le_nhds
    have hm1 : 0 < φ 1 := by
      obtain ⟨s, hs, h1, -⟩ := localCoord_right hf hbr (t := 1) (by norm_num)
      simp only [hφ, h1, Complex.ofReal_re]
      exact hs
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ 1 ≤ φ t := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact (h ⟨ht.1, by linarith [ht.2]⟩ ⟨by norm_num, by linarith⟩ ht.2).le
    have := ge_of_tendsto hlim hev
    linarith

include hf hbr in
/-- **The chart increases along the whole right ray.** -/
theorem right_strictMono_Ioi : StrictMonoOn (fun t : ℝ => (localCoord f t).re) (Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  exact right_strictMono_of hf hbr (y + 2) (by linarith)
    ⟨hx', by linarith⟩ ⟨hy', by linarith⟩ hxy

theorem ball_real_r {z : ℂ} (hz : z ∈ Metric.ball ((1 : ℝ) : ℂ) 1) (him : z.im = 0) :
    z.re ∈ Ioo (0 : ℝ) 2 ∧ z = (z.re : ℂ) := by
  have h1 : |z.re - 1| < 1 := by
    have := Complex.abs_re_le_norm (z - ((1 : ℝ) : ℂ))
    rw [Metric.mem_ball, dist_eq_norm] at hz
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  rw [abs_lt] at h1
  exact ⟨⟨by linarith, by linarith⟩, Complex.ext (by simp) (by simp [him])⟩

theorem real_mem_ball_r {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) :
    (t : ℂ) ∈ Metric.ball ((1 : ℝ) : ℂ) 1 := by
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_lt]
  constructor <;> linarith [ht.1, ht.2]

include hf hbr in
/-- **The region reaches into `ℍ` along the right ray.** -/
theorem reaches_upper_right :
    ∃ y : ℝ, 0 < y ∧ ∀ ρ > 0, ∃ w ∈ Metric.ball (y : ℂ) ρ, 0 < w.im ∧ pt w ∈ U := by
  set F := localCoord f with hF
  set B := Metric.ball ((1 : ℝ) : ℂ) 1 with hB
  have hdiff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z := fun z hz =>
    hf.1.1.1.2.2.2.2 z (N17_2Chart.mem_half.2 hz) (chart_ne_pole_of_im hf hz)
  have hne : ∀ z ∈ B, 0 ≤ z.im → f (pt z) ≠ pole := by
    intro z hzB hz
    rcases hz.lt_or_eq with h | h
    · exact chart_ne_pole_of_im hf h
    · obtain ⟨hre, he⟩ := ball_real_r hzB h.symm
      obtain ⟨s, -, -, hs⟩ := localCoord_right hf hbr hre.1
      rw [he]
      show f (realPt z.re) ≠ pole
      rw [hs]
      exact OnePoint.coe_ne_infty _
  have hd : DifferentiableOn ℂ F (QuantumZipper.H ∩ B) := fun z hz =>
    (hdiff z hz.1).differentiableWithinAt
  have hc : ContinuousOn F (QuantumZipper.Hbar ∩ B) := fun z hz =>
    (continuousWithinAt_localCoord hf hz.1 (hne z hz.2 hz.1)).mono fun w hw => hw.1
  have hreal : ∀ z ∈ B, z.im = 0 → (F z).im = 0 := by
    intro z hzB h
    obtain ⟨hre, he⟩ := ball_real_r hzB h
    obtain ⟨s, -, hs, -⟩ := localCoord_right hf hbr hre.1
    rw [he, hF, hs, Complex.ofReal_im]
  obtain ⟨G, hGd, hGF, -⟩ := QuantumZipper.CA.exists_reflection_extension hd hc hreal
  set φ := fun t : ℝ => (F t).re with hφ
  have hGFt : ∀ t ∈ Ioo (0 : ℝ) 2, G t = F t := fun t ht =>
    hGF ⟨show (0 : ℝ) ≤ (t : ℂ).im by simp, real_mem_ball_r ht⟩
  have hGat : ∀ z ∈ B, HasDerivAt G (deriv G z) z := fun z hz =>
    ((hGd z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hφd : ∀ t ∈ Ioo (0 : ℝ) 2, HasDerivAt φ (deriv G t).re t := by
    intro t ht
    have h := (hGat t (real_mem_ball_r ht)).real_of_complex
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    show (F x).re = (G x).re
    rw [hGFt x hx]
  obtain ⟨x1, hx1, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t => (deriv G t).re)
    (show (1/2 : ℝ) < 3/2 by norm_num)
    (fun t ht => (hφd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
    (fun t ht => hφd t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hx1' : x1 ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
  have hpos : 0 < (deriv G x1).re := by
    rw [hslope]
    have := right_strictMono_of hf hbr 2 (by norm_num) (show (1/2 : ℝ) ∈ Ioo 0 2 by norm_num)
      (show (3/2 : ℝ) ∈ Ioo 0 2 by norm_num) (by norm_num)
    exact div_pos (by linarith) (by norm_num)
  obtain ⟨y, hy, hFy0, -⟩ := localCoord_right hf hbr hx1'.1
  have hFy : F x1 = y := hFy0
  -- the vertical derivative
  set path : ℝ → ℂ := fun t => (x1 : ℂ) + (t : ℂ) * Complex.I with hpath
  have hp : HasDerivAt path ((((1 : ℝ) : ℂ)) * Complex.I) 0 :=
    ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add (x1 : ℂ)
  have hp0 : path 0 = x1 := by simp [hpath]
  have hG1 : HasDerivAt G (deriv G x1) (path 0) := by
    rw [hp0]; exact hGat _ (real_mem_ball_r hx1')
  have hψ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hG1.comp (0 : ℝ) hp)
  have hψv : Complex.imCLM (deriv G x1 * (((1 : ℝ) : ℂ) * Complex.I)) = (deriv G x1).re := by
    simp
  rw [hψv] at hψ
  have hψ0 : (Complex.imCLM ∘ (G ∘ path)) 0 = 0 := by
    show (G (path 0)).im = 0
    rw [hp0, hGFt x1 hx1', hFy, Complex.ofReal_im]
  have hslope0 := hasDerivAt_iff_tendsto_slope.1 hψ
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (G (path t)).im := by
    have h := (hslope0.eventually (lt_mem_nhds hpos)).filter_mono
      (nhdsWithin_mono _ fun t (ht : (0 : ℝ) < t) => ne_of_gt ht)
    filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
    rw [slope_def_field, hψ0, sub_zero, sub_zero] at ht
    exact (div_pos_iff_of_pos_right ht0).1 ht
  have hpc : Tendsto path (𝓝 0) (𝓝 (x1 : ℂ)) := by
    rw [← hp0]; exact hp.continuousAt.tendsto
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), path t ∈ B :=
    (hpc.eventually (Metric.isOpen_ball.mem_nhds (real_mem_ball_r hx1'))).filter_mono
      nhdsWithin_le_nhds
  have hFc : Tendsto (fun t => F (path t)) (𝓝[>] (0 : ℝ)) (𝓝 (y : ℂ)) := by
    have hcw : ContinuousWithinAt F {w : ℂ | 0 ≤ w.im} (x1 : ℂ) :=
      continuousWithinAt_localCoord hf (z := x1) (by simp) (hne _ (real_mem_ball_r hx1') (by simp))
    rw [ContinuousWithinAt, hFy] at hcw
    refine hcw.comp (tendsto_nhdsWithin_iff.2 ⟨hpc.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with t ht
    show (0 : ℝ) ≤ (path t).im
    simp only [hpath, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    have : (0 : ℝ) < t := ht
    linarith
  refine ⟨y, hy, fun ρ hρ => ?_⟩
  obtain ⟨t, ht1, ht2, ht3, ht0⟩ := (hev1.and (hev2.and ((hFc.eventually
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))).and self_mem_nhdsWithin))).exists
  have hpi : 0 < (path t).im := by
    simp only [hpath, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    have : (0 : ℝ) < t := ht0
    linarith
  have hGF' : G (path t) = F (path t) := hGF ⟨hpi.le, ht2⟩
  refine ⟨F (path t), ht3, by rw [← hGF']; exact ht1, ?_⟩
  have hfu : f (pt (path t)) ∈ U := hf.1.1.1.2.2.1.mapsTo (N17_2Chart.mem_half.2 hpi)
  have : pt (F (path t)) = f (pt (path t)) := N4_5.pt_value' (chart_ne_pole_of_im hf hpi)
  rw [this]
  exact hfu

end ChartR

/-- **The region of a strip chart between the ray of side `s` and a chord is a pocket on `s`**,
given that the region reaches into `ℍ` next to that ray. -/
theorem region_eq_pocket_side_simple (s : Side) {c : Curve}
    (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    (hin : c.trace ⊆ closure half)
    (hav : Disjoint c.realTrace s.ray)
    {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
    (hbl : bank f s = s.physicalRay) (hbr : bank f s.opp = c.openTrace)
    (hreach : ∃ y ∈ s.ray, ∀ ρ > 0, ∃ w ∈ Metric.ball (y : ℂ) ρ, 0 < w.im ∧ pt w ∈ U) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.first = 0 ∧ p.last = 1 ∧
      U = onSphere p.dom := by
  obtain ⟨y, hyl, happ⟩ := hreach
  have hoff : ∀ t ∈ s.ray, realPt t ∉ c.trace := fun t ht htc =>
    Set.disjoint_left.1 hav (show t ∈ c.realTrace from htc) ht
  have hyK := hoff y hyl
  obtain ⟨r0, hr0, hB⟩ := near_ball hyK
  obtain ⟨w, hwb, hwi, hwU⟩ := happ r0 hr0
  set B := Metric.ball (y : ℂ) r0 ∩ {w : ℂ | 0 < w.im} with hBdef
  have hBc : IsPreconnected B :=
    ((convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear 0)).isPreconnected
  set A := connectedComponentIn (H \ c.finiteTrace) w with hAdef
  have hwB : w ∈ B := ⟨hwb, hwi⟩
  have hBA : B ⊆ A := hBc.subset_connectedComponentIn hwB hB
  have hA : IsComp (H \ c.finiteTrace) A := ⟨w, hB hwB, rfl⟩
  have happA : ∀ r > 0, ∃ v ∈ Metric.ball (y : ℂ) r, 0 < v.im ∧ v ∈ A := by
    intro r hr
    set ε := min r r0 / 2 with hε
    have hε0 : 0 < ε := by positivity
    have hεr : ε < r := by have := min_le_left r r0; linarith
    have hεr0 : ε < r0 := by have := min_le_right r r0; linarith
    have hn : ‖(y : ℂ) + ε * Complex.I - y‖ = ε := by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε0]
    have him : 0 < ((y : ℂ) + ε * Complex.I).im := by simp [hε0]
    refine ⟨(y : ℂ) + ε * Complex.I, ?_, him, hBA ⟨?_, him⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm, hn]; exact hεr
    · rw [Metric.mem_ball, dist_eq_norm, hn]; exact hεr0
  have hside : (0 < y ∧ ∀ t, y ≤ t → realPt t ∉ c.trace) ∨
      (y < 0 ∧ ∀ t, t ≤ y → realPt t ∉ c.trace) := by
    cases s
    · have hy : y < 0 := by have : 0 < -1 * y := hyl; linarith
      exact Or.inr ⟨hy, fun t ht => hoff t (show 0 < -1 * t by linarith)⟩
    · have hy : 0 < y := by have : 0 < 1 * y := hyl; linarith
      exact Or.inl ⟨hy, fun t ht => hoff t (show 0 < 1 * t by linarith)⟩
  obtain ⟨p, hp, hAp⟩ := N4_5H.term_pocket hs h0 h1 hin hA hyK hside happA
  have hps : p.side = s := side_eq_of_ray (side_of_near hp hyK (hAp ▸ happA)) hyl
  have hfl := first_last hs h0 h1 hp (hps ▸ hav)
  refine ⟨p, hp, hps, hfl.1, hfl.2, ?_⟩
  -- the two regions coincide
  have hsc := hp.2.2.2.2.1
  have hDsub : ∀ q ∈ onSphere p.dom, ∃ z, q = pt z ∧ 0 < z.im ∧ z ∉ c.finiteTrace := by
    rintro _ ⟨z, hz, rfl⟩
    have : z ∈ H \ c.finiteTrace := by
      rw [← hAp] at hz
      exact connectedComponentIn_subset _ _ hz
    exact ⟨z, rfl, this.1, this.2⟩
  have hinj := hf.2
  have hUimg : ∀ u ∈ U, ∃ z, 0 < z.im ∧ u = f (pt z) := by
    intro u hu
    rw [← hf.1.1.1.2.2.1.image_eq] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    induction q using OnePoint.rec with
    | infty => exact absurd hq N17_2Comp.pole_not_mem_half
    | coe z => exact ⟨z, N17_2Chart.mem_half.1 hq, rfl⟩
  have hzcl : ∀ z : ℂ, 0 < z.im → pt z ∈ closure half := fun z hz =>
    subset_closure (N17_2Chart.mem_half.2 hz)
  have hrealne : ∀ (z : ℂ) (t : ℝ), 0 < z.im → pt z ≠ realPt t := fun z t hz he => by
    have := OnePoint.coe_injective he
    rw [this] at hz
    simp at hz
  -- frontier of `U` is in the image of the frontier of `half`
  have hfrU : ∀ q ∈ frontier U, q = pole ∨ q = pt 0 ∨ q ∈ s.physicalRay ∨ q ∈ c.trace := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := N17_2Far.frontier_subset_image hf hq
    rcases N17_2Far.frontier_half_cases hr with rfl | ⟨t, rfl⟩
    · exact Or.inl hf.1.2.2
    · by_cases ht0 : t = 0
      · subst ht0
        right; left
        rw [Complex.ofReal_zero, hf.1.2.1]
      · rcases N4_5H.ray_cases s ht0 with ht | ht
        · right; right; left
          rw [← hbl]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        · right; right; right
          have : f (realPt t) ∈ bank f s.opp := ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          rw [hbr] at this
          exact N9_8.openTrace_part_subset c 0 1 (by rwa [N1_1.part_zero_one])
  have hDU : onSphere p.dom ⊆ U := by
    refine subset_of_frontier hsc.1.1.1.2.1.2.isPreconnected hf.1.1.1.2.1.1 ?_
      ⟨pt w, ⟨w, hAp ▸ (mem_connectedComponentIn (hB hwB)), rfl⟩, hwU⟩
    intro q hq hqf
    obtain ⟨z, rfl, hz, hzt⟩ := hDsub q hq
    rcases hfrU _ hqf with h | h | ⟨t, -, ht⟩ | h
    · exact OnePoint.coe_ne_infty z h
    · have := OnePoint.coe_injective h
      rw [this] at hz; simp at hz
    · exact hrealne z t hz ht.symm
    · exact hzt h
  have hUD : U ⊆ onSphere p.dom := by
    refine subset_of_frontier hf.1.1.1.2.1.2.isPreconnected hsc.1.1.1.2.1.1 ?_
      ⟨pt w, hwU, ⟨w, hAp ▸ (mem_connectedComponentIn (hB hwB)), rfl⟩⟩
    intro u hu huf
    obtain ⟨z, hz, rfl⟩ := hUimg u hu
    obtain ⟨r, hr, hre⟩ := N17_2Far.frontier_subset_image hsc huf
    have hfz : ∀ q ∈ closure half, f (pt z) = f q → pt z = q := fun q hq he =>
      hinj (hzcl z hz) hq he
    -- `f (pt z)` is not on the boundary pieces
    have hnot_pole : f (pt z) ≠ pole := chart_ne_pole_of_im hf hz
    have hnot0 : f (pt z) ≠ pt 0 := fun he => by
      have := hfz _ (N9_8.realPt_mem_closure_half 0) (he.trans hf.1.2.1.symm)
      exact hrealne z 0 hz this
    have hnotL : f (pt z) ∉ s.physicalRay := fun he => by
      rw [← hbl] at he
      obtain ⟨_, ⟨t, -, rfl⟩, he⟩ := he
      exact hrealne z t hz (hfz _ (N9_8.realPt_mem_closure_half t) he.symm)
    have hnotT : f (pt z) ∉ c.trace := fun he => by
      obtain ⟨t, ht, hte⟩ := he
      rcases ht.1.lt_or_eq with ht0 | ht0
      · rcases ht.2.lt_or_eq with ht1 | ht1
        · have hmem : c.run t ∈ c.openTrace := ⟨t, ⟨ht0, ht1⟩, rfl⟩
          rw [← hbr] at hmem
          obtain ⟨_, ⟨s, -, rfl⟩, hse⟩ := hmem
          exact hrealne z s hz (hfz _ (N9_8.realPt_mem_closure_half s) (hse.trans hte).symm)
        · rw [ht1, h1] at hte
          exact hnot_pole hte.symm
      · rw [← ht0, h0] at hte
        exact hnot0 hte.symm
    rcases N17_2Far.frontier_half_cases hr with rfl | ⟨t, rfl⟩
    · rw [hsc.1.2.2, hfl.2, h1] at hre
      exact hnot_pole hre.symm
    · by_cases ht0 : t = 0
      · subst ht0
        rw [Complex.ofReal_zero, hsc.1.2.1, hfl.1, h0] at hre
        exact hnot0 hre.symm
      · rcases N4_5H.ray_cases p.side ht0 with ht | ht
        · exact hnotL (hps ▸ hp.2.2.2.2.2.1 ⟨_, ⟨t, ht, rfl⟩, hre⟩)
        · have hmem : f (pt z) ∈ bank p.chart p.side.opp := ⟨_, ⟨t, ht, rfl⟩, hre⟩
          rw [hp.2.2.2.2.2.2.2.1] at hmem
          exact hnotT (N9_8.openTrace_part_subset c _ _ hmem)
  exact Set.Subset.antisymm hUD hDU

theorem region_eq_pocket_side (s : Side) {c : Curve} (hc : N4_5I.Good c)
    (hav : Disjoint c.realTrace s.ray)
    {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
    (hbl : bank f s = s.physicalRay) (hbr : bank f s.opp = c.openTrace)
    (hreach : ∃ y ∈ s.ray, ∀ ρ > 0, ∃ w ∈ Metric.ball (y : ℂ) ρ, 0 < w.im ∧ pt w ∈ U) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = s ∧ p.first = 0 ∧ p.last = 1 ∧
      U = onSphere p.dom :=
  region_eq_pocket_side_simple s hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hav hf hbl hbr hreach

/-! ### The chart between the chord and the right ray -/

/-- **A right pocket chart is a chart between the chord and the right ray.** -/
theorem isBetween_pocket_right_simple {c : Curve}
    (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    (hav : Disjoint c.realTrace Side.right.ray) {p : Pocket} (hp : p.ofChord c)
    (hps : p.side = .right) :
    IsBetween c (alongRay .right) (onSphere p.dom) p.chart := by
  have hfl := first_last hs h0 h1 hp (hps ▸ hav)
  have hsc := hp.2.2.2.2.1
  rw [hfl.1, hfl.2] at hsc
  refine ⟨hsc, ?_, ?_, ?_, ?_⟩
  · rw [alongRay_start]; exact h0.symm
  · rw [alongRay_finish]; exact h1.symm
  · have := hp.2.2.2.2.2.2.2.1
    rw [hps] at this
    simp only [Side.opp] at this
    rw [this]
    unfold Pocket.arc
    rw [hfl.1, hfl.2, N1_1.part_zero_one]
  · rw [alongRay_openTrace]
    have := base_eq' hs h0 h1 hav hp hps
    unfold Pocket.base at this
    rw [hps] at this
    exact this

theorem isBetween_pocket_right {c : Curve} (hc : N4_5I.Good c)
    (hav : Disjoint c.realTrace Side.right.ray) {p : Pocket} (hp : p.ofChord c)
    (hps : p.side = .right) :
    IsBetween c (alongRay .right) (onSphere p.dom) p.chart :=
  isBetween_pocket_right_simple hc.1 hc.2.1 hc.2.2.1 hav hp hps

theorem betweenChart_spec_right_simple {c : Curve}
    (hs : c.Simple) (h0 : c.run 0 = pt 0) (h1 : c.run 1 = pole)
    (hin : c.trace ⊆ closure half)
    (hav : Disjoint c.realTrace Side.right.ray) :
    ∃ U, StripChart (betweenChart c (alongRay .right)) U (pt 0) pole ∧
      bank (betweenChart c (alongRay .right)) .left = c.openTrace ∧
      bank (betweenChart c (alongRay .right)) .right = Side.right.physicalRay := by
  obtain ⟨p, hp, hps, -⟩ := exists_side_pocket hs h0 h1 hin .right hav
  have hex : ∃ f, ∃ U, IsBetween c (alongRay .right) U f :=
    ⟨p.chart, _, isBetween_pocket_right_simple hs h0 h1 hav hp hps⟩
  obtain ⟨U, hU⟩ : ∃ U, IsBetween c (alongRay .right) U (betweenChart c (alongRay .right)) :=
    Classical.epsilon_spec hex
  obtain ⟨hfU, -, -, hbl, hbr⟩ := hU
  have hfU' : StripChart (betweenChart c (alongRay .right)) U (pt 0) pole := by
    have e0 : c.start = pt 0 := h0
    have e1 : c.finish = pole := h1
    rw [e0, e1] at hfU
    exact hfU
  rw [alongRay_openTrace] at hbr
  exact ⟨U, hfU', hbl, hbr⟩

theorem betweenChart_spec_right {c : Curve} (hc : N4_5I.Good c)
    (hav : Disjoint c.realTrace Side.right.ray) :
    ∃ U, StripChart (betweenChart c (alongRay .right)) U (pt 0) pole ∧
      bank (betweenChart c (alongRay .right)) .left = c.openTrace ∧
      bank (betweenChart c (alongRay .right)) .right = Side.right.physicalRay :=
  betweenChart_spec_right_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hav

/-- **The chart between a good chord missing the right ray and that ray** is, on the closed
half-plane, a right pocket chart composed with a dilation. -/
theorem betweenChart_right {c : Curve} (hc : N4_5I.Good c)
    (hav : Disjoint c.realTrace Side.right.ray) :
    ∃ q : Pocket, q.ofChord c ∧ q.side = .right ∧ q.first = 0 ∧ q.last = 1 ∧
      ∃ a : ℝ, 0 < a ∧
        EqOn (betweenChart c (alongRay .right)) (q.chart ∘ dilation a) (closure half) := by
  obtain ⟨U, hfU, hbl, hbr⟩ := betweenChart_spec_right hc hav
  obtain ⟨q, hq, hqs, hq0, hq1, hUq⟩ := region_eq_pocket_side .right hc hav hfU hbr hbl
    (by obtain ⟨y, hy, h⟩ := reaches_upper_right hfU hbr
        exact ⟨y, show 0 < 1 * y by linarith, h⟩)
  have hqsc := hq.2.2.2.2.1
  rw [hq0, hq1, hc.2.1, hc.2.2.1, ← hUq] at hqsc
  have hpole : pole ∉ U := by
    rw [hUq]
    rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  obtain ⟨a, ha, heq⟩ := N17_2Chart.stripChart_unique hpole hfU hqsc
  exact ⟨q, hq, hqs, hq0, hq1, a, ha, heq⟩

/-! ### Right marks -/

/-- A right mark position transported back by the chart. -/
def pmR (f : SphereMap) (y : ℝ) : ℝ := if y = 0 then 0 else preMark f .right (realPt y)

theorem pmR_zero (f : SphereMap) : pmR f 0 = 0 := by simp [pmR]

section ChartR2

variable {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
  (hbr : bank f .right = Side.right.physicalRay)

include hf hbr in
theorem phiL_pos {t : ℝ} (ht : 0 < t) : 0 < phiL f t := by
  obtain ⟨s, hs, h1, -⟩ := localCoord_right hf hbr ht
  simp only [phiL, h1, Complex.ofReal_re]
  exact hs

include hf hbr in
theorem preMarkR_spec {y : ℝ} (hy : 0 < y) :
    0 < preMark f .right (realPt y) ∧ phiL f (preMark f .right (realPt y)) = y := by
  have hex : ∃ x, x ∈ Side.right.ray ∧ f (realPt x) = realPt y := by
    have : realPt y ∈ bank f .right := by
      rw [hbr]; exact ⟨y, show 0 < 1 * y by linarith, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := this
    exact ⟨x, hx, he⟩
  have h := Classical.epsilon_spec hex
  change preMark f .right (realPt y) ∈ Side.right.ray ∧
    f (realPt (preMark f .right (realPt y))) = realPt y at h
  obtain ⟨hx, he⟩ := h
  have hx' : 0 < preMark f .right (realPt y) := by
    have : 0 < 1 * preMark f .right (realPt y) := hx
    linarith
  obtain ⟨s, -, hs, he'⟩ := localCoord_right hf hbr hx'
  have hsy : s = y := Complex.ofReal_injective (OnePoint.coe_injective (he'.symm.trans he))
  exact ⟨hx', by simp only [phiL, hs, Complex.ofReal_re, hsy]⟩

include hf hbr in
theorem phiL_le_iff_r {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : phiL f x ≤ phiL f y ↔ x ≤ y :=
  (right_strictMono_Ioi hf hbr).le_iff_le hx hy

include hf hbr in
theorem abs_pmR_le {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    |pmR f y| ≤ t ↔ |y| ≤ |phiL f t| := by
  unfold pmR
  split_ifs with h0
  · subst h0; simp [ht.le]
  · have hy' : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
    obtain ⟨hx, hφ⟩ := preMarkR_spec hf hbr hy'
    have hpos := phiL_pos hf hbr ht
    rw [abs_of_pos hx, abs_of_pos hy', abs_of_pos hpos]
    have key := phiL_le_iff_r hf hbr hx ht
    rw [hφ] at key
    exact key.symm

include hf hbr in
theorem pmR_mono {y y' : ℝ} (hy : 0 ≤ y) (h : y ≤ y') : pmR f y ≤ pmR f y' := by
  have hy' : 0 ≤ y' := hy.trans h
  by_cases h0 : y = 0
  · rw [h0, pmR_zero]
    by_cases h0' : y' = 0
    · rw [h0', pmR_zero]
    · unfold pmR; rw [if_neg h0']
      exact (preMarkR_spec hf hbr (lt_of_le_of_ne hy' (Ne.symm h0'))).1.le
  have h0' : y' ≠ 0 := fun h0' => h0 (le_antisymm (h0' ▸ h) hy)
  unfold pmR
  rw [if_neg h0, if_neg h0']
  obtain ⟨hx, hφ⟩ := preMarkR_spec hf hbr (lt_of_le_of_ne hy (Ne.symm h0))
  obtain ⟨hx', hφ'⟩ := preMarkR_spec hf hbr (lt_of_le_of_ne hy' (Ne.symm h0'))
  exact (phiL_le_iff_r hf hbr hx hx').1 (by rw [hφ, hφ']; exact h)

theorem rechart_eq_right (w : Word) :
    w.rechart f .right = w.right.map fun m => (pmR f m.1, m.2) := rfl

include hf hbr in
theorem ordered_rechart_right {w : Word} (hw : w.ordered) :
    (⟨[], w.rechart f .right⟩ : Word).ordered := by
  have hlen : (w.rechart f .right).length = w.right.length := by simp [rechart_eq_right]
  have hget : ∀ i : Fin (w.rechart f .right).length,
      ((w.rechart f .right).get i).1 = pmR f (w.xR (Fin.cast hlen i)) := by
    intro i
    show ((w.rechart f .right)[(i : ℕ)]).1 = pmR f (w.right[(i : ℕ)]'(hlen ▸ i.2)).1
    simp [Word.rechart, Word.atSide, Side.select, pmR]
  refine ⟨fun i => i.elim0, fun i => i.elim0, fun i j hij => ?_, fun i => ?_⟩
  · show ((w.rechart f .right).get i).1 ≤ ((w.rechart f .right).get j).1
    rw [hget, hget]
    exact pmR_mono hf hbr (hw.2.2.2 _) (hw.2.2.1 (show Fin.cast hlen i ≤ Fin.cast hlen j from hij))
  · show 0 ≤ ((w.rechart f .right).get i).1
    rw [hget, ← pmR_zero f]
    exact pmR_mono hf hbr le_rfl (hw.2.2.2 _)

include hf hbr in
theorem cum_rechart_right {w : Word} (hw : w.ordered) {t : ℝ} (ht : 0 < t) :
    (⟨[], w.rechart f .right⟩ : Word).cum .right t = w.cum .right |phiL f t| := by
  rw [cum_list', cum_list']
  show ((w.rechart f .right).map _).sum = (w.right.map _).sum
  rw [rechart_eq_right, List.map_map]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  exact if_congr (abs_pmR_le hf hbr (right_nonneg hw hm) ht) rfl rfl

end ChartR2

theorem cum_left_nil (l : Marks) (r : ℝ) : (⟨[], l⟩ : Word).cum .left r = 0 := by
  rw [cum_list']; rfl

/-- **The resampling law of the right path is the shore law.** -/
theorem holder_eq_shoreLaw_right {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {L : Curve}
    (hL : N4_5I.Good L) (hav : Disjoint L.realTrace Side.right.ray) {Q : Measure Curve}
    (hQ : HolderLaw k (w.more 2 0) .right 0 L Q) :
    Q = shoreLaw k w L (alongRay .right) false true := by
  obtain ⟨q, hq, hqs, hq0, hq1, a, ha, heq⟩ := betweenChart_right hL hav
  obtain ⟨U, hgU, -, hgr⟩ := betweenChart_spec_right hL hav
  set g := betweenChart L (alongRay .right) with hg
  obtain ⟨v, hv, hlaw⟩ := hQ.2.2.1 q hq hqs
  have hqc : ContinuousOn q.chart (closure half) := hq.2.2.2.2.1.1.1.2
  have hA : Q = inChart q.chart (chordal k v) := by
    have hae : (fun y => (q.branch y).map q.chart) =ᵐ[Q] id := by
      filter_upwards [hQ.2.1] with y hy
      obtain ⟨⟨hy0, hy1, -⟩, hys, -, hfol, -⟩ := hy
      exact map_branch hq ⟨hq0, hq1⟩ hL.2.1 hL.2.2.1 hys hy0 hy1 (hfol q hq hqs)
    have h1 : Q.map (fun y => (q.branch y).map q.chart) = Q := by
      rw [Measure.map_congr hae, Measure.map_id]
    rw [← h1, inChart, ← hlaw.2]
    exact (AEMeasurable.map_map_of_aemeasurable
      (by rw [hlaw.2]; exact aemeasurable_map_chordal hk hv.1 hqc) hlaw.1).symm
  have hW' := ordered_rechart_right hgU hgr hw
  set W' : Word := ⟨[], w.rechart g .right⟩ with hW'def
  have hdc := N17_2Rev.continuous_dilation ha
  have hB : shoreLaw k w L (alongRay .right) false true =
      inChart q.chart (chordal k (N61_1.wdil a W')) := by
    show inChart g (chordal k W') = _
    rw [N61_1.chordal_wdil' hk hW' ha, inChart, inChart,
      AEMeasurable.map_map_of_aemeasurable ?_
        (N17_2Chart.continuous_mapCurve hdc).measurable.aemeasurable]
    · refine Measure.map_congr ?_
      filter_upwards [N3_2.ae_trace hk hW'] with c hc
      show c.map g = (c.map (dilation a)).map q.chart
      rw [N17_2Chart.map_map isClosed_closure.isCompact isClosed_closure.isCompact hc
        hdc.continuousOn (N15_6P.dil_closure ha) hqc]
      exact N17_2Chart.map_congr hc heq
    · rw [← N61_1.chordal_wdil' hk hW' ha]
      exact aemeasurable_map_chordal hk (N61_1.ordered_wdil ha hW') hqc
  have hat : ∀ x : ℝ, q.atReal x = phiL g (x / a) := by
    intro x
    have e : g (realPt (x / a)) = q.chart (realPt x) := by
      rw [heq (N9_8.realPt_mem_closure_half _)]
      show q.chart (dilation a (realPt (x / a))) = _
      rw [N61_1.dilation_realPt]
      congr 2
      field_simp
    show (value (q.chart (realPt x))).re = (value (g (pt ((x / a : ℝ) : ℂ)))).re
    rw [← e]
    rfl
  have hpos : ∀ r, 0 < r → (N61_1.wdil a W').cum .right r = v.cum .right r := by
    intro r hr
    rw [cum_wdil_div ha, cum_rechart_right hgU hgr hw (div_pos hr ha)]
    have h3 := hv.2.2 r (show r ∈ q.side.ray by rw [hqs]; show 0 < 1 * r; linarith)
    rw [hqs, abs_of_pos hr] at h3
    rw [h3, Pocket.read, hqs, cum_more' _ _ _ _ (abs_nonneg _), hat]
    simp [Side.select]
  have hcum : ∀ s r, 0 ≤ r → (N61_1.wdil a W').cum s r = v.cum s r := by
    intro s r hr
    cases s
    · rw [cum_wdil_div ha, cum_left_nil]
      have := hv.2.1 r hr
      rw [hqs] at this
      exact this.symm
    · rcases hr.lt_or_eq with hr | rfl
      · exact hpos r hr
      · exact cum_zero_of_pos hpos
  rw [hA, hB, chordal_eq_of_cum hk (N61_1.ordered_wdil ha hW') hv.1 hcum]

/-- **The right clause of `Bichord` for the pair of flow lines.** -/
theorem pair_given_right {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal)
    (h4 : k = 4 → Raywise (w.more 0 2) ∧ Raywise (w.more 2 0)) :
    Given (pairLaw k w) Prod.fst Prod.snd
      (fun x => shoreLaw k w x (alongRay .right) false true) := by
  obtain ⟨K1, hK1, hR1⟩ := (pair_reads hk hw h4).1
  have hL := measurable_pathL hk.1 hw.1
  have hR := measurable_pathR hk.1 hw.1
  have hlawL : ((w.more 0 2).field k).map (pathL k w) = chordal k (w.more 0 2) := by
    rw [← (pair_marginals hk.1 hw.1).1, pairLaw, Measure.map_map measurable_fst (hL.prodMk hR)]
    rfl
  have h1 := given_fst hK1
  have h2 := given_kernel_congr h1
    (K' := fun x => shoreLaw k w x (alongRay .right) false true) (by
      rw [hlawL] at hR1 ⊢
      filter_upwards [hR1, ae_left_path hk hw] with L hLL hgood
      exact holder_eq_shoreLaw_right hk.1 hw.1 hgood.1 hgood.2.1 hLL.1)
  exact given_map (hL.prodMk hR) measurable_fst measurable_snd h2

end IGBlueprint.Lib.N14_1
