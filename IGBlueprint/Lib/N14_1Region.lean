import IGBlueprint.Lib.N14_1Branch
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.SphereRiemann
import QuantumZipper.Proofs.Complex.BasicsReflection

/-!
# Node 14.1: a strip chart whose left bank is the left ray reaches into `ℍ` there

Let `f` be a strip chart of a region `U` from `pt 0` to `pole` whose left bank is the left physical
ray. Along the left ray `f` is real, injective and tends to `0` at `0`, so it is increasing. Schwarz
reflection across `(-2, 0)` and the mean value theorem give a point `x₁` where the real derivative is
positive. Then `f (x₁ + i t)` has positive imaginary part for small `t > 0`, so `U` contains points of
`ℍ` arbitrarily close to the real point `f x₁ < 0` (`reaches_upper`).

This is the orientation step behind the identification of the region of `betweenChart` with a
pocket.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N14_1

open IGBlueprint

section Chart

variable {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
  (hbl : bank f .left = Side.left.physicalRay)

include hf in
theorem chart_ne_pole_of_im {z : ℂ} (hz : 0 < z.im) : f (pt z) ≠ pole := by
  intro he
  have : f (pt z) = f pole := by rw [he, hf.1.2.2]
  exact OnePoint.coe_ne_infty z
    (hf.2 (subset_closure (N17_2Chart.mem_half.2 hz)) N17_2Chart.pole_mem this)

include hbl in
theorem chart_left_real {t : ℝ} (ht : t < 0) : ∃ s : ℝ, s < 0 ∧ f (realPt t) = realPt s := by
  have hmem : f (realPt t) ∈ bank f .left :=
    ⟨realPt t, ⟨t, show 0 < Side.left.sign * t by simp [Side.sign]; linarith, rfl⟩, rfl⟩
  rw [hbl] at hmem
  obtain ⟨s, hs, he⟩ := hmem
  refine ⟨s, ?_, he.symm⟩
  have : 0 < -1 * s := hs
  linarith

theorem mem_closure_half_of_im {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  rcases hz.lt_or_eq with h | h
  · exact subset_closure (N17_2Chart.mem_half.2 h)
  · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [h])
    rw [e]
    exact N9_8.realPt_mem_closure_half z.re

include hf in
/-- The local coordinate of the chart is continuous within the closed upper half-plane at every
point whose image is finite. -/
theorem continuousWithinAt_localCoord {z : ℂ} (hz : 0 ≤ z.im) (hne : f (pt z) ≠ pole) :
    ContinuousWithinAt (localCoord f) {w : ℂ | 0 ≤ w.im} z := by
  have hcont := hf.1.1.2
  have h1 : ContinuousWithinAt (fun w : ℂ => f (pt w)) {w : ℂ | 0 ≤ w.im} z :=
    (hcont (pt z) (mem_closure_half_of_im hz)).comp OnePoint.continuous_coe.continuousWithinAt
      fun w hw => mem_closure_half_of_im hw
  have h2 : ContinuousAt value (f (pt z)) := by
    rw [← N4_5.pt_value' hne]
    exact SphereRiemann.continuousAt_value _
  exact ContinuousAt.comp_continuousWithinAt (f := fun w : ℂ => f (pt w)) h2 h1

include hf hbl in
theorem localCoord_left {t : ℝ} (ht : t < 0) :
    ∃ s : ℝ, s < 0 ∧ localCoord f t = s ∧ f (realPt t) = realPt s := by
  obtain ⟨s, hs, he⟩ := chart_left_real hbl ht
  refine ⟨s, hs, ?_, he⟩
  show value (f (pt (t : ℂ))) = s
  have : f (pt (t : ℂ)) = realPt s := he
  rw [this]
  rfl

include hf in
theorem localCoord_zero : localCoord f 0 = 0 := by
  show value (f (pt 0)) = 0
  rw [hf.1.2.1]
  rfl

include hf in
theorem tendsto_ofReal_within {x : ℝ} {g : ℂ → ℂ} {l : ℂ}
    (hg : Tendsto g (𝓝[{w : ℂ | 0 ≤ w.im}] (x : ℂ)) (𝓝 l)) :
    Tendsto (fun t : ℝ => g t) (𝓝 x) (𝓝 l) := by
  refine hg.comp (tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto x, ?_⟩)
  exact Eventually.of_forall fun t => show (0 : ℝ) ≤ (t : ℂ).im by simp

include hf hbl in
/-- **The chart increases along the left ray** (on `(-c, 0)` for `c > 1`). -/
theorem left_strictMono_of (c : ℝ) (hc1 : 1 < c) :
    StrictMonoOn (fun t : ℝ => (localCoord f t).re) (Ioo (-c) 0) := by
  set φ := fun t : ℝ => (localCoord f t).re with hφ
  have hne : ∀ t : ℝ, t < 0 → f (pt (t : ℂ)) ≠ pole := fun t ht => by
    obtain ⟨s, -, -, he⟩ := localCoord_left hf hbl ht
    show f (realPt t) ≠ pole
    rw [he]
    exact OnePoint.coe_ne_infty _
  have hcont : ∀ t : ℝ, t < 0 → ContinuousAt φ t := fun t ht => by
    have h := continuousWithinAt_localCoord hf (z := t) (by simp) (hne t ht)
    exact Complex.continuous_re.continuousAt.comp (tendsto_ofReal_within hf h)
  have hc : ContinuousOn φ (Ioo (-c) 0) := fun t ht => (hcont t ht.2).continuousWithinAt
  have hi : InjOn φ (Ioo (-c) 0) := by
    intro t1 ht1 t2 ht2 he
    obtain ⟨s1, -, h1, e1⟩ := localCoord_left hf hbl ht1.2
    obtain ⟨s2, -, h2, e2⟩ := localCoord_left hf hbl ht2.2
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
    have hlim : Tendsto φ (𝓝[<] 0) (𝓝 0) := by
      have hne0 : f (pt 0) ≠ pole := by
        rw [hf.1.2.1]
        exact OnePoint.coe_ne_infty _
      have h0 := continuousWithinAt_localCoord hf (z := 0) (by simp) hne0
      rw [ContinuousWithinAt, localCoord_zero hf] at h0
      have := (Complex.continuous_re.tendsto 0).comp
        (tendsto_ofReal_within hf (x := 0) (by simpa using h0))
      exact this.mono_left nhdsWithin_le_nhds
    have hm1 : φ (-1) < 0 := by
      obtain ⟨s, hs, h1, -⟩ := localCoord_left hf hbl (t := -1) (by norm_num)
      simp only [hφ, h1, Complex.ofReal_re]
      exact hs
    have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), φ t ≤ φ (-1) := by
      filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 0 by norm_num)] with t ht
      exact (h ⟨by linarith, by norm_num⟩ ⟨by linarith [ht.1], ht.2⟩ ht.1).le
    have := le_of_tendsto hlim hev
    linarith

include hf hbl in
theorem left_strictMono : StrictMonoOn (fun t : ℝ => (localCoord f t).re) (Ioo (-2) 0) :=
  left_strictMono_of hf hbl 2 (by norm_num)

include hf hbl in
/-- **The chart increases along the whole left ray.** -/
theorem left_strictMono_Iio : StrictMonoOn (fun t : ℝ => (localCoord f t).re) (Iio 0) := by
  intro x hx y hy hxy
  have hx' : x < 0 := hx
  have hy' : y < 0 := hy
  exact left_strictMono_of hf hbl (|x| + 2) (by linarith [abs_nonneg x])
    ⟨by rw [abs_of_neg hx']; linarith, hx'⟩ ⟨by rw [abs_of_neg hx']; linarith, hy'⟩ hxy

theorem ball_real {z : ℂ} (hz : z ∈ Metric.ball ((-1 : ℝ) : ℂ) 1) (him : z.im = 0) :
    z.re ∈ Ioo (-2 : ℝ) 0 ∧ z = (z.re : ℂ) := by
  have h1 : |z.re + 1| < 1 := by
    have := Complex.abs_re_le_norm (z - ((-1 : ℝ) : ℂ))
    rw [Metric.mem_ball, dist_eq_norm] at hz
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    rw [show z.re - -1 = z.re + 1 by ring] at this
    linarith
  rw [abs_lt] at h1
  exact ⟨⟨by linarith, by linarith⟩, Complex.ext (by simp) (by simp [him])⟩

theorem real_mem_ball {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 0) :
    (t : ℂ) ∈ Metric.ball ((-1 : ℝ) : ℂ) 1 := by
  rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_lt]
  constructor <;> linarith [ht.1, ht.2]

include hf hbl in
/-- **The region reaches into `ℍ` along the left ray**: there is a real `y < 0` with points of
`U ∩ ℍ` arbitrarily close to it. -/
theorem reaches_upper :
    ∃ y : ℝ, y < 0 ∧ ∀ ρ > 0, ∃ w ∈ Metric.ball (y : ℂ) ρ, 0 < w.im ∧ pt w ∈ U := by
  set F := localCoord f with hF
  set B := Metric.ball ((-1 : ℝ) : ℂ) 1 with hB
  have hdiff : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ F z := fun z hz =>
    hf.1.1.1.2.2.2.2 z (N17_2Chart.mem_half.2 hz) (chart_ne_pole_of_im hf hz)
  have hne : ∀ z ∈ B, 0 ≤ z.im → f (pt z) ≠ pole := by
    intro z hzB hz
    rcases hz.lt_or_eq with h | h
    · exact chart_ne_pole_of_im hf h
    · obtain ⟨hre, he⟩ := ball_real hzB h.symm
      obtain ⟨s, -, -, hs⟩ := localCoord_left hf hbl hre.2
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
    obtain ⟨hre, he⟩ := ball_real hzB h
    obtain ⟨s, -, hs, -⟩ := localCoord_left hf hbl hre.2
    rw [he, hF, hs, Complex.ofReal_im]
  obtain ⟨G, hGd, hGF, -⟩ := QuantumZipper.CA.exists_reflection_extension hd hc hreal
  set φ := fun t : ℝ => (F t).re with hφ
  have hGFt : ∀ t ∈ Ioo (-2 : ℝ) 0, G t = F t := fun t ht =>
    hGF ⟨show (0 : ℝ) ≤ (t : ℂ).im by simp, real_mem_ball ht⟩
  have hGat : ∀ z ∈ B, HasDerivAt G (deriv G z) z := fun z hz =>
    ((hGd z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
  have hφd : ∀ t ∈ Ioo (-2 : ℝ) 0, HasDerivAt φ (deriv G t).re t := by
    intro t ht
    have h := (hGat t (real_mem_ball ht)).real_of_complex
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    show (F x).re = (G x).re
    rw [hGFt x hx]
  obtain ⟨x1, hx1, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun t => (deriv G t).re)
    (show (-3/2 : ℝ) < -1/2 by norm_num)
    (fun t ht => (hφd t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
    (fun t ht => hφd t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hx1' : x1 ∈ Ioo (-2 : ℝ) 0 := ⟨by linarith [hx1.1], by linarith [hx1.2]⟩
  have hpos : 0 < (deriv G x1).re := by
    rw [hslope]
    have := left_strictMono hf hbl (show (-3/2 : ℝ) ∈ Ioo (-2) 0 by norm_num)
      (show (-1/2 : ℝ) ∈ Ioo (-2) 0 by norm_num) (by norm_num)
    exact div_pos (by linarith) (by norm_num)
  obtain ⟨y, hy, hFy0, -⟩ := localCoord_left hf hbl hx1'.2
  have hFy : F x1 = y := hFy0
  -- the vertical derivative
  set path : ℝ → ℂ := fun t => (x1 : ℂ) + (t : ℂ) * Complex.I with hpath
  have hp : HasDerivAt path ((((1 : ℝ) : ℂ)) * Complex.I) 0 :=
    ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add (x1 : ℂ)
  have hp0 : path 0 = x1 := by simp [hpath]
  have hG1 : HasDerivAt G (deriv G x1) (path 0) := by
    rw [hp0]; exact hGat _ (real_mem_ball hx1')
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
    (hpc.eventually (Metric.isOpen_ball.mem_nhds (real_mem_ball hx1'))).filter_mono
      nhdsWithin_le_nhds
  have hFc : Tendsto (fun t => F (path t)) (𝓝[>] (0 : ℝ)) (𝓝 (y : ℂ)) := by
    have hcw : ContinuousWithinAt F {w : ℂ | 0 ≤ w.im} (x1 : ℂ) :=
      continuousWithinAt_localCoord hf (z := x1) (by simp) (hne _ (real_mem_ball hx1') (by simp))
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

end Chart

/-! ### The region of the chart is a pocket -/

/-- A preconnected set missing the frontier of an open set and meeting it lies inside it. -/
theorem subset_of_frontier {C V : Set Sph} (hC : IsPreconnected C) (hV : IsOpen V)
    (hfr : ∀ x ∈ C, x ∉ frontier V) (hne : (C ∩ V).Nonempty) : C ⊆ V := by
  refine hC.subset_left_of_subset_union (v := (closure V)ᶜ) hV isClosed_closure.isOpen_compl ?_ ?_ hne
  · rw [Set.disjoint_left]
    intro x hx hx'
    exact hx' (subset_closure hx)
  · intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl hxV
    · right
      intro hcl
      exact hfr x hx (by rw [hV.frontier_eq]; exact ⟨hcl, hxV⟩)

/-- Near a real point off the trace, the upper half-ball misses the trace. -/
theorem near_ball {c : Curve} {x : ℝ} (hx : realPt x ∉ c.trace) :
    ∃ r0 > 0, Metric.ball (x : ℂ) r0 ∩ {w : ℂ | 0 < w.im} ⊆ H \ c.finiteTrace := by
  have hcl : IsClosed c.finiteTrace := (N9_8.isClosed_trace c).preimage OnePoint.continuous_coe
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ (show (x : ℂ) ∈ _ from hx)
  exact ⟨r0, hr0, fun w hw => ⟨hw.2, hball hw.1⟩⟩

/-- **The region of a strip chart between the left ray and a chord is a left pocket.** -/
theorem region_eq_pocket {c : Curve} (hc : N4_5I.Good c) (hav : Disjoint c.realTrace Side.left.ray)
    {f : SphereMap} {U : Region} (hf : StripChart f U (pt 0) pole)
    (hbl : bank f .left = Side.left.physicalRay) (hbr : bank f .right = c.openTrace) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = .left ∧ p.first = 0 ∧ p.last = 1 ∧
      U = onSphere p.dom := by
  obtain ⟨hs, h0, h1, hin, -⟩ := hc
  obtain ⟨y, hy, happ⟩ := reaches_upper hf hbl
  have hyl : y ∈ Side.left.ray := show 0 < -1 * y by linarith
  have hoff : ∀ t ∈ Side.left.ray, realPt t ∉ c.trace := fun t ht htc =>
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
      (y < 0 ∧ ∀ t, t ≤ y → realPt t ∉ c.trace) :=
    Or.inr ⟨hy, fun t ht => hoff t (show 0 < -1 * t by linarith)⟩
  obtain ⟨p, hp, hAp⟩ := N4_5H.term_pocket hs h0 h1 hin hA hyK hside happA
  have hps : p.side = .left := side_eq_of_ray (side_of_near hp hyK (hAp ▸ happA)) hyl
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
  have hfrU : ∀ q ∈ frontier U, q = pole ∨ q = pt 0 ∨ q ∈ Side.left.physicalRay ∨ q ∈ c.trace := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := N17_2Far.frontier_subset_image hf hq
    rcases N17_2Far.frontier_half_cases hr with rfl | ⟨t, rfl⟩
    · exact Or.inl hf.1.2.2
    · by_cases ht0 : t = 0
      · subst ht0
        right; left
        rw [Complex.ofReal_zero, hf.1.2.1]
      · rcases N4_5H.ray_cases .left ht0 with ht | ht
        · right; right; left
          rw [← hbl]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        · right; right; right
          have : f (realPt t) ∈ bank f .right := ⟨_, ⟨t, ht, rfl⟩, rfl⟩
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
    have hnotL : f (pt z) ∉ Side.left.physicalRay := fun he => by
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

end IGBlueprint.Lib.N14_1
