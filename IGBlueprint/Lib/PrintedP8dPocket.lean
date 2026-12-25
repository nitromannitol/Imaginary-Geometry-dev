import IGBlueprint.Lib.PrintedP8dPocketExit
import IGBlueprint.Lib.PrintedP8dPocketTools
import IGBlueprint.Lib.N21_2FinKoebe
import IGBlueprint.Lib.N27_1ForceBarrier

/-! # Persistence of a boundary limit into a pocket

A chart in the exterior at time `b`, whose diameter lies on the trace at time `b`, and off the trace
up to time `t`. If the means at all times `u` with the chart still exterior have the same boundary
values on the diameter as at time `b`, then so does the mean at time `t`, also when the chart has
been cut off.

The disk coordinates at the times `u` reflect to univalent functions on the whole disk without
zeros. Koebe's estimates bound the change of the logarithms uniformly in `u`, so the differences of
the means are uniformly bounded near each point of the diameter, and a barrier gives a uniform
modulus. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal Real Classical ComplexConjugate

namespace IGBlueprint.PrintedIV.P8d

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_2Fin IGBlueprint.Lib.N21_3

variable {e : PlaneRay}

/-- The disk coordinate at time `u` of the chart reflects across the diameter. -/
theorem exists_chart_reflection (he : e.generated) {u : ℝ} {f : ℂ → ℂ} {z0 : ℂ}
    (hfd : DifferentiableOn ℂ f (halfDisk 1)) (hfi : InjOn f (halfDisk 1))
    (hu : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u)
    (hlim : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y, y ∉ e.exterior u ∧
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y)) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧
      EqOn G (fun w => e.jCoord u (f w - z0)) (halfDisk 1) ∧ ∀ w ∈ ball (0 : ℂ) 1, G w ≠ 0 := by
  have hf := rd he u
  have hsub : ({z : ℂ | 0 < z.im} ∩ ball 0 1) = halfDisk 1 := rfl
  have h1 : DifferentiableOn ℂ (fun w => e.jCoord u (f w - z0)) (halfDisk 1) :=
    (differentiableOn_jCoord hf).comp (hfd.sub_const _) hu
  have h2 : InjOn (fun w => e.jCoord u (f w - z0)) (halfDisk 1) := fun a ha b hb h =>
    hfi ha hb (sub_left_inj.1 (injOn_jCoord he u (hu a ha) (hu b hb) h))
  have h3 : ∀ w ∈ halfDisk 1, ‖e.jCoord u (f w - z0)‖ < 1 ∧ e.jCoord u (f w - z0) ≠ 0 := by
    intro w hw
    have h := jCoord_mem hf (hu w hw)
    exact ⟨by simpa [D, mem_ball_zero_iff] using h.1, h.2⟩
  have h4 : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      Tendsto (fun w => e.jCoord u (f w - z0)) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 ζ) := by
    intro x hx
    have hx1 : |x| < 1 := abs_lt.2 hx
    set δ := (1 - |x|) / 2 with hδdef
    have hδ : 0 < δ := by rw [hδdef]; linarith
    have hball : ball (x : ℂ) δ ∩ IGBlueprint.H ⊆ halfDisk 1 := by
      intro w hw
      refine ⟨hw.2, ?_⟩
      have h1 : ‖w - x‖ < δ := by rw [← dist_eq_norm]; exact hw.1
      have h2 := norm_le_norm_add_norm_sub' w (x : ℂ)
      rw [norm_real, Real.norm_eq_abs] at h2
      rw [mem_ball_zero_iff]; rw [hδdef] at h1; linarith
    have hI : Ioo (x - δ) (x + δ) ⊆ Ioo (-1 : ℝ) 1 := by
      intro y hy
      have h1 := le_abs_self x
      have h2 := neg_abs_le x
      rw [hδdef] at hy
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨y0, -, hy0⟩ := hlim x hx
    obtain ⟨ζ, hζ, -, h⟩ := N27_5.coord_limit hf hfd hu hδ hball hI (fun x' hx' => hlim x' (hI hx')) hy0
    exact ⟨ζ, hζ, tendsto_nhds_of_tendsto_nhdsWithin h⟩
  exact exists_reflection h1 h2 h3 h4

/-- Uniform bounds for the logarithmic derivatives of a univalent function on the disk without
zeros. -/
theorem log_derivs_bound {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) (hi : InjOn G (ball 0 1))
    (h0 : ∀ w ∈ ball (0 : ℂ) 1, G w ≠ 0) {a : ℂ} {d : ℝ} (hd : 0 < d)
    (hsub : ball a d ⊆ ball 0 1) :
    ‖deriv G a / G a‖ ≤ 4 / d ∧ ‖deriv (deriv G) a / deriv G a‖ ≤ 4 / d ∧ deriv G a ≠ 0 := by
  have ha : a ∈ ball (0 : ℂ) 1 := hsub (mem_ball_self hd)
  have hne : deriv G a ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hG hi ha
  have h1 := omit_bound (f := G) (a := a) (v := 0) hd (hG.mono hsub) (hi.mono hsub)
    (fun ⟨w, hw, h⟩ => h0 w (hsub hw) h)
  have h2 := second_bound (f := G) (a := a) hd (hG.mono hsub) (hi.mono hsub)
  rw [sub_zero] at h1
  refine ⟨?_, ?_, hne⟩
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (h0 a ha))]; exact h1
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]; exact h2

/-- The exterior mean in a chart is the real part of an explicit holomorphic function, and the
change of its logarithms between two times is bounded. -/
theorem chart_mean (he : e.generated) (p : Seed) {b u : ℝ} {f : ℂ → ℂ} {z0 : ℂ}
    (hfd : DifferentiableOn ℂ f (halfDisk 1)) (hfi : InjOn f (halfDisk 1))
    (hb : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior b)
    (hu : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u)
    (hlimb : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y, y ∉ e.exterior b ∧
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y))
    (hlimu : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y, y ∉ e.exterior u ∧
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y))
    {x0 : ℝ} (hx0 : x0 ∈ Ioo (-1 : ℝ) 1) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (halfDisk 1) ∧
      (∀ w ∈ halfDisk 1, (Φ w).re = e.extMean p u (f w - z0) - e.extMean p b (f w - z0)) ∧
      ∀ M : ℝ, ∀ w1 ∈ ball (x0 : ℂ) ((1 - |x0|) / 2) ∩ {z | 0 < z.im},
        |e.extMean p u (f w1 - z0) - e.extMean p b (f w1 - z0)| ≤ M →
        ∀ w ∈ ball (x0 : ℂ) ((1 - |x0|) / 2) ∩ {z | 0 < z.im}, ‖w - w1‖ ≤ 1 - |x0| →
          |(Φ w).re| ≤ M + 16 * (|p.a| + |p.b| + |p.σ|)
            + 2 * ((|p.C| + (|e.U u| + |p.ρ| * |e.V u| / 2) / Real.sqrt p.q
                + 2 / Real.sqrt p.q * π + |p.ρ| / Real.sqrt p.q * π)
              + (|p.C| + (|e.U b| + |p.ρ| * |e.V b| / 2) / Real.sqrt p.q
                + 2 / Real.sqrt p.q * π + |p.ρ| / Real.sqrt p.q * π)) := by
  have hHo : IsOpen (halfDisk 1) :=
    (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  have hfne : ∀ w ∈ halfDisk 1, deriv f w ≠ 0 := fun w hw =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hfd hfi hw
  -- the data at one time
  have key : ∀ s, (∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior s) →
      (∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y, y ∉ e.exterior s ∧
        Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y)) →
      ∃ G A B : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 1) ∧ InjOn G (ball 0 1) ∧
        (∀ w ∈ ball (0 : ℂ) 1, G w ≠ 0) ∧
        EqOn G (fun w => e.jCoord s (f w - z0)) (halfDisk 1) ∧
        DifferentiableOn ℂ A (halfDisk 1) ∧ DifferentiableOn ℂ B (halfDisk 1) ∧
        (∀ w ∈ halfDisk 1, Complex.exp (A w) = (f w - z0) * G w / Real.exp s) ∧
        (∀ w ∈ halfDisk 1,
          Complex.exp (B w) = -(f w - z0) ^ 2 * (deriv G w / deriv f w) / Real.exp s) ∧
        ∀ w ∈ halfDisk 1, e.extMean p s (f w - z0)
          = (e.lifted p.ρ s).harmonic p.q p.C (G w) + p.a * (A w).im - p.σ * (B w).im
            + p.b * (A w).re + p.b * s - π * p.σ := by
    intro s hs hls
    have hf := rd he s
    obtain ⟨G, hGd, hGi, hGe, hG0⟩ := exists_chart_reflection he hfd hfi hs hls
    obtain ⟨hQd, -, hQe⟩ := extLog_Q_spec hf
    obtain ⟨hLd, -, hLe⟩ := extLog_L_spec hf
    set Q := e.extLog s (fun x => x * e.jCoord s x / Real.exp s) with hQ
    set L := e.extLog s (fun x => -x ^ 2 * deriv (e.jCoord s) x / Real.exp s) with hL
    have hz : DifferentiableOn ℂ (fun w => f w - z0) (halfDisk 1) := hfd.sub_const _
    refine ⟨G, fun w => Q (f w - z0), fun w => L (f w - z0), hGd, hGi, hG0, hGe,
      hQd.comp hz hs, hLd.comp hz hs, fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
    · rw [hQe _ (hs w hw), hGe hw]
    · rw [hLe _ (hs w hw)]
      congr 2
      have h1 : HasDerivAt (fun v => e.jCoord s (f v - z0))
          (deriv (e.jCoord s) (f w - z0) * deriv f w) w := by
        have h2 := ((differentiableOn_jCoord hf).differentiableAt
          ((isOpen_exterior he s).mem_nhds (hs w hw))).hasDerivAt
        exact h2.comp w ((hfd.differentiableAt (hHo.mem_nhds hw)).hasDerivAt.sub_const z0)
      have h3 : deriv G w = deriv (e.jCoord s) (f w - z0) * deriv f w := by
        refine (h1.congr_of_eventuallyEq ?_).deriv
        filter_upwards [hHo.mem_nhds hw] with v hv
        exact hGe hv
      rw [h3, mul_div_assoc, div_self (hfne w hw), mul_one]
    · rw [hGe hw]
      unfold PlaneRay.extMean PlaneRay.chartTerm
      rw [← hQ, ← hL]
      ring
  obtain ⟨G, A, B, hGd, hGi, hG0, hGe, hAd, hBd, hAe, hBe, hm⟩ := key u hu hlimu
  obtain ⟨G', A', B', hGd', hGi', hG0', hGe', hAd', hBd', hAe', hBe', hm'⟩ := key b hb hlimb
  -- the holomorphic representative
  have hlog : ∀ (H : ℂ → ℂ), DifferentiableOn ℂ H (ball 0 1) →
      EqOn H (fun w => H w) (halfDisk 1) → (∀ w ∈ halfDisk 1, ‖H w‖ < 1) → ∀ c : ℝ,
      DifferentiableOn ℂ (fun w => Complex.log (1 - H w * cis c)) (halfDisk 1) := by
    intro H hH _ h1 c w hw
    have h2 : DifferentiableAt ℂ H w := hH.differentiableAt (isOpen_ball.mem_nhds hw.2)
    refine (DifferentiableAt.clog ((h2.mul_const _).const_sub _) (Or.inl ?_)).differentiableWithinAt
    have h3 : ‖H w * cis c‖ < 1 := by
      rw [norm_mul, show ‖cis c‖ = 1 by simp [cis, Complex.norm_exp], mul_one]
      exact h1 w hw
    rw [sub_re, one_re]
    linarith [(le_abs_self _).trans (abs_re_le_norm (H w * cis c))]
  have hGlt : ∀ s (H : ℂ → ℂ), (∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior s) →
      EqOn H (fun w => e.jCoord s (f w - z0)) (halfDisk 1) → ∀ w ∈ halfDisk 1, ‖H w‖ < 1 := by
    intro s H hs hH w hw
    rw [hH hw]
    simpa [D, mem_ball_zero_iff] using (jCoord_mem (rd he s) (hs w hw)).1
  set Ψ : ℝ → (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ := fun s G A B w =>
    ((p.C - (-e.U s + p.ρ * -e.V s / 2) / Real.sqrt p.q : ℝ) : ℂ)
      + ((2 / Real.sqrt p.q : ℝ) : ℂ) * I * Complex.log (1 - G w * cis (e.U s))
      + ((p.ρ / Real.sqrt p.q : ℝ) : ℂ) * I * Complex.log (1 - G w * cis (e.V s))
      + ((p.b : ℂ) - (p.a : ℂ) * I) * A w + (p.σ : ℂ) * I * B w + ((p.b * s - π * p.σ : ℝ) : ℂ)
    with hΨ
  have hΨd : ∀ s H A B, DifferentiableOn ℂ H (ball 0 1) → (∀ w ∈ halfDisk 1, ‖H w‖ < 1) →
      DifferentiableOn ℂ A (halfDisk 1) → DifferentiableOn ℂ B (halfDisk 1) →
      DifferentiableOn ℂ (Ψ s H A B) (halfDisk 1) := by
    intro s H A B hH h1 hA hB
    have l1 := hlog H hH (fun _ _ => rfl) h1 (e.U s)
    have l2 := hlog H hH (fun _ _ => rfl) h1 (e.V s)
    exact (((((l1.const_mul _).const_add _).add (l2.const_mul _)).add (hA.const_mul _)).add
      (hB.const_mul _)).add_const _
  have hΨre : ∀ s H A B w, (Ψ s H A B w).re
      = (e.lifted p.ρ s).harmonic p.q p.C (H w) + p.a * (A w).im - p.σ * (B w).im
        + p.b * (A w).re + p.b * s - π * p.σ := by
    intro s H A B w
    have h1 : (e.lifted p.ρ s).harmonic p.q p.C (H w)
        = p.C - (-e.U s + p.ρ * -e.V s / 2) / Real.sqrt p.q
          - 2 / Real.sqrt p.q * (1 - H w * cis (e.U s)).arg
          - p.ρ / Real.sqrt p.q * (1 - H w * cis (e.V s)).arg := by
      unfold PlaneRay.lifted
      rw [harmonic_recip, neg_neg, neg_neg]
    rw [h1]
    simp only [hΨ, add_re, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im,
      log_im, log_re]
    ring
  set Φ : ℂ → ℂ := fun w => Ψ u G A B w - Ψ b G' A' B' w with hΦ
  have hΦre : ∀ w ∈ halfDisk 1,
      (Φ w).re = e.extMean p u (f w - z0) - e.extMean p b (f w - z0) := by
    intro w hw
    rw [hΦ]
    simp only [sub_re]
    rw [hΨre, hΨre, hm w hw, hm' w hw]
  refine ⟨Φ, (hΨd u G A B hGd (hGlt u G hu hGe) hAd hBd).sub
    (hΨd b G' A' B' hGd' (hGlt b G' hb hGe') hAd' hBd'), hΦre, ?_⟩
  intro M w1 hw1 hM w hw hww
  set R := 1 - |x0| with hR
  have hR0 : 0 < R := by rw [hR]; linarith [abs_lt.2 hx0]
  set S := ball (x0 : ℂ) (R / 2) ∩ {z : ℂ | 0 < z.im} with hS
  have hballs : ∀ a ∈ S, ball a (R / 2) ⊆ ball (0 : ℂ) 1 := by
    intro a ha v hv
    have h1 : ‖v - a‖ < R / 2 := by rw [← dist_eq_norm]; exact hv
    have h2 : ‖a - x0‖ < R / 2 := by rw [← dist_eq_norm]; exact ha.1
    have h3 := norm_le_norm_add_norm_sub' v a
    have h4 := norm_le_norm_add_norm_sub' a (x0 : ℂ)
    rw [norm_real, Real.norm_eq_abs] at h4
    rw [mem_ball_zero_iff]; rw [hR] at h1 h2; linarith
  have hSH : S ⊆ halfDisk 1 := fun a ha => ⟨ha.2, hballs a ha (mem_ball_self (by linarith))⟩
  have hSc : Convex ℝ S := (convex_ball _ _).inter (convex_halfSpace_im_gt 0)
  -- a function on the half disk with exponential `g` and derivative bounded by `16 / R`
  have lip : ∀ (Λ g g' : ℂ → ℂ), (∀ a ∈ S, DifferentiableAt ℂ Λ a) →
      (∀ a ∈ S, ∀ᶠ v in 𝓝 a, Complex.exp (Λ v) = g v) → (∀ a ∈ S, HasDerivAt g (g' a) a) →
      (∀ a ∈ S, ‖g' a / g a‖ ≤ 16 / R) → ‖Λ w - Λ w1‖ ≤ 16 := by
    intro Λ g g' h1 h2 h3 h4
    have h5 : ∀ a ∈ S, HasDerivAt Λ (g' a / g a) a := fun a ha =>
      log_deriv (h1 a ha) (h2 a ha) (h3 a ha)
    have h6 := hSc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Λ) (f' := fun a => g' a / g a)
      (C := 16 / R) (fun a ha => (h5 a ha).hasDerivWithinAt) h4 hw1 hw
    refine h6.trans ?_
    calc 16 / R * ‖w - w1‖ ≤ 16 / R * R := mul_le_mul_of_nonneg_left hww (by positivity)
      _ = 16 := by field_simp
  have hbd : ∀ a ∈ S, ∀ (H : ℂ → ℂ), DifferentiableOn ℂ H (ball 0 1) → InjOn H (ball 0 1) →
      (∀ w ∈ ball (0 : ℂ) 1, H w ≠ 0) →
      ‖deriv H a / H a‖ ≤ 8 / R ∧ ‖deriv (deriv H) a / deriv H a‖ ≤ 8 / R ∧ deriv H a ≠ 0 := by
    intro a ha H h1 h2 h3
    have h := log_derivs_bound h1 h2 h3 (half_pos hR0) (hballs a ha)
    rwa [show (4 : ℝ) / (R / 2) = 8 / R by field_simp; ring] at h
  have hda : ∀ (H : ℂ → ℂ), DifferentiableOn ℂ H (ball 0 1) → ∀ a ∈ S,
      HasDerivAt H (deriv H a) a ∧ HasDerivAt (deriv H) (deriv (deriv H) a) a := by
    intro H hH a ha
    have h1 : a ∈ ball (0 : ℂ) 1 := (hSH ha).2
    exact ⟨(hH.differentiableAt (isOpen_ball.mem_nhds h1)).hasDerivAt,
      (((hH.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h1))).hasDerivAt⟩
  set c : ℂ := ((Real.exp b : ℝ) : ℂ) / ((Real.exp u : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := div_ne_zero (ofReal_ne_zero.2 (Real.exp_pos b).ne')
    (ofReal_ne_zero.2 (Real.exp_pos u).ne')
  have hz0 : ∀ v ∈ halfDisk 1, f v - z0 ≠ 0 := fun v hv h =>
    zero_notMem_exterior e b (h ▸ hb v hv)
  have hA : ‖(A w - A' w) - (A w1 - A' w1)‖ ≤ 16 := by
    refine lip (fun v => A v - A' v) (fun v => G v / G' v * c)
      (fun a => (deriv G a * G' a - G a * deriv G' a) / G' a ^ 2 * c) (fun a ha => ?_)
      (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
    · exact (hAd.differentiableAt (hHo.mem_nhds (hSH ha))).sub
        (hAd'.differentiableAt (hHo.mem_nhds (hSH ha)))
    · filter_upwards [hHo.mem_nhds (hSH ha)] with v hv
      rw [Complex.exp_sub, hAe v hv, hAe' v hv, hc]
      have h1 := hz0 v hv
      have h2 := hG0' v hv.2
      have h3 : ((Real.exp u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos u).ne'
      have h4 : ((Real.exp b : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos b).ne'
      field_simp
    · exact (((hda G hGd a ha).1.div (hda G' hGd' a ha).1 (hG0' a (hSH ha).2)).mul_const c)
    · have h1 := (hbd a ha G hGd hGi hG0).1
      have h2 := (hbd a ha G' hGd' hGi' hG0').1
      have h3 := hG0 a (hSH ha).2
      have h4 := hG0' a (hSH ha).2
      have h5 : (deriv G a * G' a - G a * deriv G' a) / G' a ^ 2 * c / (G a / G' a * c)
          = deriv G a / G a - deriv G' a / G' a := by
        field_simp
      rw [h5]
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      ring
  have hB : ‖(B w - B' w) - (B w1 - B' w1)‖ ≤ 16 := by
    refine lip (fun v => B v - B' v) (fun v => deriv G v / deriv G' v * c)
      (fun a => (deriv (deriv G) a * deriv G' a - deriv G a * deriv (deriv G') a)
        / deriv G' a ^ 2 * c) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_) (fun a ha => ?_)
    · exact (hBd.differentiableAt (hHo.mem_nhds (hSH ha))).sub
        (hBd'.differentiableAt (hHo.mem_nhds (hSH ha)))
    · filter_upwards [hHo.mem_nhds (hSH ha)] with v hv
      rw [Complex.exp_sub, hBe v hv, hBe' v hv, hc]
      have h1 := hz0 v hv
      have h2 : deriv G' v ≠ 0 :=
        QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd' hGi' hv.2
      have h3 : ((Real.exp u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos u).ne'
      have h4 : ((Real.exp b : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos b).ne'
      have h5 := hfne v hv
      field_simp
    · exact (((hda G hGd a ha).2.div (hda G' hGd' a ha).2 (hbd a ha G' hGd' hGi' hG0').2.2).mul_const c)
    · have h1 := (hbd a ha G hGd hGi hG0).2.1
      have h2 := (hbd a ha G' hGd' hGi' hG0').2.1
      have h3 := (hbd a ha G hGd hGi hG0).2.2
      have h4 := (hbd a ha G' hGd' hGi' hG0').2.2
      have h5 : (deriv (deriv G) a * deriv G' a - deriv G a * deriv (deriv G') a)
            / deriv G' a ^ 2 * c / (deriv G a / deriv G' a * c)
          = deriv (deriv G) a / deriv G a - deriv (deriv G') a / deriv G' a := by
        field_simp
      rw [h5]
      refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      ring
  -- the harmonic parts
  have harm : ∀ s (ζ : ℂ), |(e.lifted p.ρ s).harmonic p.q p.C ζ|
      ≤ |p.C| + (|e.U s| + |p.ρ| * |e.V s| / 2) / Real.sqrt p.q
        + 2 / Real.sqrt p.q * π + |p.ρ| / Real.sqrt p.q * π := by
    intro s ζ
    unfold PlaneRay.lifted
    rw [harmonic_recip]
    have hq : 0 ≤ Real.sqrt p.q := Real.sqrt_nonneg _
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add le_rfl ?_)) ?_)) ?_)
    · rw [abs_div, abs_of_nonneg hq]
      refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hq
      rw [abs_neg, abs_div, abs_mul, abs_neg, abs_two]
    · rw [abs_mul, abs_of_nonneg (div_nonneg (by norm_num) hq)]
      exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (div_nonneg (by norm_num) hq)
    · rw [abs_mul, abs_div, abs_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (div_nonneg (abs_nonneg _) hq)
  have hw1H : w1 ∈ halfDisk 1 := hSH hw1
  have hwH : w ∈ halfDisk 1 := hSH hw
  rw [hΦre w hwH, hm w hwH, hm' w hwH]
  rw [hm w1 hw1H, hm' w1 hw1H] at hM
  have a1 := (abs_im_le_norm _).trans hA
  have a2 := (abs_re_le_norm _).trans hA
  have a3 := (abs_im_le_norm _).trans hB
  simp only [sub_im, sub_re] at a1 a2 a3
  have t1 : |p.a * ((A w).im - (A' w).im - ((A w1).im - (A' w1).im))| ≤ |p.a| * 16 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left a1 (abs_nonneg _)
  have t2 : |p.b * ((A w).re - (A' w).re - ((A w1).re - (A' w1).re))| ≤ |p.b| * 16 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
  have t3 : |p.σ * ((B w).im - (B' w).im - ((B w1).im - (B' w1).im))| ≤ |p.σ| * 16 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
  have h1 := abs_le.1 (harm u (G w))
  have h2 := abs_le.1 (harm b (G' w))
  have h3 := abs_le.1 (harm u (G w1))
  have h4 := abs_le.1 (harm b (G' w1))
  have h5 := abs_le.1 hM
  have h6 := abs_le.1 t1
  have h7 := abs_le.1 t2
  have h8 := abs_le.1 t3
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1,
    h6.2, h7.1, h7.2, h8.1, h8.2]

/-- **Persistence of a boundary limit into a pocket.** -/
theorem pocket_persist (p : Seed) (hp : p.good) (hk : p.q < 4) {e : PlaneRay}
    (h : N27_5.GoodRay e) (hc : e.canonical) {b t : ℝ} (hbt : b < t) (hbank : e.hasBanks p t)
    {f : ℂ → ℂ} {z0 : ℂ} (hfd : DifferentiableOn ℂ f (halfDisk 1)) (hfi : InjOn f (halfDisk 1))
    (hb : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior b)
    (hout : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.outside t)
    (hlim : ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y ∈ e.trace b,
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y))
    (hzero : ∀ u ∈ Icc b t, (∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u) →
      ∀ x ∈ Ioo (-1 : ℝ) 1,
        Tendsto (fun w => e.mean p u (f w - z0) - e.mean p b (f w - z0))
          (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0)) :
    ∀ x ∈ Ioo (-1 : ℝ) 1,
      Tendsto (fun w => e.mean p t (f w - z0) - e.mean p b (f w - z0))
        (𝓝[halfDisk 1] (x : ℂ)) (𝓝 0) := by
  intro x0 hx0
  have he : e.generated := h.generated
  have hX : Continuous e.X := continuous_X_of_admissible h.adm
  have hU : Continuous e.U := N27_1.ForceBarrier.continuous_U_of_admissible h.adm
  have hV : Continuous e.V := hU.add hX
  have hq : 0 < p.q := hp.1
  have hHo : IsOpen (halfDisk 1) :=
    (isOpen_lt continuous_const continuous_im).inter isOpen_ball
  set V : Set ℂ := (fun w => f w - z0) '' halfDisk 1 with hVdef
  have hVc : IsPreconnected V :=
    (((convex_halfSpace_im_gt 0).inter (convex_ball (0 : ℂ) 1)).isPreconnected).image _
      (hfd.continuousOn.sub continuousOn_const)
  have hVo : V ⊆ e.outside t := by rintro _ ⟨w, hw, rfl⟩; exact hout w hw
  have hmem : ∀ w ∈ halfDisk 1, f w - z0 ∈ V := fun w hw => mem_image_of_mem _ hw
  by_cases hin : ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior t
  · exact hzero t ⟨hbt.le, le_rfl⟩ hin x0 hx0
  have hlost : ∀ z ∈ V, z ∉ e.exterior t := by
    intro z hz hzt
    exact hin fun w hw => subset_exterior_of_mem hVc le_rfl hVo hz hzt (hmem w hw)
  have hI2 : (I / 2 : ℂ) ∈ halfDisk 1 :=
    ⟨show 0 < (I / 2 : ℂ).im by simp, by rw [mem_ball_zero_iff]; norm_num⟩
  set τ := e.loss (f (I / 2) - z0) with hτ
  have hloss : ∀ w ∈ halfDisk 1, e.loss (f w - z0) = τ := fun w hw =>
    loss_const hVc hVo hlost (hmem w hw) (hmem _ hI2)
  have hbdd : BddAbove {s | f (I / 2) - z0 ∈ e.exterior s} := by
    refine ⟨t, fun s hs => not_lt.1 fun hts => ?_⟩
    exact hlost _ (hmem _ hI2) (exterior_anti e hts.le hs)
  have hbτ : b ≤ τ := le_csSup hbdd (hb _ hI2)
  have hbmean : ∀ w ∈ halfDisk 1, e.mean p b (f w - z0) = e.extMean p b (f w - z0) :=
    fun w hw => by rw [PlaneRay.mean, if_pos (hb w hw)]
  rcases hbτ.eq_or_lt with hτb | hτb
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [mean_eq_of_loss_eq he hX hq hbank (hb w hw) (hlost _ (hmem w hw)) (hout w hw)
      ((hloss w hw).trans hτb.symm), sub_self]
  -- the chart is lost strictly after `b`
  have hτt : τ ≤ t := csSup_le ⟨b, hb _ hI2⟩ fun s hs => not_lt.1 fun hts =>
    hlost _ (hmem _ hI2) (exterior_anti e hts.le hs)
  have hbefore : ∀ u < τ, ∀ w ∈ halfDisk 1, f w - z0 ∈ e.exterior u := by
    intro u hu w hw
    obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup (s := {s | f (I / 2) - z0 ∈ e.exterior s})
      ⟨b, hb _ hI2⟩ hu
    exact subset_exterior_of_mem hVc (le_csSup hbdd hs |>.trans hτt) hVo (hmem _ hI2) hs (hmem w hw)
      |> fun h => exterior_anti e hus.le h
  have hlimAt : ∀ u, b ≤ u → ∀ x ∈ Ioo (-1 : ℝ) 1, ∃ y, y ∉ e.exterior u ∧
      Tendsto (fun w => f w - z0) (𝓝[halfDisk 1] (x : ℂ)) (𝓝 y) := by
    intro u hu x hx
    obtain ⟨y, hy, hl⟩ := hlim x hx
    refine ⟨y, fun hyu => ?_, hl⟩
    have h1 : y ∈ e.trace u := insert_subset_insert (image_mono (Iic_subset_Iic.2 hu)) hy
    exact (connectedComponentIn_subset _ _ (show pt y ∈ e.domain u from hyu))
      (mem_image_of_mem pt h1)
  set R := 1 - |x0| with hR
  have hR0 : 0 < R := by rw [hR]; linarith [abs_lt.2 hx0]
  set r := R / 4 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set w1 : ℂ := x0 + (r : ℂ) * I with hw1
  have hw1d : ‖w1 - x0‖ = r := by
    rw [hw1, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_pos hr0]
  have hw1S : w1 ∈ ball (x0 : ℂ) (R / 2) ∩ {z : ℂ | 0 < z.im} := by
    refine ⟨by rw [mem_ball, dist_eq_norm, hw1d, hr]; linarith, ?_⟩
    change 0 < w1.im
    simpa [hw1] using hr0
  have hsmall : ∀ w : ℂ, ‖w - x0‖ ≤ r → ‖w‖ < 1 := by
    intro w hw
    have h2 := norm_le_norm_add_norm_sub' w (x0 : ℂ)
    rw [norm_real, Real.norm_eq_abs] at h2
    rw [hr, hR] at hw
    linarith [abs_lt.2 hx0]
  have hw1H : w1 ∈ halfDisk 1 :=
    ⟨hw1S.2, by rw [mem_ball_zero_iff]; exact hsmall w1 hw1d.le⟩
  -- the difference at one interior point is bounded before the loss time
  have hM1 : ∃ M1 : ℝ, ∀ u ∈ Ico b τ,
      |e.extMean p u (f w1 - z0) - e.extMean p b (f w1 - z0)| ≤ M1 := by
    set z1 := f w1 - z0 with hz1
    have h1 : Tendsto (fun u => e.extMean p u z1) (𝓝[<] τ) (𝓝 (e.mean p t z1)) := by
      have h2 := hbank.2 z1 ⟨hout w1 hw1H, hlost _ (hmem w1 hw1H)⟩
      rwa [hloss w1 hw1H] at h2
    have h3 : ∀ᶠ u in 𝓝[<] τ, |e.extMean p u z1| ≤ |e.mean p t z1| + 1 :=
      (h1.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun u hu => hu.le
    obtain ⟨c, hcτ, hc⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h3
    set c' := (max c b + τ) / 2 with hc'
    have hm : max c b < τ := max_lt hcτ hτb
    have hc'τ : c' < τ := by rw [hc']; linarith
    have hcc' : c < c' := by rw [hc']; linarith [le_max_left c b]
    have hbc' : b < c' := by rw [hc']; linarith [le_max_right c b]
    have hcont : ContinuousOn (fun u => e.extMean p u z1) (Icc b c') :=
      extMean_continuousOn he hX hq (hbefore c' hc'τ w1 hw1H) b
    obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨max M2 (|e.mean p t z1| + 1) + |e.extMean p b z1|, fun u hu => ?_⟩
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    rcases le_or_gt u c' with h4 | h4
    · exact (hM2 u ⟨hu.1, h4⟩).trans (le_max_left _ _)
    · exact (hc ⟨hcc'.trans h4, hu.2⟩ : _).trans (le_max_right _ _)
  obtain ⟨M1, hM1⟩ := hM1
  -- bounds for the harmonic parts
  have hcontH : Continuous fun s => |p.C| + (|e.U s| + |p.ρ| * |e.V s| / 2) / Real.sqrt p.q
      + 2 / Real.sqrt p.q * π + |p.ρ| / Real.sqrt p.q * π := by fun_prop
  obtain ⟨MH, hMH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcontH.continuousOn (s := Icc b τ))
  set M := M1 + 16 * (|p.a| + |p.b| + |p.σ|) + 2 * (MH + MH) with hMdef
  set W := ball (x0 : ℂ) r ∩ {z : ℂ | 0 < z.im} with hW
  have hWH : W ⊆ halfDisk 1 := fun w hw =>
    ⟨hw.2, by
      rw [mem_ball_zero_iff]
      exact hsmall w (by rw [← dist_eq_norm]; exact (mem_ball.1 hw.1).le)⟩
  have hbound : ∀ u ∈ Ico b τ, ∀ w ∈ W,
      |e.extMean p u (f w - z0) - e.extMean p b (f w - z0)| ≤ M * barrier x0 r w := by
    intro u hu w hw
    have huV := hbefore u hu.2
    obtain ⟨Φ, hΦd, hΦre, hΦb⟩ := chart_mean he p hfd hfi hb huV (hlimAt b le_rfl)
      (hlimAt u hu.1) hx0
    rw [← hΦre w (hWH hw)]
    refine abs_re_le_barrier hr0 (hΦd.mono hWH) (fun v hv => ?_) (fun x hx hxr => ?_)
      (fun x hx hxr => ?_) hw
    · have hv1 : ‖v - x0‖ < r := by rw [← dist_eq_norm]; exact hv.1
      have hvS : v ∈ ball (x0 : ℂ) (R / 2) ∩ {z : ℂ | 0 < z.im} :=
        ⟨by rw [mem_ball, dist_eq_norm]; rw [hr] at hv1; linarith, hv.2⟩
      have hvw : ‖v - w1‖ ≤ R := by
        have := norm_sub_le_norm_sub_add_norm_sub v (x0 : ℂ) w1
        rw [norm_sub_rev (x0 : ℂ), hw1d] at this
        rw [hr] at hv1 this
        linarith
      refine (hΦb M1 w1 hw1S (hM1 u hu) v hvS hvw).trans ?_
      have h1 := (le_abs_self _).trans (hMH u ⟨hu.1, hu.2.le⟩)
      have h2 := (le_abs_self _).trans (hMH b ⟨le_rfl, hτb.le⟩)
      rw [hMdef]
      linarith
    · have hxH : x ∈ halfDisk 1 := ⟨hx, by rw [mem_ball_zero_iff]; exact hsmall x hxr.le⟩
      exact (hΦd.differentiableAt (hHo.mem_nhds hxH)).continuousAt
    · have hx1 : x.re ∈ Ioo (-1 : ℝ) 1 ∧ (x.re : ℂ) = x := by
        have he' : (x.re : ℂ) = x := Complex.ext (by simp) (by simp [hx])
        refine ⟨?_, he'⟩
        have h1 := hsmall x hxr
        rwa [← he', norm_real, Real.norm_eq_abs, abs_lt] at h1
      have h1 := hzero u ⟨hu.1, hu.2.le.trans hτt⟩ huV x.re hx1.1
      rw [hx1.2] at h1
      refine (h1.mono_left (nhdsWithin_mono x hWH)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [hΦre v (hWH hv), hbmean v (hWH hv), PlaneRay.mean, if_pos (huV v (hWH hv))]
  have hfinal : ∀ w ∈ W, |e.mean p t (f w - z0) - e.mean p b (f w - z0)| ≤ M * barrier x0 r w := by
    intro w hw
    have h1 : Tendsto (fun u => e.extMean p u (f w - z0)) (𝓝[<] τ)
        (𝓝 (e.mean p t (f w - z0))) := by
      have h2 := hbank.2 _ ⟨hout w (hWH hw), hlost _ (hmem w (hWH hw))⟩
      rwa [hloss w (hWH hw)] at h2
    rw [hbmean w (hWH hw)]
    refine le_of_tendsto (h1.sub_const _).abs ?_
    filter_upwards [Ioo_mem_nhdsLT hτb] with u hu
    exact hbound u ⟨hu.1.le, hu.2⟩ w hw
  have hnhds : 𝓝[halfDisk 1] (x0 : ℂ) = 𝓝[W] (x0 : ℂ) := by
    refine le_antisymm (le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_))
      (nhdsWithin_mono _ hWH)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (x0 : ℂ) hr0)]
      with w hw hb'
    exact ⟨hb', hw.1⟩
  rw [hnhds]
  have h1 := (tendsto_barrier x0 hr0 W).const_mul M
  rw [mul_zero] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [Real.norm_eq_abs]
  exact hfinal w hw

end IGBlueprint.PrintedIV.P8d
