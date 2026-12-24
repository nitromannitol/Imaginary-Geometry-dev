import IGBlueprint.Lib.P4R1DThin
import IGBlueprint.Lib.N26_2L
import IGBlueprint.Lib.N37_3Green
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# The mean of a Green law has no logarithmic singularity at a fixed point

A harmonic function on a punctured disk with logarithmic growth is a multiple of `log ‖w - z‖`
plus a harmonic function. The conditional mean of the field, paired with bumps of radius `2⁻ⁿ`
which stay off `z`, is `o(n)`. So the multiple vanishes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric InnerProductSpace Complex
open scoped NNReal ENNReal ComplexConjugate
open QuantumZipper (greenH zeroGFFTestCov)

namespace IGBlueprint.Lib.P4R1D

open IGBlueprint IGBlueprint.Lib

/-! ### Harmonic functions on a punctured disk -/

/-- A bound for the derivative from a bound for the real part. -/
theorem norm_deriv_le_of_abs_re {F : ℂ → ℂ} {w : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 < M)
    (hF : DifferentiableOn ℂ F (ball w ρ)) (hb : ∀ ζ ∈ ball w ρ, |(F ζ).re| ≤ M) :
    ‖deriv F w‖ ≤ 8 * M / ρ := by
  set u : ℂ → ℂ := fun ζ => F (w + ζ) - F w with hu
  have hmem : ∀ ζ ∈ ball (0 : ℂ) ρ, w + ζ ∈ ball w ρ := fun ζ hζ => by
    simpa [mem_ball, dist_eq_norm] using hζ
  have hud : DifferentiableOn ℂ u (ball 0 ρ) :=
    (hF.comp (differentiableOn_id.const_add w) hmem).sub_const _
  have hmaps : MapsTo u (ball 0 ρ) {v | v.re ≤ 2 * M} := fun ζ hζ => by
    have h1 := abs_le.1 (hb _ (hmem ζ hζ))
    have h2 := abs_le.1 (hb w (mem_ball_self hρ))
    show (F (w + ζ) - F w).re ≤ 2 * M
    rw [sub_re]; linarith [h1.2, h2.1]
  have hsphere : ∀ ζ ∈ sphere (0 : ℂ) (ρ / 2), ‖u ζ‖ ≤ 4 * M := fun ζ hζ => by
    have hn : ‖ζ‖ = ρ / 2 := mem_sphere_zero_iff_norm.1 hζ
    have h1 := borelCaratheodory_zero (M := 2 * M) (by positivity) hud hmaps hρ
      (mem_ball_zero_iff.2 (by rw [hn]; linarith)) (by simp [hu])
    refine h1.trans (le_of_eq ?_)
    rw [hn]; field_simp; ring
  have hcl : DiffContOnCl ℂ u (ball 0 (ρ / 2)) :=
    ⟨hud.mono (ball_subset_ball (by linarith)),
      (hud.continuousOn).mono (closure_ball_subset_closedBall.trans
        (closedBall_subset_ball (by linarith)))⟩
  have h1 := norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hρ) hcl hsphere
  have h2 : deriv u 0 = deriv F w := by
    have e : u = fun ζ => F (w + ζ) - F w := hu
    rw [e, deriv_sub_const, deriv_comp_const_add, add_zero]
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp; ring

theorem isPreconnected_punctured (z : ℂ) (r : ℝ) : IsPreconnected (ball z r \ {z}) := by
  have h : (fun p : ℝ × ℝ => z + p.1 * cexp (p.2 * I)) '' (Ioo 0 r ×ˢ univ) = ball z r \ {z} := by
    ext w
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
      have hn : ‖(s : ℂ) * cexp (t * I)‖ = s := by
        rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hs.1]
      refine ⟨?_, fun he => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]; exact hs.2
      · have h1 : (s : ℂ) * cexp (t * I) = 0 := by
          have := mem_singleton_iff.1 he
          exact add_left_cancel (this.trans (add_zero z).symm)
        rw [h1, norm_zero] at hn
        exact hs.1.ne hn
    · rintro ⟨hw, hwz⟩
      refine ⟨(‖w - z‖, arg (w - z)), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 hwz), ?_⟩, mem_univ _⟩, ?_⟩
      · rwa [mem_ball, dist_eq_norm] at hw
      · show z + (‖w - z‖ : ℂ) * cexp (arg (w - z) * I) = w
        rw [norm_mul_exp_arg_mul_I]; ring
  rw [← h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- The real part of a holomorphic function, as a real differentiable function. -/
theorem hasFDerivAt_re {F : ℂ → ℂ} {a w : ℂ} (h : HasDerivAt F a w) :
    HasFDerivAt (fun x => (F x).re)
      (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ)) w :=
  reCLM.hasFDerivAt.comp w (h.hasFDerivAt.restrictScalars ℝ)

theorem re_clm_apply (a x : ℂ) :
    reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ) x = (x * a).re := by
  simp [ContinuousLinearMap.toSpanSingleton_apply]

theorem hasFDerivAt_log_norm {z w : ℂ} (hw : w ≠ z) :
    HasFDerivAt (fun x => Real.log ‖x - z‖)
      (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (w - z)⁻¹).restrictScalars ℝ)) w := by
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hw
  have h1 : HasDerivAt (fun x => (x - z) / (w - z)) (w - z)⁻¹ w := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id w).sub_const z).mul_const (w - z)⁻¹
  have h2 : HasDerivAt (fun x => Complex.log ((x - z) / (w - z))) (w - z)⁻¹ w := by
    have h3 : HasDerivAt Complex.log 1 ((w - z) / (w - z)) := by
      rw [div_self hwz]
      simpa using hasDerivAt_log one_mem_slitPlane
    simpa [Function.comp_def] using h3.comp w h1
  refine ((hasFDerivAt_re h2).add_const (Real.log ‖w - z‖)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hw] with x hx
  have hxz : x - z ≠ 0 := sub_ne_zero.2 hx
  rw [log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hxz) (norm_ne_zero_iff.2 hwz)]
  ring

/-- **Bôcher.** A harmonic function on a punctured disk with logarithmic growth. -/
theorem bocher_log {z : ℂ} {r C : ℝ} (hr : 0 < r) {v : ℂ → ℝ}
    (hv : HarmonicOnNhd v (ball z r \ {z}))
    (hC : ∀ w ∈ ball z r \ {z}, |v w| ≤ C * (1 + Real.log (1 + ‖w - z‖⁻¹))) :
    ∃ (c : ℝ) (H : ℂ → ℝ), HarmonicOnNhd H (ball z r) ∧
      ∀ w ∈ ball z r \ {z}, v w = c * Real.log ‖w - z‖ + H w := by
  have hopen : IsOpen (ball z r \ {z}) := isOpen_ball.sdiff isClosed_singleton
  set g : ℂ → ℂ := fun w => fderiv ℝ v w 1 - I * fderiv ℝ v w I with hg
  have hgd : DifferentiableOn ℂ g (ball z r \ {z}) := fun w hw =>
    (HarmonicAt.differentiableAt_complex_partial (hv w hw)).differentiableWithinAt
  -- on a small disk, `v` is the real part of `F` and `g = F'`
  have hloc : ∀ w ∈ ball z r \ {z}, ∀ ρ > 0, ball w ρ ⊆ ball z r \ {z} →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball w ρ) ∧ (∀ ζ ∈ ball w ρ, (F ζ).re = v ζ) ∧
        g w = deriv F w ∧ HasFDerivAt v
          (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (g w)).restrictScalars ℝ)) w := by
    intro w _ ρ hρ hsub
    obtain ⟨F, hF, he⟩ := (hv.mono hsub).exists_analyticOnNhd_ball_re_eq
    have h1 : HasDerivAt F (deriv F w) w :=
      (hF w (mem_ball_self hρ)).differentiableAt.hasDerivAt
    have h2 : HasFDerivAt v
        (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F w)).restrictScalars ℝ)) w := by
      refine (hasFDerivAt_re h1).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds w hρ] with ζ hζ using (he hζ).symm
    have h3 : g w = deriv F w := by
      simp only [hg, h2.fderiv, re_clm_apply, one_mul]
      apply Complex.ext <;> simp
    exact ⟨F, hF.differentiableOn, fun ζ hζ => he hζ, h3, h3 ▸ h2⟩
  set G : ℂ → ℂ := fun w => (w - z) * g w with hG
  set C₁ : ℝ := max C 1 with hC₁
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hbound : ∀ w, w ≠ z → ‖w - z‖ < r / 2 →
      ‖G w‖ ≤ 16 * C₁ * (1 + Real.log (1 + 2 * ‖w - z‖⁻¹)) := by
    intro w hwz hwr
    set t := ‖w - z‖ with ht
    have ht0 : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hwz)
    have hsub : ball w (t / 2) ⊆ ball z r \ {z} := fun ζ hζ => by
      rw [mem_ball, dist_eq_norm] at hζ
      refine ⟨?_, fun he => ?_⟩
      · rw [mem_ball, dist_eq_norm]
        have := norm_sub_le_norm_sub_add_norm_sub ζ w z
        linarith
      · rw [mem_singleton_iff.1 he, ← norm_neg, neg_sub, ← ht] at hζ
        linarith
    have hw : w ∈ ball z r \ {z} := hsub (mem_ball_self (half_pos ht0))
    obtain ⟨F, hF, hre, hgF, -⟩ := hloc w hw _ (half_pos ht0) hsub
    set L := 1 + Real.log (1 + 2 * t⁻¹) with hL
    have hL1 : 1 ≤ L := le_add_of_nonneg_right
      (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
    have hb : ∀ ζ ∈ ball w (t / 2), |(F ζ).re| ≤ C₁ * L := fun ζ hζ => by
      rw [hre ζ hζ]
      have hζ' := hsub hζ
      have hζz : t / 2 ≤ ‖ζ - z‖ := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub w ζ z
        rw [mem_ball, dist_eq_norm, norm_sub_rev] at hζ
        linarith
      have h1 : ‖ζ - z‖⁻¹ ≤ 2 * t⁻¹ := by
        rw [show 2 * t⁻¹ = (t / 2)⁻¹ by rw [inv_div, div_eq_mul_inv]]
        exact inv_anti₀ (half_pos ht0) hζz
      have h2 : Real.log (1 + ‖ζ - z‖⁻¹) ≤ Real.log (1 + 2 * t⁻¹) :=
        Real.log_le_log (by positivity) (by linarith)
      have h3 : 0 ≤ Real.log (1 + ‖ζ - z‖⁻¹) :=
        Real.log_nonneg (le_add_of_nonneg_right (by positivity))
      exact (hC ζ hζ').trans (mul_le_mul (le_max_left _ _) (by rw [hL]; linarith)
        (by linarith) hC₁0.le)
    have h1 := norm_deriv_le_of_abs_re (half_pos ht0) (mul_pos hC₁0 (lt_of_lt_of_le one_pos hL1)) hF hb
    rw [← hgF] at h1
    calc ‖G w‖ = t * ‖g w‖ := by rw [hG, norm_mul]
      _ ≤ t * (8 * (C₁ * L) / (t / 2)) := mul_le_mul_of_nonneg_left h1 ht0.le
      _ = 16 * C₁ * L := by field_simp; ring
  have hGd : DifferentiableOn ℂ G (ball z r \ {z}) :=
    (differentiableOn_id.sub_const z).mul hgd
  have hsmall : Tendsto (fun w => G w * (w - z)) (𝓝[≠] z) (𝓝 0) := by
    have hn : Tendsto (fun w : ℂ => ‖w - z‖) (𝓝[≠] z) (𝓝 0) := by
      have : Tendsto (fun w : ℂ => ‖w - z‖) (𝓝 z) (𝓝 ‖z - z‖) :=
        ((continuous_id.sub continuous_const).norm).tendsto z
      rw [sub_self, norm_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    set f : ℝ → ℝ := fun t => 16 * C₁ * (t + (t * Real.log (t + 2) - t * Real.log t)) with hf
    have hf0 : Tendsto f (𝓝 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun t : ℝ => t * Real.log (t + 2)) 0 :=
        continuousAt_id.mul ((continuousAt_id.add continuousAt_const).log (by norm_num))
      have h2 : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
      have h3 : ContinuousAt f 0 :=
        (continuousAt_id.add (h1.sub h2.continuousAt)).const_mul (16 * C₁)
      have h4 := h3.tendsto
      rwa [show f 0 = 0 by simp [hf]] at h4
    refine squeeze_zero_norm' ?_ (hf0.comp hn)
    have hnear : ∀ᶠ w in 𝓝[≠] z, ‖w - z‖ < r / 2 := hn.eventually_lt_const (half_pos hr)
    filter_upwards [hnear, self_mem_nhdsWithin] with w hw hwz
    have ht0 : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hwz)
    have e : Real.log (1 + 2 * ‖w - z‖⁻¹) = Real.log (‖w - z‖ + 2) - Real.log ‖w - z‖ := by
      rw [← Real.log_div (by positivity) ht0.ne']
      congr 1; field_simp
    rw [norm_mul, Function.comp_apply, hf]
    refine (mul_le_mul_of_nonneg_right (hbound w hwz hw) ht0.le).trans (le_of_eq ?_)
    rw [e]; ring
  have ho : (fun w => G w - G z) =o[𝓝[≠] z] fun w => (w - z)⁻¹ := by
    have h0 : G z = 0 := by simp [hG]
    refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw h
      exact absurd (inv_eq_zero.1 h) (sub_ne_zero.2 hw)
    · simp only [h0, sub_zero, div_inv_eq_mul]
      exact hsmall
  set G₁ : ℂ → ℂ := Function.update G z (limUnder (𝓝[≠] z) G) with hG₁
  have hG₁d : DifferentiableOn ℂ G₁ (ball z r) :=
    differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds z hr) hGd ho
  set c : ℂ := G₁ z with hc
  have hk : DifferentiableOn ℂ (dslope G₁ z) (ball z r) :=
    (differentiableOn_dslope (ball_mem_nhds z hr)).2 hG₁d
  obtain ⟨K, hK⟩ := hk.isExactOn_ball
  set q : ℂ → ℝ := fun w => v w - (K w).re with hq
  have hqd : ∀ w ∈ ball z r \ {z}, HasFDerivAt q
      (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ (c * (w - z)⁻¹)).restrictScalars ℝ)) w := by
    intro w hw
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hopen w hw
    obtain ⟨-, -, -, -, h1⟩ := hloc w hw ρ hρ hsub
    have h2 := h1.sub (hasFDerivAt_re (hK w hw.1))
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    have hwz : w - z ≠ 0 := sub_ne_zero.2 hw.2
    have e : g w - dslope G₁ z w = c * (w - z)⁻¹ := by
      have h3 : G₁ w = (w - z) * g w := by rw [hG₁, Function.update_of_ne hw.2]
      rw [dslope_of_ne _ hw.2, slope_def_field, h3, ← hc]
      field_simp; ring
    rw [sub_apply, re_clm_apply, re_clm_apply, re_clm_apply, ← e]
    simp only [hg, mul_sub, sub_re]
  have him : c.im = 0 := by
    set ρ : ℝ := r / 2 with hρ
    have hρ0 : 0 < ρ := half_pos hr
    have hmem : ∀ θ : ℝ, circleMap z ρ θ ∈ ball z r \ {z} := fun θ => by
      refine ⟨?_, circleMap_ne_center hρ0.ne'⟩
      rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ0]
      linarith
    have hd : ∀ θ : ℝ, HasDerivAt (fun θ => q (circleMap z ρ θ) + c.im * θ) 0 θ := by
      intro θ
      have h1 := (hqd _ (hmem θ)).comp_hasDerivAt θ (hasDerivAt_circleMap z ρ θ)
      have h2 : HasDerivAt (fun θ => q (circleMap z ρ θ) + c.im * θ)
          (reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ
            (c * (circleMap z ρ θ - z)⁻¹)).restrictScalars ℝ) (circleMap 0 ρ θ * I)
            + c.im * 1) θ :=
        h1.add ((hasDerivAt_id θ).const_mul c.im)
      have e : circleMap 0 ρ θ * I * (c * (circleMap z ρ θ - z)⁻¹) = I * c := by
        have h0 : circleMap 0 ρ θ ≠ 0 := circleMap_ne_center hρ0.ne'
        rw [circleMap_sub_center]; field_simp
      rw [re_clm_apply, e, mul_one, I_mul_re, neg_add_cancel] at h2
      exact h2
    have h1 := is_const_of_deriv_eq_zero (fun θ => (hd θ).differentiableAt)
      (fun θ => (hd θ).deriv) (2 * Real.pi) 0
    have h2 : circleMap z ρ (2 * Real.pi) = circleMap z ρ 0 := by
      have := periodic_circleMap z ρ 0
      rwa [zero_add] at this
    simp only [h2, mul_zero, add_zero] at h1
    have h3 : c.im * (2 * Real.pi) = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_right (by positivity)
  set p : ℂ → ℝ := fun w => q w - c.re * Real.log ‖w - z‖ with hp
  have hpd : ∀ w ∈ ball z r \ {z}, HasFDerivAt p (0 : ℂ →L[ℝ] ℝ) w := by
    intro w hw
    have h1 := (hqd w hw).sub ((hasFDerivAt_log_norm hw.2).const_mul c.re)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
    rw [sub_apply, smul_apply, re_clm_apply, re_clm_apply, smul_eq_mul, zero_apply]
    have h2 : (x * (c * (w - z)⁻¹)).re = c.re * (x * (w - z)⁻¹).re := by
      rw [show x * (c * (w - z)⁻¹) = c * (x * (w - z)⁻¹) by ring, mul_re, him, zero_mul, sub_zero]
    rw [h2, sub_self]
  have hw₀ : z + (r / 2 : ℝ) ∈ ball z r \ {z} := by
    have hr2 : 0 < r / 2 := half_pos hr
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_of_pos hr2]
      linarith
    · have h1 : ((r / 2 : ℝ) : ℂ) = 0 := by
        exact add_left_cancel ((mem_singleton_iff.1 h).trans (add_zero z).symm)
      exact hr2.ne' (ofReal_eq_zero.1 h1)
  set κ := p (z + (r / 2 : ℝ)) with hκ
  have hconst : ∀ w ∈ ball z r \ {z}, p w = κ := fun w hw =>
    hopen.is_const_of_fderiv_eq_zero (isPreconnected_punctured z r)
      (fun y hy => (hpd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hpd y hy).fderiv) hw hw₀
  refine ⟨c.re, fun w => (K w + κ).re, ?_, fun w hw => ?_⟩
  · have hKa : AnalyticOnNhd ℂ (fun w => K w + κ) (ball z r) :=
      (DifferentiableOn.add_const (κ : ℂ)
        (fun w hw => (hK w hw).differentiableAt.differentiableWithinAt)).analyticOnNhd isOpen_ball
    exact fun w hw => (hKa w hw).harmonicAt_re
  · have h1 := hconst w hw
    simp only [hp, hq] at h1
    simp only [add_re, ofReal_re]
    linarith

/-! ### Bumps beside a point -/

/-- A fixed bump at `1/2`, supported in the disk of radius `1/4`. -/
def bump₀ : ContDiffBump (1 / 2 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

theorem bump₀_mem {u : ℂ} (hu : bump₀ u ≠ 0) : ‖u - 1 / 2‖ < 1 / 4 := by
  have h : u ∈ Function.support bump₀ := hu
  rw [bump₀.support_eq, mem_ball, dist_eq_norm] at h
  exact h

theorem bump₀_norm {u : ℂ} (hu : bump₀ u ≠ 0) : 1 / 4 ≤ ‖u‖ ∧ ‖u‖ ≤ 3 / 4 := by
  have h := bump₀_mem hu
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h3 := norm_sub_norm_le (1 / 2 : ℂ) u
  have h4 := norm_sub_norm_le u (1 / 2 : ℂ)
  rw [norm_sub_rev] at h3
  constructor <;> linarith

theorem integrable_mul_bump₀ {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall (1 / 2) (1 / 4))) :
    Integrable fun u => f u * bump₀ u := by
  have h : IntegrableOn (fun u => f u * bump₀ u) (closedBall (1 / 2) (1 / 4)) :=
    (hf.mul bump₀.continuous.continuousOn).integrableOn_compact (isCompact_closedBall _ _)
  refine h.integrable_of_forall_notMem_eq_zero fun u hu => ?_
  have h0 : bump₀ u = 0 := bump₀.zero_of_le_dist (not_le.1 (mt mem_closedBall.2 hu)).le
  rw [h0, mul_zero]

/-- The bump of scale `r` beside `z`. -/
def sideBump (z : ℂ) (r : ℝ) (x : ℂ) : ℝ := bump₀ ((x - z) / r) / r ^ 2

theorem tsupport_sideBump (z : ℂ) {r : ℝ} (hr : 0 < r) :
    tsupport (sideBump z r) ⊆ closedBall (z + r / 2) (r / 4) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closedBall
  have h1 := bump₀_mem (u := (x - z) / r) fun h => hx (by simp [sideBump, h])
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have e : x - (z + r / 2) = r * ((x - z) / r - 1 / 2) := by field_simp; ring
  rw [mem_closedBall, dist_eq_norm, e, norm_mul, norm_real, Real.norm_of_nonneg hr.le]
  nlinarith

theorem tsupport_sideBump_punctured (z : ℂ) {r ρ : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    tsupport (sideBump z r) ⊆ ball z ρ \ {z} := by
  refine (tsupport_sideBump z hr).trans fun x hx => ?_
  rw [mem_closedBall, dist_eq_norm] at hx
  have h2 : ‖(r : ℂ) / 2‖ = r / 2 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hr.le]; norm_num
  have h3 := norm_le_norm_add_norm_sub' (x - z) ((r : ℂ) / 2)
  have h4 := norm_le_norm_add_norm_sub' ((r : ℂ) / 2) (x - z)
  rw [norm_sub_rev ((r : ℂ) / 2)] at h4
  rw [show x - z - (r : ℂ) / 2 = x - (z + r / 2) by ring] at h3 h4
  refine ⟨?_, fun he => ?_⟩
  · rw [mem_ball, dist_eq_norm]; linarith
  · rw [mem_singleton_iff.1 he, sub_self, norm_zero] at h4
    rw [mem_singleton_iff.1 he] at hx
    linarith

/-- The bump of scale `r` beside `z` as a test function on the half plane. -/
def sideTest (z : ℂ) (r : ℝ) (hr : 0 < r) (hrz : r ≤ z.im) : HTest :=
  ⟨sideBump z r,
    (bump₀.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans (tsupport_sideBump z hr)),
    fun x hx => by
      have h1 := tsupport_sideBump z hr hx
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at h1
      have h2 := (le_abs_self _).trans ((abs_im_le_norm (z + r / 2 - x)).trans h1)
      have h3 : (z + (r : ℂ) / 2 - x).im = z.im - x.im := by simp
      show 0 < x.im
      linarith⟩

theorem integral_mul_sideBump (z : ℂ) {r : ℝ} (hr : 0 < r) (f : ℂ → ℝ) :
    ∫ x, f x * sideBump z r x = ∫ u, f (z + r * u) * bump₀ u := by
  set F : ℂ → ℝ := fun x => f x * sideBump z r x with hF
  have h1 := Measure.integral_comp_smul (volume : Measure ℂ) (fun x => F (z + x)) r
  rw [integral_add_left_eq_self F z, finrank_real_complex, smul_eq_mul,
    abs_of_pos (inv_pos.2 (pow_pos hr 2))] at h1
  have h2 : ∀ u : ℂ, F (z + r • u) = (r ^ 2)⁻¹ * (f (z + r * u) * bump₀ u) := fun u => by
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    simp only [hF, sideBump, real_smul, add_sub_cancel_left, mul_div_cancel_left₀ _ hr']
    ring
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  exact (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hr.ne')) h1).symm

/-- The Green energy of the bump, in the coordinates of the bump. -/
def bumpGreen (z : ℂ) (r : ℝ) (p : ℂ × ℂ) : ℝ :=
  bump₀ p.1 * bump₀ p.2 * greenH (z + r * p.1) (z + r * p.2)

theorem cov_sideTest (z : ℂ) {r : ℝ} (hr : 0 < r) (hrz : r ≤ z.im) :
    Integrable (bumpGreen z r) ((volume : Measure ℂ).prod volume) ∧
      zeroGFFTestCov (hWin : Set ℂ) (sideTest z r hr hrz) (sideTest z r hr hrz) =
        ∫ p, bumpGreen z r p ∂((volume : Measure ℂ).prod volume) := by
  set φ := sideTest z r hr hrz with hφ
  set F : ℂ × ℂ → ℝ := fun p => φ p.1 * φ p.2 * greenH p.1 p.2 with hF
  have hFi : Integrable F ((volume : Measure ℂ).prod volume) := N37_3.integrable_testGreen φ
  have h2 : ∀ p : ℂ × ℂ, F ((z, z) + r • p) = (r ^ 4)⁻¹ * bumpGreen z r p := fun p => by
    have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have e : ∀ u : ℂ, φ (z + r * u) = bump₀ u / r ^ 2 := fun u => by
      show sideBump z r (z + r * u) = _
      rw [sideBump, add_sub_cancel_left, mul_div_cancel_left₀ _ hr']
    simp only [hF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, real_smul, e,
      bumpGreen]
    ring
  have hr4 : (r ^ 4 : ℝ) ≠ 0 := pow_ne_zero 4 hr.ne'
  constructor
  · have h3 := ((hFi.comp_add_left (z, z)).comp_smul hr.ne').const_mul (r ^ 4)
    refine h3.congr (Eventually.of_forall fun p => ?_)
    simp only [h2, mul_inv_cancel_left₀ hr4]
  · have h1 := Measure.integral_comp_smul ((volume : Measure ℂ).prod volume)
      (fun p => F ((z, z) + p)) r
    rw [integral_add_left_eq_self F (z, z), Module.finrank_prod, finrank_real_complex, smul_eq_mul,
      abs_of_pos (inv_pos.2 (pow_pos hr _))] at h1
    simp only [h2] at h1
    rw [integral_const_mul] at h1
    rw [N37_3.zeroGFFTestCov_hWin, ← integral_prod F hFi]
    exact (mul_left_cancel₀ (inv_ne_zero hr4) h1).symm

theorem greenH_scale {z u v : ℂ} {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ z.im / 2)
    (hu : ‖u‖ ≤ 3 / 4) (hv : ‖v‖ ≤ 3 / 4) (huv : u ≠ v) :
    greenH (z + r * u) (z + r * v) ≤
      greenH (z + s * u) (z + s * v) + (Real.log 3 + Real.log (s / r)) := by
  have hs0 : 0 < s := hr.trans_le hrs
  have hy : 0 < z.im := by linarith
  have hn : ‖u - v‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 huv)
  have key : ∀ t : ℝ, 0 < t → t ≤ z.im / 2 →
      z.im ≤ ‖z + t * u - conj (z + t * v)‖ ∧ ‖z + t * u - conj (z + t * v)‖ ≤ 3 * z.im ∧
      ‖z + t * u - (z + t * v)‖ = t * ‖u - v‖ := by
    intro t ht htz
    have e : z + t * u - conj (z + t * v) = (z - conj z) + t * (u - conj v) := by
      rw [map_add, map_mul, conj_ofReal]; ring
    have h1 : ‖z - conj z‖ = 2 * z.im := by
      rw [sub_conj, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h2 : ‖(t : ℂ) * (u - conj v)‖ ≤ z.im := by
      have h3 : ‖u - conj v‖ ≤ 3 / 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_conj]; linarith
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      nlinarith [norm_nonneg (u - conj v)]
    have h4 := norm_add_le (z - conj z) ((t : ℂ) * (u - conj v))
    have h5 := norm_sub_norm_le (z - conj z) (-((t : ℂ) * (u - conj v)))
    rw [sub_neg_eq_add, norm_neg] at h5
    rw [e]
    refine ⟨by linarith, by linarith, ?_⟩
    rw [show z + t * u - (z + t * v) = t * (u - v) by ring, norm_mul, norm_real,
      Real.norm_of_nonneg ht.le]
  obtain ⟨-, hr2, hr3⟩ := key r hr (hrs.trans hs)
  obtain ⟨hs1, -, hs3⟩ := key s hs0 hs
  obtain ⟨hr1, -, -⟩ := key r hr (hrs.trans hs)
  unfold greenH
  rw [hr3, hs3, Real.log_mul hr.ne' hn, Real.log_mul hs0.ne' hn, Real.log_div hs0.ne' hr.ne']
  have h1 := Real.log_le_log (lt_of_lt_of_le hy hr1) hr2
  have h2 := Real.log_le_log hy hs1
  rw [Real.log_mul three_ne_zero hy.ne'] at h1
  linarith

theorem cov_sideTest_le (z : ℂ) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ z.im / 2)
    (hrz : r ≤ z.im) (hsz : s ≤ z.im) :
    zeroGFFTestCov (hWin : Set ℂ) (sideTest z r hr hrz) (sideTest z r hr hrz) ≤
      zeroGFFTestCov (hWin : Set ℂ) (sideTest z s (hr.trans_le hrs) hsz)
        (sideTest z s (hr.trans_le hrs) hsz) +
        (Real.log 3 + Real.log (s / r)) * (∫ u, bump₀ u) ^ 2 := by
  obtain ⟨i1, e1⟩ := cov_sideTest z hr hrz
  obtain ⟨i2, e2⟩ := cov_sideTest z (hr.trans_le hrs) hsz
  set K := Real.log 3 + Real.log (s / r) with hK
  have i3 : Integrable (fun p : ℂ × ℂ => bump₀ p.1 * bump₀ p.2 * K)
      ((volume : Measure ℂ).prod volume) :=
    (bump₀.integrable.mul_prod bump₀.integrable).mul_const K
  have e3 : ∫ p : ℂ × ℂ, bump₀ p.1 * bump₀ p.2 * K ∂((volume : Measure ℂ).prod volume) =
      K * (∫ u, bump₀ u) ^ 2 := by
    rw [integral_mul_const, integral_prod_mul (fun y => bump₀ y) (fun y => bump₀ y)]
    ring
  rw [e1, e2, ← e3, ← integral_add i2 i3]
  refine integral_mono_ae i1 (i2.add i3) ?_
  filter_upwards [LQGMetric.ae_ne_diag] with p hp
  by_cases h1 : bump₀ p.1 = 0
  · simp [bumpGreen, h1]
  by_cases h2 : bump₀ p.2 = 0
  · simp [bumpGreen, h2]
  have h := mul_le_mul_of_nonneg_left
    (greenH_scale hr hrs hs (bump₀_norm h1).2 (bump₀_norm h2).2 hp)
    (mul_nonneg (bump₀.nonneg (x := p.1)) (bump₀.nonneg (x := p.2)))
  rw [mul_add] at h
  exact h

/-! ### The mean on the bumps -/

/-- Gaussian tails with variance at most linear in `n`: the variables are `o(n)`. -/
theorem ae_eventually_abs_le_of_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ n, AEMeasurable (Y n) P) {a B : ℝ} (ha : 0 < a)
    (hmom : ∀ (n : ℕ) (t : ℝ), 0 < t → ∫⁻ ω, ENNReal.ofReal (Real.exp |t * Y n ω|) ∂P ≤
      2 * ENNReal.ofReal (Real.exp (t * B + t ^ 2 * (a * (n + 1)) / 2)))
    {ε : ℝ} (hε : 0 < ε) : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, |Y n ω| ≤ ε * n := by
  set t := ε / a with ht
  have ht0 : 0 < t := div_pos hε ha
  set D := t * B + ε ^ 2 / (2 * a) with hD
  set q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(ε ^ 2 / (2 * a)))) with hq
  have hq1 : q < 1 := ENNReal.ofReal_lt_one.2 (by
    rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity)
  have hP : ∀ n : ℕ, P {ω | ε * n < |Y n ω|} ≤ 2 * ENNReal.ofReal (Real.exp D) * q ^ n := by
    intro n
    have h1 : {ω | ε * n < |Y n ω|} ⊆
        {ω | ENNReal.ofReal (Real.exp (t * (ε * n))) ≤ ENNReal.ofReal (Real.exp |t * Y n ω|)} := by
      intro ω hω
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [abs_mul, abs_of_pos ht0]
      exact mul_le_mul_of_nonneg_left hω.le ht0.le
    refine (measure_mono h1).trans ((meas_ge_le_lintegral_div
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (Real.measurable_exp.comp_aemeasurable
          (continuous_abs.measurable.comp_aemeasurable ((hY n).const_mul t))))
      (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top).trans ?_)
    refine ENNReal.div_le_of_le_mul ((hmom n t ht0).trans (le_of_eq ?_))
    have e : t * B + t ^ 2 * (a * (n + 1)) / 2 =
        D + (n : ℝ) * -(ε ^ 2 / (2 * a)) + t * (ε * n) := by
      rw [hD, ht]; field_simp; ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_nat_mul,
      ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le _)),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (Real.exp_pos _).le, ← hq]
    ring
  have hsum : ∑' n : ℕ, P {ω | ε * n < |Y n ω|} ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hP)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hq1).ne')
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω] with n hn
  exact not_lt.1 hn

/-- The scales `2⁻ⁿ Im z / 2`. -/
def scale (z : ℂ) (n : ℕ) : ℝ := z.im / 2 * (1 / 2) ^ n

/-- **The mean has no logarithmic singularity at a fixed point.** -/
theorem ae_extend_at {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {b : Steps} (hb : b.valid) {h : Ω → HField}
    (hlaw : HasLawOn P h b.law) (hG : G ≤ mΩ) {M : Ω → HField}
    {A : Ω → Set ℂ} (hM : GreenGiven P G h M A)
    (hA : ∀ᵐ ω ∂P, IsOpen (A ω) ∧ A ω ⊆ QuantumZipper.H) {z : ℂ} (hz : z ∈ QuantumZipper.H) :
    ∀ᵐ ω ∂P, ∀ (r C : ℝ) (v : ℂ → ℝ), 0 < r → HarmonicOnNhd v (ball z r \ {z}) →
      (∀ w ∈ ball z r \ {z}, |v w| ≤ C * (1 + Real.log (1 + ‖w - z‖⁻¹))) →
      Represents (M ω) (ball z r \ {z}) v →
      ∃ V, HarmonicOnNhd V (ball z r) ∧ EqOn V v (ball z r \ {z}) := by
  have hy : 0 < z.im := hz
  obtain ⟨h', hgff, hcond⟩ := exists_gff_mean hb hlaw hM hA
  obtain ⟨B, hB⟩ := (N25_6Fin.mean_spec hb).2.1
  have hs0 : 0 < z.im / 2 := half_pos hy
  have hsz : z.im / 2 ≤ z.im := by linarith
  have hr0 : ∀ n, 0 < scale z n := fun n => mul_pos hs0 (by positivity)
  have hrs : ∀ n, scale z n ≤ z.im / 2 := fun n =>
    mul_le_of_le_one_right hs0.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hrz : ∀ n, scale z n ≤ z.im := fun n => (hrs n).trans hsz
  set φ : ℕ → HTest := fun n => sideTest z (scale z n) (hr0 n) (hrz n) with hφ
  set I₀ := ∫ u, bump₀ u with hI
  have hI0 : 0 < I₀ := bump₀.integral_pos
  set V₀ := zeroGFFTestCov (hWin : Set ℂ) (sideTest z _ hs0 hsz) (sideTest z _ hs0 hsz) with hV
  set a := |V₀| + (Real.log 3 + Real.log 2) * I₀ ^ 2 + 1 with ha
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha0 : 0 < a := by positivity
  have hlog : ∀ n, Real.log (z.im / 2 / scale z n) = n * Real.log 2 := fun n => by
    rw [scale, div_mul_cancel_left₀ hs0.ne', ← inv_pow, one_div, inv_inv, Real.log_pow]
  have hvar : ∀ n, zeroGFFTestCov (hWin : Set ℂ) (φ n) (φ n) ≤ a * (n + 1) := fun n => by
    have h1 := cov_sideTest_le z (hr0 n) (hrs n) le_rfl (hrz n) hsz
    rw [hlog, ← hV, ← hI] at h1
    refine h1.trans ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h4 := le_abs_self V₀
    have h5 : 0 ≤ |V₀| * n := by positivity
    have h6 : 0 ≤ Real.log 3 * I₀ ^ 2 * n := by positivity
    have h7 : 0 ≤ Real.log 2 * I₀ ^ 2 := by positivity
    rw [ha]; nlinarith
  have hc : ∀ n, |∫ x, b.mean x * φ n x| ≤ B * I₀ := fun n => by
    have e : ∫ x, b.mean x * φ n x = ∫ u, b.mean (z + scale z n * u) * bump₀ u :=
      integral_mul_sideBump z (hr0 n) b.mean
    rw [e, hI, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (bump₀.integrable.const_mul B)
      (Eventually.of_forall fun u => ?_)
    by_cases hu : bump₀ u = 0
    · simp [hu]
    have hmem : z + scale z n * u ∈ QuantumZipper.H := by
      have h1 : z + scale z n * u = z + (scale z n : ℂ) * ((z + scale z n * u - z) / scale z n) := by
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (hr0 n).ne')]
      refine (φ n).tsupport_subset (subset_tsupport _ ?_)
      show sideBump z (scale z n) (z + scale z n * u) ≠ 0
      rw [sideBump, add_sub_cancel_left,
        mul_div_cancel_left₀ _ (ofReal_ne_zero.2 (hr0 n).ne')]
      exact div_ne_zero hu (pow_ne_zero 2 (hr0 n).ne')
    rw [norm_mul, Real.norm_of_nonneg (bump₀.nonneg (x := u)), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB _ hmem) bump₀.nonneg
  have hmeas : ∀ n, AEMeasurable (fun ω => M ω (φ n)) P := fun n =>
    ((stronglyMeasurable_condExp.mono hG).measurable.aemeasurable).congr (hcond (φ n)).symm
  have hmom : ∀ (n : ℕ) (t : ℝ), 0 < t →
      ∫⁻ ω, ENNReal.ofReal (Real.exp |t * M ω (φ n)|) ∂P ≤
        2 * ENNReal.ofReal (Real.exp (t * (B * I₀) + t ^ 2 * (a * (n + 1)) / 2)) := by
    intro n t ht
    have hX := hgff.2.2.gaussian.hasGaussianLaw_eval (φ n)
    have hX0 := hgff.2.2.centered (φ n)
    have hXv : Var[fun ω => h' ω (φ n) - ∫ x, b.mean x * φ n x; P] =
        zeroGFFTestCov (hWin : Set ℂ) (φ n) (φ n) := by
      rw [← covariance_self hX.aemeasurable]
      exact hgff.2.2.covariance_eq (φ n) (φ n)
    have hY : condExp G P (fun ω => (h' ω (φ n) - ∫ x, b.mean x * φ n x) +
        ∫ x, b.mean x * φ n x) =ᵐ[P] fun ω => M ω (φ n) := by
      have e : (fun ω => (h' ω (φ n) - ∫ x, b.mean x * φ n x) + ∫ x, b.mean x * φ n x) =
          fun ω => h' ω (φ n) := funext fun ω => sub_add_cancel _ _
      rw [e]
      exact (hcond (φ n)).symm
    refine (N26_2.lintegral_exp_abs_condExp_le (mΩ := mΩ) hG hX hX0 _ t hY).trans ?_
    rw [hXv]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add ?_ ?_))) _
    · rw [abs_mul, abs_of_pos ht]
      exact mul_le_mul_of_nonneg_left (hc n) ht.le
    · exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hvar n) (sq_nonneg t)) two_pos.le
  have hae : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, |M ω (φ n)| ≤ 1 / (m + 1) * n :=
    ae_all_iff.2 fun m => ae_eventually_abs_le_of_moments hmeas ha0 hmom (by positivity)
  filter_upwards [hae] with ω hω r C v hr hv hC hrep
  obtain ⟨c, H, hH, he⟩ := bocher_log hr hv hC
  refine ⟨H, hH, fun w hw => ?_⟩
  suffices hc0 : c = 0 by rw [he w hw, hc0, zero_mul, zero_add]
  by_contra hc0
  have hHc : ContinuousOn H (closedBall z (r / 2)) := fun x hx =>
    (hH x (closedBall_subset_ball (half_lt_self hr) hx)).1.continuousAt.continuousWithinAt
  obtain ⟨CH, hCH⟩ := (isCompact_closedBall z (r / 2)).exists_bound_of_continuousOn hHc
  have hlogc : ContinuousOn (fun u : ℂ => Real.log ‖u‖) (closedBall (1 / 2) (1 / 4)) := by
    refine (continuous_norm.continuousOn).log fun u hu h0 => ?_
    rw [norm_eq_zero.1 h0, mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hu
    norm_num at hu
  have hL := integrable_mul_bump₀ hlogc
  set L := ∫ u, Real.log ‖u‖ * bump₀ u with hLdef
  set K := |c| * |Real.log (z.im / 2)| * I₀ + |c| * |L| + CH * I₀ with hK
  set α := |c| * Real.log 2 * I₀ with hα
  have hα0 : 0 < α := mul_pos (mul_pos (abs_pos.2 hc0) h2) hI0
  have hsmall : ∀ᶠ n in atTop, scale z n ≤ r / 2 := by
    have h1 : Tendsto (scale z) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (z.im / 2)
      rwa [mul_zero] at this
    exact h1.eventually_le_const (half_pos hr)
  have hlow : ∀ᶠ n : ℕ in atTop, α * n - K ≤ |M ω (φ n)| := by
    filter_upwards [hsmall] with n hn
    have hrn := hr0 n
    have hsupp : tsupport (sideBump z (scale z n)) ⊆ ball z r \ {z} :=
      tsupport_sideBump_punctured z hrn (hn.trans (half_le_self hr.le))
    have e1 : M ω (φ n) = ∫ x, (c * Real.log ‖x - z‖ + H x) * sideBump z (scale z n) x := by
      rw [hrep (φ n) hsupp]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show v x * sideBump z (scale z n) x = _
      by_cases hx : sideBump z (scale z n) x = 0
      · simp [hx]
      · rw [he x (hsupp (subset_tsupport _ hx))]
    have hmem : ∀ u, bump₀ u ≠ 0 → z + scale z n * u ∈ closedBall z (r / 2) := fun u hu => by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
        Real.norm_of_nonneg hrn.le]
      exact (mul_le_of_le_one_right hrn.le ((bump₀_norm hu).2.trans (by norm_num))).trans hn
    have hHn : ContinuousOn (fun u : ℂ => H (z + scale z n * u)) (closedBall (1 / 2) (1 / 4)) := by
      refine hHc.comp (by fun_prop) fun u hu => ?_
      rw [mem_closedBall, dist_eq_norm] at hu
      have h1 := norm_le_norm_add_norm_sub' u (1 / 2 : ℂ)
      have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real,
        Real.norm_of_nonneg hrn.le]
      exact (mul_le_of_le_one_right hrn.le (by linarith)).trans hn
    have i1 := integrable_mul_bump₀ hHn
    have e2 : M ω (φ n) = c * Real.log (scale z n) * I₀ + c * L +
        ∫ u, H (z + scale z n * u) * bump₀ u := by
      rw [e1, integral_mul_sideBump z hrn]
      have e3 : ∀ u, (c * Real.log ‖z + scale z n * u - z‖ + H (z + scale z n * u)) * bump₀ u =
          c * Real.log (scale z n) * bump₀ u + c * (Real.log ‖u‖ * bump₀ u) +
            H (z + scale z n * u) * bump₀ u := fun u => by
        by_cases hu : bump₀ u = 0
        · simp [hu]
        have hu0 : ‖u‖ ≠ 0 := (lt_of_lt_of_le (by norm_num) (bump₀_norm hu).1).ne'
        rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hrn.le,
          Real.log_mul hrn.ne' hu0]
        ring
      simp only [e3]
      have j1 := bump₀.integrable (μ := volume).const_mul (c * Real.log (scale z n))
      have j2 := hL.const_mul c
      rw [integral_add (by exact j1.add j2) i1, integral_add j1 j2, integral_const_mul,
        integral_const_mul]
    have hln : Real.log (scale z n) = Real.log (z.im / 2) - n * Real.log 2 := by
      rw [← hlog, Real.log_div hs0.ne' hrn.ne']; ring
    have hHb : |∫ u, H (z + scale z n * u) * bump₀ u| ≤ CH * I₀ := by
      rw [hI, ← integral_const_mul, ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (bump₀.integrable.const_mul CH)
        (Eventually.of_forall fun u => ?_)
      by_cases hu : bump₀ u = 0
      · simp [hu]
      rw [norm_mul, Real.norm_of_nonneg (bump₀.nonneg (x := u))]
      exact mul_le_mul_of_nonneg_right (hCH _ (hmem u hu)) bump₀.nonneg
    have e4 : α * n = |c * (n * Real.log 2) * I₀| := by
      rw [hα, abs_mul, abs_mul, abs_of_pos hI0, abs_of_nonneg (by positivity : (0:ℝ) ≤ n * Real.log 2)]
      ring
    have e5 : c * (n * Real.log 2) * I₀ = c * Real.log (z.im / 2) * I₀ + c * L +
        (∫ u, H (z + scale z n * u) * bump₀ u) - M ω (φ n) := by
      rw [e2, hln]; ring
    have t1 := abs_sub (c * Real.log (z.im / 2) * I₀ + c * L +
        ∫ u, H (z + scale z n * u) * bump₀ u) (M ω (φ n))
    have t2 := abs_add_three (c * Real.log (z.im / 2) * I₀) (c * L)
      (∫ u, H (z + scale z n * u) * bump₀ u)
    rw [abs_mul (c * Real.log (z.im / 2)), abs_mul c, abs_of_pos hI0, abs_mul c L] at t2
    rw [e4, e5, hK]
    linarith
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hα0)
  have hbig : ∀ᶠ n : ℕ in atTop, K < α / 2 * n :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hα0)).eventually_gt_atTop K
  obtain ⟨n, ⟨h1, h4⟩, h5⟩ := ((hlow.and (hω m)).and hbig).exists
  have h6 : 1 / ((m : ℝ) + 1) * n ≤ α / 2 * n :=
    mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg n)
  linarith

end IGBlueprint.Lib.P4R1D
