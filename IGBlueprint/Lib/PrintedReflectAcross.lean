import IGBlueprint.Lib.N30_2FinReflect
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.AbsMax

/-!
# Reflection across a diameter of a map whose modulus tends to one

A holomorphic map `g` of a half disc into the punctured unit disc with `‖g‖ → 1` at the diameter is `exp Φ` with `Φ`
holomorphic across the diameter, purely imaginary there, with `Φ' ∈ I · (0, ∞)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.PrintedP5
open IGBlueprint IGBlueprint.Lib

theorem exists_log_across {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ g (halfDisk r))
    (h0 : ∀ w ∈ halfDisk r, g w ≠ 0) (h1 : ∀ w ∈ halfDisk r, ‖g w‖ < 1)
    (hlim : ∀ x ∈ Ioo (-r) r, Tendsto (fun w => ‖g w‖) (𝓝[IGBlueprint.H] (x : ℂ)) (𝓝 1)) :
    ∃ s, 0 < s ∧ s ≤ r ∧ ∃ Φ : ℂ → ℂ, AnalyticOnNhd ℂ Φ (ball 0 s) ∧
      (∀ w ∈ halfDisk s, exp (Φ w) = g w) ∧ (∀ x ∈ Ioo (-s) s, (Φ x).re = 0) ∧
      ∀ x ∈ Ioo (-s) s, (deriv Φ x).re = 0 ∧ 0 < (deriv Φ x).im := by
  have hO : IsOpen (halfDisk r) := Lib.N30_2Fin.isOpen_halfDisk r
  have han : ∀ w ∈ halfDisk r, AnalyticAt ℂ g w := fun w hw => hd.analyticAt (hO.mem_nhds hw)
  have hu : Harmonic (halfDisk r) (fun w => Real.log ‖g w‖) := fun w hw =>
    (han w hw).harmonicAt_log_norm (h0 w hw)
  obtain ⟨s, hs, hsr, U, hU, hUe, hUo⟩ := Lib.N30_2Fin.exists_oddAcross hr hu fun x hx => by
    have := (hlim x hx).log one_ne_zero
    rwa [Real.log_one] at this
  obtain ⟨F, hF, hFU⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hU
  have hsub : halfDisk s ⊆ ball (0 : ℂ) s := fun w hw => hw.2
  have hsub' : halfDisk s ⊆ halfDisk r := Lib.N30_2Fin.halfDisk_mono hsr
  set q : ℂ → ℂ := fun w => exp (F w) / g w with hq
  have hqd : DifferentiableOn ℂ q (halfDisk s) := fun w hw =>
    ((hF w (hsub hw)).differentiableAt.cexp.div (han w (hsub' hw)).differentiableAt
      (h0 w (hsub' hw))).differentiableWithinAt
  have hqn : ∀ w ∈ halfDisk s, ‖q w‖ = 1 := by
    intro w hw
    have hg0 : 0 < ‖g w‖ := norm_pos_iff.2 (h0 w (hsub' hw))
    have hre : (F w).re = Real.log ‖g w‖ := (hFU (hsub hw)).trans (hUe hw)
    rw [hq]
    simp only [norm_div, norm_exp, hre, Real.exp_log hg0]
    exact div_self hg0.ne'
  obtain ⟨w0, hw0⟩ := Lib.N30_2Fin.halfDisk_nonempty hs
  have hqc : EqOn q (Function.const ℂ (q w0)) (halfDisk s) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (Lib.N30_2Fin.isPreconnected_halfDisk s)
      (Lib.N30_2Fin.isOpen_halfDisk s) hqd hw0 fun w hw => by
        show ‖q w‖ ≤ ‖q w0‖
        rw [hqn w hw, hqn w0 hw0]
  set φ := (q w0).arg with hφ
  have hc : exp (φ * I) = q w0 := by
    have := norm_mul_exp_arg_mul_I (q w0)
    rwa [hqn w0 hw0, ofReal_one, one_mul] at this
  set Φ : ℂ → ℂ := fun w => F w - φ * I with hΦ
  have hΦa : AnalyticOnNhd ℂ Φ (ball 0 s) := fun w hw => (hF w hw).sub analyticAt_const
  have hexp : ∀ w ∈ halfDisk s, exp (Φ w) = g w := by
    intro w hw
    have h2 : exp (F w) / g w = exp (φ * I) := (hqc hw).trans hc.symm
    rw [div_eq_iff (h0 w (hsub' hw))] at h2
    rw [hΦ]
    simp only [exp_sub, h2]
    exact mul_div_cancel_left₀ _ (exp_ne_zero _)
  have hΦre : ∀ w ∈ ball (0 : ℂ) s, (Φ w).re = U w := by
    intro w hw
    have : (F w).re = U w := hFU hw
    simp [hΦ, this]
  have haxis : ∀ x ∈ Ioo (-s) s, (x : ℂ) ∈ ball (0 : ℂ) s := by
    intro x hx
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
    exact abs_lt.2 ⟨hx.1, hx.2⟩
  have hre0 : ∀ x ∈ Ioo (-s) s, (Φ x).re = 0 := by
    intro x hx
    have h2 := hUo x (haxis x hx)
    rw [show star (x : ℂ) = x from conj_ofReal x] at h2
    rw [hΦre x (haxis x hx)]
    linarith
  refine ⟨s, hs, hsr, Φ, hΦa, hexp, hre0, fun x hx => ?_⟩
  have hax : AnalyticAt ℂ Φ x := hΦa x (haxis x hx)
  have hd0 : (deriv Φ x).re = 0 := by
    have h2 : HasDerivAt (fun t : ℝ => (Φ t).re) (deriv Φ x).re x :=
      hax.differentiableAt.hasDerivAt.real_of_complex
    have h3 : (fun t : ℝ => (Φ t).re) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht => hre0 t ht
    exact h2.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h3)
  refine ⟨hd0, ?_⟩
  -- the real part is negative above the diameter
  have hneg : ∀ θ ∈ Ioo (0 : ℝ) π, ∀ᶠ (t : ℝ) in 𝓝[>] (0 : ℝ), (Φ ((x : ℂ) + (t : ℂ) * exp ((θ : ℂ) * I))).re < 0 := by
    intro θ hθ
    have hcont : Tendsto (fun t : ℝ => (x : ℂ) + t * exp (θ * I)) (𝓝 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => (x : ℂ) + t * exp (θ * I) := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [self_mem_nhdsWithin,
      (hcont.mono_left nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds (haxis x hx))] with t ht htb
    have hmem : (x : ℂ) + t * exp (θ * I) ∈ halfDisk s := by
      refine Lib.N30_2Fin.mem_halfDisk.2 ⟨?_, mem_ball_zero_iff.1 htb⟩
      rw [add_im, ofReal_im, zero_add, im_ofReal_mul, exp_ofReal_mul_I_im]
      exact mul_pos ht (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    have h2 := h1 _ (hsub' hmem)
    have h3 := norm_pos_iff.2 (h0 _ (hsub' hmem))
    rw [← hexp _ hmem, norm_exp] at h2
    exact Real.exp_lt_one_iff.1 h2
  have hfa : AnalyticAt ℂ (fun z => Φ z - Φ x) x := hax.sub analyticAt_const
  have hnz : ¬ ∀ᶠ z in 𝓝 (x : ℂ), Φ z - Φ x = 0 := by
    intro hz
    have hθ : π / 2 ∈ Ioo (0 : ℝ) π := ⟨by positivity, by linarith [Real.pi_pos]⟩
    have hcont : Tendsto (fun t : ℝ => (x : ℂ) + t * exp ((π / 2 : ℝ) * I)) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => (x : ℂ) + t * exp ((π / 2 : ℝ) * I) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ht1, ht2⟩ := ((hneg _ hθ).and (hcont.eventually hz)).exists
    rw [sub_eq_zero] at ht2
    rw [ht2, hre0 x hx] at ht1
    exact lt_irrefl _ ht1
  obtain ⟨n, h, hha, hh0, heq⟩ := hfa.exists_eventuallyEq_pow_smul_nonzero_iff.2 hnz
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := heq.self_of_nhds
    simp only [sub_self, pow_zero, one_smul] at this
    exact hh0 this.symm
  have hle : ∀ θ ∈ Ioo (0 : ℝ) π, (exp (((n : ℝ) * θ : ℝ) * I) * h x).re ≤ 0 := by
    intro θ hθ
    have hcont : Tendsto (fun t : ℝ => (x : ℂ) + t * exp (θ * I)) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => (x : ℂ) + t * exp (θ * I) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hl : Tendsto (fun t : ℝ => (exp (((n : ℝ) * θ : ℝ) * I) * h (x + t * exp (θ * I))).re) (𝓝[>] 0)
        (𝓝 (exp (((n : ℝ) * θ : ℝ) * I) * h x).re) :=
      (continuous_re.tendsto _).comp ((hha.continuousAt.tendsto.comp hcont).const_mul _)
    refine le_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin, hneg θ hθ, hcont.eventually heq] with t ht h2 h3
    have h4 : Φ (x + t * exp (θ * I)) - Φ x
        = ((t ^ n : ℝ) : ℂ) * (exp (((n : ℝ) * θ : ℝ) * I) * h (x + t * exp (θ * I))) := by
      rw [h3, smul_eq_mul, add_sub_cancel_left, mul_pow, ← exp_nat_mul, ofReal_pow, mul_assoc]
      congr 3
      push_cast
      ring
    have h5 := congrArg Complex.re h4
    rw [sub_re, hre0 x hx, sub_zero, re_ofReal_mul] at h5
    rw [h5] at h2
    have htn : (0 : ℝ) < t ^ n := pow_pos ht n
    exact (neg_of_mul_neg_right h2 htn.le).le
  have hn1 : n = 1 := by
    by_contra hne
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    set a := (h x).arg with ha
    set T0 : ℝ := if a < 0 then -a else 2 * π - a with hT0
    set T : ℝ := min T0 (2 * π - π / 4) with hT
    have ha1 := neg_pi_lt_arg (h x)
    have ha2 := arg_le_pi (h x)
    have hpi := Real.pi_pos
    have hT0pos : 0 < T0 := by
      rw [hT0]; split_ifs with c
      · linarith
      · linarith
    have hTpos : 0 < T := lt_min hT0pos (by linarith)
    have hθ : T / n ∈ Ioo (0 : ℝ) π := by
      refine ⟨div_pos hTpos (by linarith), (div_lt_iff₀ (by linarith)).2 ?_⟩
      have : T ≤ 2 * π - π / 4 := min_le_right _ _
      nlinarith
    have h2 := hle _ hθ
    rw [mul_div_cancel₀ T (by linarith : (n : ℝ) ≠ 0)] at h2
    have h3 : exp ((T : ℝ) * I) * h x = (‖h x‖ : ℂ) * exp (((T + a : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (h x)]
      rw [← ha, mul_left_comm, ← exp_add]
      congr 2
      push_cast
      ring
    rw [h3, re_ofReal_mul, exp_ofReal_mul_I_re] at h2
    have h4 : 0 < Real.cos (T + a) := by
      have hclose : T0 - π / 4 ≤ T ∧ T ≤ T0 := by
        refine ⟨le_min (by linarith) ?_, min_le_left _ _⟩
        have : T0 ≤ 2 * π := by
          rw [hT0]; split_ifs with c
          · linarith
          · linarith
        linarith
      rw [hT0] at hclose
      split_ifs at hclose with c
      · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hclose.1], by linarith [hclose.2]⟩
      · rw [← Real.cos_sub_two_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hclose.1], by linarith [hclose.2]⟩
    exact absurd h2 (not_le.2 (mul_pos (norm_pos_iff.2 hh0) h4))
  have hder : deriv Φ x = h x := by
    have h2 : HasDerivAt (fun z => (z - (x : ℂ)) ^ 1 • h z) (h x) x := by
      have := ((hasDerivAt_id (x : ℂ)).sub_const (x : ℂ)).mul hha.differentiableAt.hasDerivAt
      exact (this.congr_deriv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [pow_one, smul_eq_mul, Pi.mul_apply])
    rw [hn1] at heq
    have h3 := (h2.congr_of_eventuallyEq heq).add_const (Φ x)
    simp only [sub_add_cancel] at h3
    exact h3.deriv
  have h2 := hle (π / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [hn1, Nat.cast_one, one_mul, ← hder] at h2
  have h3 : (exp (((π / 2 : ℝ) : ℂ) * I) * deriv Φ x).re = -(deriv Φ x).im := by
    rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  rw [h3] at h2
  refine lt_of_le_of_ne (by linarith) fun h4 => hh0 ?_
  rw [← hder]
  exact Complex.ext hd0 h4.symm

end IGBlueprint.PrintedP5
