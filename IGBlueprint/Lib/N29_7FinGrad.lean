import IGBlueprint.Lib.N29_7FinIndex
import IGBlueprint.Lib.N29_8FinMean
import IGBlueprint.Lib.KoebeScaling
import LQGMetric.Dimension.GMCMomentPosGreen
import QuantumZipper.Proofs.Complex.KoebeDistortion

/-! The exterior mean read through the lifted map of a lens is the real part of a holomorphic
function whose derivative is bounded by a constant over the height, uniformly in time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_7Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin

variable {e : PlaneRay} {s : ℝ} {F g : ℂ → ℂ} {τ σ : ℝ → ℝ} {T : ℂ → ℂ → ℝ} {Θ : ℂ × ℂ → ℝ}

/-- A continuous logarithm of a holomorphic function is holomorphic. -/
theorem holo_of_cont_log {h ℓ : ℂ → ℂ} (hd : DifferentiableOn ℂ h H) (hℓ : ContinuousOn ℓ H)
    (he : ∀ z ∈ H, cexp (ℓ z) = h z) : DifferentiableOn ℂ ℓ H := by
  intro z hz
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 H_open z hz
  have hh0 : ∀ u ∈ ball z r, h u ≠ 0 := fun u hu => by rw [← he u (hsub hu)]; exact Complex.exp_ne_zero _
  obtain ⟨L, hL, hLe⟩ := QuantumZipper.CA.Koebe.exists_log_of_ne_zero_ball (hd.mono hsub) hh0
  have harg : ∀ {m : ℂ → ℂ}, (∀ u ∈ ball z r, cexp (m u) = h u) → ∀ u ∈ ball z r, ArgOf (m u).im (h u) := by
    intro m hm u hu
    refine ⟨hh0 u hu, ?_⟩
    rw [← hm u hu, Complex.norm_exp]
    unfold cis
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  obtain ⟨j, hj⟩ := arg_const (convex_ball z r).isPreconnected
    (Complex.continuous_im.comp_continuousOn (hℓ.mono hsub)) (Complex.continuous_im.comp_continuousOn hL.continuousOn)
    (harg fun u hu => he u (hsub hu)) (harg hLe)
  have hE : ∀ u ∈ ball z r, ℓ u = L u + j * (2 * π) * I := by
    intro u hu
    have h1 : (ℓ u).re = (L u).re := by
      have h2 := congrArg norm ((he u (hsub hu)).trans (hLe u hu).symm)
      rw [Complex.norm_exp, Complex.norm_exp] at h2
      exact Real.exp_injective h2
    have h3 : (ℓ u).im = (L u).im + j * (2 * π) := hj u hu
    apply Complex.ext
    · rw [h1]; simp
    · rw [h3]; simp
  have h1 : DifferentiableAt ℂ (fun u => L u + j * (2 * π) * I) z :=
    (hL.differentiableAt (ball_mem_nhds z hr)).add_const _
  refine (h1.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [ball_mem_nhds z hr] with u hu using hE u hu

/-- Schwarz–Pick for the derivative. -/
theorem deriv_le_pick (hd : DifferentiableOn ℂ g H) (hm : MapsTo g H H) {z : ℂ} (hz : z ∈ H) :
    ‖deriv g z‖ * z.im ≤ (g z).im := by
  have hz0 : 0 < z.im := hz
  have hg0 : 0 < (g z).im := hm hz
  have hD := (hd.differentiableAt (H_open.mem_nhds hz)).hasDerivAt
  have h1 : Tendsto (fun u => ‖slope g z u‖ * ‖u - (starRingEnd ℂ) z‖) (𝓝[≠] z)
      (𝓝 (‖deriv g z‖ * ‖z - (starRingEnd ℂ) z‖)) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hD).norm.mul ?_
    have : Continuous fun u : ℂ => ‖u - (starRingEnd ℂ) z‖ := by fun_prop
    exact (this.tendsto z).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun u => ‖g u - (starRingEnd ℂ) (g z)‖) (𝓝[≠] z) (𝓝 ‖g z - (starRingEnd ℂ) (g z)‖) :=
    ((hD.continuousAt.sub continuousAt_const).norm.tendsto).mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto h1 h2 (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (H_open.mem_nhds hz)] with u hu hu'
    have h4 := LQGMetric.GMCPos.pseudoHyp_le hd hm hz hu'
    have h5 : 0 < ‖u - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hu)
    rw [slope_def_field, norm_div]
    refine le_of_mul_le_mul_left ?_ h5
    calc ‖u - z‖ * (‖g u - g z‖ / ‖u - z‖ * ‖u - (starRingEnd ℂ) z‖) = ‖g u - g z‖ * ‖u - (starRingEnd ℂ) z‖ := by
          field_simp
      _ ≤ _ := h4)
  have h6 : ∀ w : ℂ, 0 < w.im → ‖w - (starRingEnd ℂ) w‖ = 2 * w.im := by
    intro w hw
    rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [h6 z hz0, h6 _ hg0] at h3
  linarith

theorem im_ball {z : ℂ} (_hz : z ∈ H) : ball z z.im ⊆ H := by
  intro w hw
  have h1 := (Complex.abs_im_le_norm (w - z)).trans_lt (by rwa [mem_ball, dist_eq_norm] at hw)
  rw [Complex.sub_im] at h1
  change 0 < w.im
  linarith [(abs_lt.1 h1).1]

/-- An injective map whose image never meets its translate by a full period has a small derivative. -/
theorem deriv_le_period (hd : DifferentiableOn ℂ g H) (hi : InjOn g H)
    (hp : ∀ a ∈ H, ∀ b ∈ H, g b ≠ g a + 2 * π) {z : ℂ} (hz : z ∈ H) : ‖deriv g z‖ * z.im ≤ 4 * π := by
  by_contra hc
  push Not at hc
  have hz0 : 0 < z.im := hz
  have hq := KoebeScaling.ball_subset_image_quarter_disk hz0 (hd.mono (im_ball hz)) (hi.mono (im_ball hz))
  have hπ : ‖(π : ℂ)‖ = π := by rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have h1 : ∀ w : ℂ, ‖w‖ = π → g z + w ∈ g '' ball z z.im := fun w hw => hq (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hw]; linarith)
  obtain ⟨b, hb, hb'⟩ := h1 π hπ
  obtain ⟨a, ha, ha'⟩ := h1 (-π) (by rw [norm_neg, hπ])
  exact hp a (im_ball hz ha) b (im_ball hz hb) (by rw [hb', ha']; ring)

/-- The constant of the gradient bound. -/
def gradC (p : Seed) : ℝ := (2 + |p.ρ|) / Real.sqrt p.q + (|p.A + p.σ| + |p.b|) * (4 * π) +
  |p.σ| * QuantumZipper.CA.Koebe.koebeDistExp

theorem gradC_nonneg (p : Seed) : 0 ≤ gradC p := by
  have := QuantumZipper.CA.Koebe.koebeDistExp_pos
  have := Real.pi_pos
  unfold gradC; positivity

/-- One logarithmic term. -/
theorem log_term {z : ℂ} (hd : DifferentiableAt ℂ g z) (hg0 : 0 < (g z).im) (U : ℝ) :
    ∃ d, HasDerivAt (fun ζ => I * Complex.log (1 - cexp (I * (g ζ + U)))) d z ∧
      ‖d‖ ≤ ‖deriv g z‖ / (g z).im := by
  set E := cexp (I * (g z + U)) with hE
  have hn : ‖E‖ = Real.exp (-(g z).im) := by rw [hE, Complex.norm_exp]; simp
  have hlt : ‖E‖ < 1 := by rw [hn, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hre : 0 < (1 - E).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm E]
  have hne : 1 - E ≠ 0 := fun h => by rw [h] at hre; simp at hre
  have h1 : HasDerivAt (fun ζ => 1 - cexp (I * (g ζ + U))) (-(E * (I * deriv g z))) z :=
    (((hd.hasDerivAt.add_const (U : ℂ)).const_mul I).cexp).const_sub 1
  have h2 := (h1.clog (Or.inl hre)).const_mul I
  refine ⟨_, h2, ?_⟩
  have h3 : I * (-(E * (I * deriv g z)) / (1 - E)) = deriv g z * (E / (1 - E)) := by
    linear_combination (-(E * deriv g z) / (1 - E)) * Complex.I_sq
  rw [h3, norm_mul, div_eq_mul_inv, ← one_div, div_eq_mul_one_div ‖deriv g z‖]
  simp only [one_div]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← div_eq_mul_inv, norm_div, hn]
  have h4 : 1 - Real.exp (-(g z).im) ≤ ‖1 - E‖ := by
    have := norm_sub_norm_le (1 : ℂ) E
    rwa [norm_one, hn] at this
  have h5 : 0 < Real.exp (-(g z).im) := Real.exp_pos _
  have h6 : (g z).im * Real.exp (-(g z).im) ≤ 1 - Real.exp (-(g z).im) := by
    have h7 := Real.add_one_le_exp (g z).im
    have h8 : Real.exp (g z).im * Real.exp (-(g z).im) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  rw [div_le_iff₀ (norm_pos_iff.2 hne), ← div_eq_inv_mul, le_div_iff₀ hg0]
  linarith

/-- The reading of the exterior mean along the lifted map, with its two singular terms. -/
def uread (e : PlaneRay) (p : Seed) (s : ℝ) (F : ℂ → ℂ) (Θ : ℂ × ℂ → ℝ) (ζ : ℂ) : ℝ :=
  e.extMean p s (cexp (F ζ)) - (p.A + p.σ) * (F ζ).im - p.b * (F ζ).re - p.σ * Θ (ζ, ζ)

theorem uread_eq (c : Chart e s F g (Ws τ σ s)) (p : Seed) {ζ : ℂ} (hζ : ζ ∈ H) :
    uread e p s F Θ ζ = N29_8Fin.reading e p s (g ζ) - p.σ * (Θ (ζ, ζ) - Lam e s (g ζ, g ζ)) := by
  unfold uread N29_8Fin.reading
  rw [c.val ζ (half_of_H hζ)]; ring

/-- **The gradient bound.** -/
theorem exists_hol (C : Cellmap e F τ σ T) (c : Chart e s F g (Ws τ σ s)) (hΘ : Diag F T Θ)
    (hexp : InjOn (cexp ∘ F) H) (p : Seed) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ H ∧ (∀ ζ ∈ H, (Φ ζ).re = uread e p s F Θ ζ) ∧
      ∀ ζ ∈ H, ‖deriv Φ ζ‖ ≤ gradC p / ζ.im := by
  have hgi : InjOn g H := (g_inj C c).mono fun z hz => half_of_H hz
  have hgd := c.diff
  have hg'd : DifferentiableOn ℂ (deriv g) H := hgd.deriv H_open
  have hdA : ∀ z ∈ H, DifferentiableAt ℂ g z := fun z hz => hgd.differentiableAt (H_open.mem_nhds hz)
  -- the logarithm of the derivative
  set A : ℂ → ℝ := fun ζ => Θ (ζ, ζ) - Lam e s (g ζ, g ζ) with hA
  have hAc : ContinuousOn A H := (diff_cont C c hΘ).comp (f := fun z : ℂ => (z, z)) (by fun_prop)
    fun z hz => ⟨hz, hz⟩
  have hAa : ∀ z ∈ H, ArgOf (A z) (deriv g z) := fun z hz => by
    have := diff_lift C c hΘ (p := (z, z)) ⟨hz, hz⟩
    simpa [dslope_same] using this
  set ℓ : ℂ → ℂ := fun z => (Real.log ‖deriv g z‖ : ℂ) + A z * I with hℓ
  have hℓe : ∀ z ∈ H, cexp (ℓ z) = deriv g z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hAa z hz
    simp only [hℓ]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 h1)]
    exact h2.symm
  have hℓc : ContinuousOn ℓ H := by
    refine ContinuousOn.add ?_ ((Complex.continuous_ofReal.comp_continuousOn hAc).mul continuousOn_const)
    exact Complex.continuous_ofReal.comp_continuousOn
      ((hg'd.continuousOn.norm).log fun z hz => (norm_pos_iff.2 (hAa z hz).1).ne')
  have hℓd := holo_of_cont_log hg'd hℓc hℓe
  -- the function
  set q := Real.sqrt p.q with hq
  set Φ : ℂ → ℂ := fun ζ => ((p.C + (e.U s + p.ρ * e.V s / 2) / q - π * p.σ / 2 : ℝ) : ℂ) +
    ((2 / q : ℝ) : ℂ) * (I * Complex.log (1 - cexp (I * (g ζ + e.U s)))) +
    ((p.ρ / q : ℝ) : ℂ) * (I * Complex.log (1 - cexp (I * (g ζ + e.V s)))) +
    (((p.A + p.σ : ℝ) : ℂ) + ((p.b : ℝ) : ℂ) * I) * g ζ + ((p.σ : ℝ) : ℂ) * (I * ℓ ζ) with hΦ
  have hmain : ∀ z ∈ H, DifferentiableAt ℂ Φ z ∧ ‖deriv Φ z‖ ≤ gradC p / z.im := by
    intro z hz
    have hz0 : 0 < z.im := hz
    have hg0 : 0 < (g z).im := c.maps hz
    obtain ⟨d₁, h1, h1'⟩ := log_term (hdA z hz) hg0 (e.U s)
    obtain ⟨d₂, h2, h2'⟩ := log_term (hdA z hz) hg0 (e.V s)
    have h3 := (hdA z hz).hasDerivAt
    have h4 := (hℓd.differentiableAt (H_open.mem_nhds hz)).hasDerivAt
    have h5 : deriv ℓ z = deriv (deriv g) z / deriv g z := by
      have h6 : HasDerivAt (fun u => cexp (ℓ u)) (cexp (ℓ z) * deriv ℓ z) z := h4.cexp
      have h7 : (fun u => cexp (ℓ u)) =ᶠ[𝓝 z] deriv g := by
        filter_upwards [H_open.mem_nhds hz] with u hu using hℓe u hu
      have h8 := h6.deriv
      rw [h7.deriv_eq, hℓe z hz] at h8
      rw [h8, mul_div_cancel_left₀ _ (hAa z hz).1]
    have hD : HasDerivAt Φ (((2 / q : ℝ) : ℂ) * d₁ + ((p.ρ / q : ℝ) : ℂ) * d₂ +
        (((p.A + p.σ : ℝ) : ℂ) + ((p.b : ℝ) : ℂ) * I) * deriv g z + ((p.σ : ℝ) : ℂ) * (I * deriv ℓ z)) z :=
      ((((h1.const_mul _).const_add _).add (h2.const_mul _)).add (h3.const_mul _)).add ((h4.const_mul I).const_mul _)
    refine ⟨hD.differentiableAt, ?_⟩
    rw [hD.deriv]
    have hpick : ‖deriv g z‖ / (g z).im ≤ 1 / z.im := by
      rw [div_le_div_iff₀ hg0 hz0, one_mul]; exact deriv_le_pick hgd c.maps hz
    have hper : ‖deriv g z‖ ≤ 4 * π / z.im := by
      rw [le_div_iff₀ hz0]
      refine deriv_le_period hgd hgi (fun a ha b hb h => ?_) hz
      have h6 : F b = F a - 2 * π * I := by
        have h7 := Psi_period e s (g a) 1
        rw [← c.val b (half_of_H hb), h, ← c.val a (half_of_H ha)]
        simpa using h7
      have h8 : a = b := hexp ha hb (by
        simp only [Function.comp_apply]
        rw [h6, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I]; simp)
      rw [h8] at h
      have h9 : (2 * (π : ℂ)) = 0 := by linear_combination -h
      simp at h9
    have hkoebe : ‖deriv ℓ z‖ ≤ QuantumZipper.CA.Koebe.koebeDistExp / z.im := by
      have h6 := QuantumZipper.CA.Koebe.mul_norm_deriv2_le (hgd.mono (im_ball hz)) (hgi.mono (im_ball hz)) hz0
      rw [h5, norm_div, div_le_div_iff₀ (norm_pos_iff.2 (hAa z hz).1) hz0]
      linarith
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have t1 : ‖((2 / q : ℝ) : ℂ) * d₁‖ ≤ 2 / q * (1 / z.im) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (h1'.trans hpick) (by positivity)
    have t2 : ‖((p.ρ / q : ℝ) : ℂ) * d₂‖ ≤ |p.ρ| / q * (1 / z.im) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg hq0]
      exact mul_le_mul_of_nonneg_left (h2'.trans hpick) (by positivity)
    have t3 : ‖(((p.A + p.σ : ℝ) : ℂ) + ((p.b : ℝ) : ℂ) * I) * deriv g z‖ ≤ (|p.A + p.σ| + |p.b|) * (4 * π / z.im) := by
      rw [norm_mul]
      refine mul_le_mul ((norm_add_le _ _).trans ?_) hper (norm_nonneg _) (by positivity)
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have t4 : ‖((p.σ : ℝ) : ℂ) * (I * deriv ℓ z)‖ ≤ |p.σ| * (QuantumZipper.CA.Koebe.koebeDistExp / z.im) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hkoebe (abs_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add t1 t2)) t3)) t4).trans (le_of_eq ?_))
    unfold gradC
    rw [← hq]; ring
  refine ⟨Φ, fun z hz => (hmain z hz).1.differentiableWithinAt, fun z hz => ?_, fun z hz => (hmain z hz).2⟩
  rw [uread_eq c p hz]
  have h1 : N29_8Fin.reading e p s (g z) = p.C + (e.U s + p.ρ * e.V s / 2) / q -
        2 / q * (1 - cexp (I * (g z + e.U s))).arg - p.ρ / q * (1 - cexp (I * (g z + e.V s))).arg -
          π * p.σ / 2 + (p.A + p.σ) * (g z).re - p.b * (g z).im := by
    unfold N29_8Fin.reading
    rw [N29_8Fin.mean_formula C.fine.gen p s (c.maps hz), N29_8Fin.harmonic_lifted]
  have h2 : (ℓ z).im = A z := by simp [hℓ]
  have hIre : ∀ w : ℂ, (I * w).re = -w.im := fun w => by simp
  have h3 : (Φ z).re = (p.C + (e.U s + p.ρ * e.V s / 2) / q - π * p.σ / 2) +
      2 / q * (-(1 - cexp (I * (g z + e.U s))).arg) + p.ρ / q * (-(1 - cexp (I * (g z + e.V s))).arg) +
      ((p.A + p.σ) * (g z).re - p.b * (g z).im) + p.σ * (-(ℓ z).im) := by
    simp only [hΦ]
    rw [Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hIre, hIre, hIre, Complex.log_im, Complex.log_im, Complex.ofReal_re]
    congr 2
    simp [Complex.mul_re]
  rw [h3, h1, h2]
  ring

end IGBlueprint.Lib.N29_7Fin
