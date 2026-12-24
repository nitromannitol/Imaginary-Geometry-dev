import Mathlib

/-!
# A Poincaré bound on a disk for functions vanishing on a continuum

If a `C¹` function vanishes somewhere on every circle of radius in `[ρ, 2ρ]` about a point, then its
averages against radial weights at radii below `ρ/2` are bounded by the square root of its energy
on the disk of radius `2ρ`, with an absolute constant.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology intervalIntegral
open scoped Real

namespace IGBlueprint.PrintedIV.Ann

theorem sq_integral_le {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, g t) ^ 2 ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  set I := ∫ t in a..b, g t with hI
  set J := ∫ t in a..b, g t ^ 2 with hJ
  have h0 : 0 ≤ ∫ t in a..b, ((b - a) * g t - I) ^ 2 :=
    integral_nonneg h.le fun _ _ => sq_nonneg _
  have he : ∫ t in a..b, ((b - a) * g t - I) ^ 2 = (b - a) * ((b - a) * J - I ^ 2) := by
    have h1 : IntervalIntegrable (fun t => (b - a) ^ 2 * g t ^ 2) volume a b :=
      (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t => 2 * (b - a) * I * g t) volume a b :=
      (continuous_const.mul hg).intervalIntegrable _ _
    rw [integral_congr (g := fun t => (b - a) ^ 2 * g t ^ 2 - 2 * (b - a) * I * g t + I ^ 2)
      (fun t _ => by ring), integral_add (h1.sub h2) intervalIntegrable_const, integral_sub h1 h2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, ← hI, ← hJ, smul_eq_mul]
    ring
  rw [he] at h0
  have := nonneg_of_mul_nonneg_right h0 (sub_pos.2 h)
  linarith

/-- Angular energy of `u` on the circle of radius `r` about `x`. -/
def Q (u : ℂ → ℝ) (x : ℂ) (r : ℝ) : ℝ := ∫ t in (-π)..π, ‖fderiv ℝ u (x + circleMap 0 r t)‖ ^ 2

theorem cont_grad {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) {X : Type*} [TopologicalSpace X]
    {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun s => ‖fderiv ℝ u (x + circleMap 0 (a s) (b s))‖) := by
  have h : Continuous (fun s => circleMap 0 (a s) (b s)) := by
    unfold circleMap
    fun_prop
  exact ((hu.continuous_fderiv one_ne_zero).comp (continuous_const.add h)).norm

theorem cont_Q {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x : ℂ) : Continuous (Q u x) := by
  have this : Continuous (Function.uncurry fun r t : ℝ =>
      ‖fderiv ℝ u (x + circleMap 0 r t)‖ ^ 2) :=
    (cont_grad hu x (a := fun p : ℝ × ℝ => p.1) (b := fun p : ℝ × ℝ => p.2)
      continuous_fst continuous_snd).pow 2
  exact continuous_parametric_intervalIntegral_of_continuous' (f := fun r t =>
    ‖fderiv ℝ u (x + circleMap 0 r t)‖ ^ 2) this _ _

theorem Q_nonneg (u : ℂ → ℝ) (x : ℂ) (r : ℝ) : 0 ≤ Q u x r :=
  integral_nonneg (by linarith [Real.pi_pos]) fun _ _ => sq_nonneg _

/-- A circle on which `u` has a zero: `u²` is bounded on it by the angular energy. -/
theorem far_sq {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) {x : ℂ} {r θ₀ θ : ℝ} (hr0 : 0 ≤ r)
    (hθ₀ : θ₀ ∈ Ioc (-π) π) (h0 : u (x + circleMap 0 r θ₀) = 0) (hθ : θ ∈ Icc (-π) π) :
    u (x + circleMap 0 r θ) ^ 2 ≤ 2 * π * r ^ 2 * Q u x r := by
  have hππ : (-π) ≤ π := by linarith [Real.pi_pos]
  have hg1 : Continuous (fun t => ‖fderiv ℝ u (x + circleMap 0 r t)‖) :=
    cont_grad hu x (a := fun _ => r) (b := fun t => t) continuous_const continuous_id
  have hder (t : ℝ) : HasDerivAt (fun t => u (x + circleMap 0 r t))
      (fderiv ℝ u (x + circleMap 0 r t) (circleMap 0 r t * Complex.I)) t :=
    ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_circleMap 0 r t).const_add x)
  have hf'c : Continuous (fun t => fderiv ℝ u (x + circleMap 0 r t)
      (circleMap 0 r t * Complex.I)) :=
    ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_circleMap 0 r))).clm_apply
      ((continuous_circleMap 0 r).mul continuous_const)
  have hftc := integral_eq_sub_of_hasDerivAt (a := θ₀) (b := θ) (fun t _ => hder t)
    (hf'c.intervalIntegrable _ _)
  rw [h0, sub_zero] at hftc
  have hb (t : ℝ) : ‖fderiv ℝ u (x + circleMap 0 r t) (circleMap 0 r t * Complex.I)‖ ≤
      r * ‖fderiv ℝ u (x + circleMap 0 r t)‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
    rw [norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one, abs_of_nonneg hr0, mul_comm]
  have hbc : Continuous (fun t => r * ‖fderiv ℝ u (x + circleMap 0 r t)‖) :=
    continuous_const.mul hg1
  have hI : |u (x + circleMap 0 r θ)| ≤
      r * ∫ t in (-π)..π, ‖fderiv ℝ u (x + circleMap 0 r t)‖ := by
    rw [← hftc, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul,
      integral_of_le hππ]
    refine norm_integral_le_integral_norm_uIoc.trans ?_
    refine (setIntegral_mono hf'c.norm.integrableOn_uIoc hbc.integrableOn_uIoc hb).trans ?_
    refine setIntegral_mono_set hbc.integrableOn_Ioc
      (Eventually.of_forall fun t => mul_nonneg hr0 (norm_nonneg _)) (Eventually.of_forall ?_)
    intro t ht
    change t ∈ Ioc (-π) π
    have ht' : t ∈ uIoc θ₀ θ := ht
    rcases le_total θ₀ θ with h | h
    · rw [uIoc_of_le h] at ht'
      exact ⟨hθ₀.1.trans ht'.1, ht'.2.trans hθ.2⟩
    · rw [uIoc_of_ge h] at ht'
      exact ⟨hθ.1.trans_lt ht'.1, ht'.2.trans hθ₀.2⟩
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hI 2
  rw [sq_abs, mul_pow] at h1
  have h2 := sq_integral_le hg1 hππ
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_)
  unfold Q
  ring

/-- The change of `u` along a ray. -/
theorem ray_sq {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) {x : ℂ} {a b s r θ : ℝ} (has : a ≤ s)
    (hsr : s ≤ r) (hrb : r ≤ b) :
    (u (x + circleMap 0 r θ) - u (x + circleMap 0 s θ)) ^ 2 ≤
      (b - a) * ∫ τ in a..b, ‖fderiv ℝ u (x + circleMap 0 τ θ)‖ ^ 2 := by
  have hg2 : Continuous (fun τ => ‖fderiv ℝ u (x + circleMap 0 τ θ)‖) :=
    cont_grad hu x (a := fun τ => τ) (b := fun _ => θ) continuous_id continuous_const
  have hder (τ : ℝ) : HasDerivAt (fun τ => u (x + circleMap 0 τ θ))
      (fderiv ℝ u (x + circleMap 0 τ θ) (Complex.exp (θ * Complex.I))) τ := by
    refine ((hu.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt τ (.const_add x ?_)
    have h : HasDerivAt (fun τ : ℝ => (τ : ℂ) * Complex.exp (θ * Complex.I))
        (Complex.exp (θ * Complex.I)) τ := by
      simpa using (hasDerivAt_id τ).ofReal_comp.mul_const (Complex.exp (θ * Complex.I))
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun v => by simp [circleMap])
  have hc : Continuous (fun τ => fderiv ℝ u (x + circleMap 0 τ θ)
      (Complex.exp (θ * Complex.I))) := by
    refine ((hu.continuous_fderiv one_ne_zero).comp (continuous_const.add ?_)).clm_apply
      continuous_const
    unfold circleMap
    fun_prop
  have hftc := integral_eq_sub_of_hasDerivAt (a := s) (b := r) (fun t _ => hder t)
    (hc.intervalIntegrable _ _)
  have hI : |u (x + circleMap 0 r θ) - u (x + circleMap 0 s θ)| ≤
      ∫ τ in a..b, ‖fderiv ℝ u (x + circleMap 0 τ θ)‖ := by
    rw [← hftc, ← Real.norm_eq_abs]
    have hb (τ : ℝ) : ‖fderiv ℝ u (x + circleMap 0 τ θ) (Complex.exp (θ * Complex.I))‖ ≤
        ‖fderiv ℝ u (x + circleMap 0 τ θ)‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans_eq ?_
      rw [Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (intervalIntegral.norm_integral_le_integral_norm hsr).trans ?_
    refine (integral_mono_on hsr (hc.norm.intervalIntegrable _ _)
      (hg2.intervalIntegrable _ _) fun τ _ => hb τ).trans ?_
    exact integral_mono_interval has hsr hrb
      (Eventually.of_forall fun t => norm_nonneg _) (hg2.intervalIntegrable _ _)
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hI 2
  rw [sq_abs] at h1
  exact h1.trans (sq_integral_le hg2 (has.trans (hsr.trans hrb)))

/-- The circle integral of the square at a small radius, against one far circle. -/
theorem small_sq {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) {x : ℂ} {ρ s r : ℝ} (hρ : 0 < ρ)
    (hs : s ∈ Icc (ρ / 4) (ρ / 2)) (hr : r ∈ Icc ρ (2 * ρ))
    (hz : ∃ θ ∈ Ioc (-π) π, u (x + circleMap 0 r θ) = 0) :
    ∫ θ in (-π)..π, u (x + circleMap 0 s θ) ^ 2 ≤
      8 * π ^ 2 * (r ^ 2 * Q u x r) + 14 * ∫ τ in (ρ / 4)..(2 * ρ), τ * Q u x τ := by
  have hπ := Real.pi_pos
  have hππ : (-π) ≤ π := by linarith
  have hr0 : 0 ≤ r := hρ.le.trans hr.1
  have hsr : s ≤ r := hs.2.trans (by linarith [hr.1])
  have hab : ρ / 4 ≤ 2 * ρ := by linarith
  obtain ⟨θ₀, hθ₀, h0⟩ := hz
  obtain ⟨F, hF, hFc⟩ : ∃ F : ℝ → ℝ → ℝ,
      (∀ θ τ, F θ τ = τ * ‖fderiv ℝ u (x + circleMap 0 τ θ)‖ ^ 2) ∧
        Continuous (Function.uncurry F) := by
    refine ⟨fun θ τ => τ * ‖fderiv ℝ u (x + circleMap 0 τ θ)‖ ^ 2, fun _ _ => rfl, ?_⟩
    change Continuous fun p : ℝ × ℝ => p.2 * ‖fderiv ℝ u (x + circleMap 0 p.2 p.1)‖ ^ 2
    refine Continuous.mul continuous_snd (Continuous.pow ?_ 2)
    exact cont_grad hu x (a := fun p : ℝ × ℝ => p.2) (b := fun p : ℝ × ℝ => p.1)
      continuous_snd continuous_fst
  have hJc : Continuous (fun θ => ∫ τ in (ρ / 4)..(2 * ρ), F θ τ) :=
    continuous_parametric_intervalIntegral_of_continuous' hFc _ _
  have hpt : ∀ θ ∈ Icc (-π) π, u (x + circleMap 0 s θ) ^ 2 ≤
      4 * π * (r ^ 2 * Q u x r) + 14 * ∫ τ in (ρ / 4)..(2 * ρ), F θ τ := by
    intro θ hθ
    simp only [hF]
    have hg2 : Continuous (fun τ => ‖fderiv ℝ u (x + circleMap 0 τ θ)‖) :=
      cont_grad hu x (a := fun τ => τ) (b := fun _ => θ) continuous_id continuous_const
    have h2 := ray_sq hu (x := x) (θ := θ) hs.1 hsr hr.2
    have h3 : ρ / 4 * ∫ τ in (ρ / 4)..(2 * ρ), ‖fderiv ℝ u (x + circleMap 0 τ θ)‖ ^ 2 ≤
        ∫ τ in (ρ / 4)..(2 * ρ), τ * ‖fderiv ℝ u (x + circleMap 0 τ θ)‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      exact integral_mono_on hab ((continuous_const.mul (hg2.pow 2)).intervalIntegrable _ _)
        ((continuous_id.mul (hg2.pow 2) : Continuous fun τ => τ * _).intervalIntegrable _ _)
        fun τ hτ => mul_le_mul_of_nonneg_right hτ.1 (sq_nonneg _)
    have h4 : 0 ≤ ∫ τ in (ρ / 4)..(2 * ρ), ‖fderiv ℝ u (x + circleMap 0 τ θ)‖ ^ 2 :=
      integral_nonneg hab fun _ _ => sq_nonneg _
    have h5 := far_sq hu hr0 hθ₀ h0 hθ
    have h6 : (2 * ρ - ρ / 4) * ∫ τ in (ρ / 4)..(2 * ρ), ‖fderiv ℝ u (x + circleMap 0 τ θ)‖ ^ 2
        ≤ 7 * ∫ τ in (ρ / 4)..(2 * ρ), τ * ‖fderiv ℝ u (x + circleMap 0 τ θ)‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 7)
      refine le_trans (le_of_eq ?_) this
      ring
    have h7 := sq_nonneg (u (x + circleMap 0 s θ) - 2 * u (x + circleMap 0 r θ))
    nlinarith only [h2.trans h6, h5, h7]
  have hI : IntegrableOn (Function.uncurry F) (uIoc (-π) π ×ˢ uIoc (ρ / 4) (2 * ρ)) :=
    (hFc.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have hswap : ∫ θ in (-π)..π, ∫ τ in (ρ / 4)..(2 * ρ), F θ τ =
      ∫ τ in (ρ / 4)..(2 * ρ), τ * Q u x τ := by
    rw [intervalIntegral_intervalIntegral_swap hI]
    refine integral_congr fun τ _ => ?_
    simp only [hF]
    unfold Q
    exact intervalIntegral.integral_const_mul _ _
  obtain ⟨G, hG, hGc⟩ : ∃ G : ℝ → ℝ, (∀ θ, G θ = u (x + circleMap 0 s θ)) ∧ Continuous G := by
    refine ⟨fun θ => u (x + circleMap 0 s θ), fun _ => rfl, ?_⟩
    exact hu.continuous.comp (continuous_const.add (continuous_circleMap 0 s))
  obtain ⟨J, hJ, hJcont⟩ : ∃ J : ℝ → ℝ, (∀ θ, J θ = ∫ τ in (ρ / 4)..(2 * ρ), F θ τ) ∧
      Continuous J := ⟨_, fun _ => rfl, hJc⟩
  have hGi : IntervalIntegrable (fun θ => G θ ^ 2) volume (-π) π :=
    (hGc.pow 2).intervalIntegrable _ _
  have h14 : IntervalIntegrable (fun θ => 14 * J θ) volume (-π) π :=
    (continuous_const.mul hJcont).intervalIntegrable _ _
  have hmono : ∫ θ in (-π)..π, G θ ^ 2 ≤
      ∫ θ in (-π)..π, (4 * π * (r ^ 2 * Q u x r) + 14 * J θ) := by
    refine integral_mono_on hππ hGi (intervalIntegrable_const.add h14) fun θ hθ => ?_
    rw [hG, hJ]
    exact hpt θ hθ
  have hswap' : ∫ θ in (-π)..π, J θ = ∫ τ in (ρ / 4)..(2 * ρ), τ * Q u x τ := by
    simp only [hJ]
    exact hswap
  rw [intervalIntegral.integral_add intervalIntegrable_const h14,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hswap',
    smul_eq_mul] at hmono
  simp only [hG] at hmono
  refine hmono.trans_eq ?_
  ring

/-- The circle integral of `|u|` at a small radius is controlled by the energy of the
disk, when `u` vanishes somewhere on every circle of radius in `[ρ, 2ρ]`. -/
theorem circle_abs_le {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ r ∈ Icc ρ (2 * ρ), ∃ θ ∈ Ioc (-π) π, u (x + circleMap 0 r θ) = 0)
    {s : ℝ} (hs : s ∈ Icc (ρ / 4) (ρ / 2)) :
    ∫ θ in (-π)..π, |u (x + circleMap 0 s θ)| ≤
      40 * Real.sqrt (∫ r in (0)..(2 * ρ), r * Q u x r) := by
  have hπ := Real.pi_pos
  have hππ : (-π) ≤ π := by linarith
  have hQc := cont_Q hu x
  have hrQ : Continuous (fun r => r * Q u x r) := continuous_id.mul hQc
  have hr2Q : Continuous (fun r => r ^ 2 * Q u x r) := (continuous_id.pow 2).mul hQc
  have hcirc : Continuous (fun t => u (x + circleMap 0 s t)) :=
    hu.continuous.comp (continuous_const.add (continuous_circleMap 0 s))
  have hsub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * ρ) :
      ∫ r in a..b, r * Q u x r ≤ ∫ r in (0)..(2 * ρ), r * Q u x r := by
    refine integral_mono_interval ha hab hb ?_ (hrQ.intervalIntegrable _ _)
    exact (ae_restrict_mem measurableSet_Ioc).mono fun r hr => mul_nonneg hr.1.le (Q_nonneg u x r)
  have hE0 : 0 ≤ ∫ r in (0)..(2 * ρ), r * Q u x r :=
    integral_nonneg (by linarith) fun r hr => mul_nonneg hr.1 (Q_nonneg u x r)
  have hmain : ∀ r ∈ Icc ρ (2 * ρ), ∫ θ in (-π)..π, u (x + circleMap 0 s θ) ^ 2 ≤
      8 * π ^ 2 * (r ^ 2 * Q u x r) + 14 * ∫ r in (0)..(2 * ρ), r * Q u x r := by
    intro r hr
    refine (small_sq hu hρ hs hr (hz r hr)).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left (hsub (by linarith) (by linarith) le_rfl) (by norm_num)
  have h3 := hsub (a := ρ) (b := 2 * ρ) hρ.le (by linarith) le_rfl
  have h2 : ∫ r in ρ..2 * ρ, r ^ 2 * Q u x r ≤ 2 * ρ * ∫ r in ρ..2 * ρ, r * Q u x r := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_mono_on (by linarith) (hr2Q.intervalIntegrable _ _)
      ((continuous_const.mul hrQ : Continuous fun r => 2 * ρ * (r * Q u x r)
      ).intervalIntegrable _ _) fun r hr => ?_
    have := mul_le_mul_of_nonneg_right hr.2 (mul_nonneg (hρ.le.trans hr.1) (Q_nonneg u x r))
    refine le_trans (le_of_eq ?_) this
    ring
  generalize hE : ∫ r in (0)..(2 * ρ), r * Q u x r = E at hE0 hmain h3 ⊢
  generalize hH : ∫ θ in (-π)..π, u (x + circleMap 0 s θ) ^ 2 = H at hmain
  have hHE : H ≤ 180 * E := by
    have hic : IntervalIntegrable (fun r => 8 * π ^ 2 * (r ^ 2 * Q u x r) + 14 * E)
        volume ρ (2 * ρ) :=
      ((continuous_const.mul hr2Q).add continuous_const).intervalIntegrable _ _
    have h1 := integral_mono_on (μ := volume) (a := ρ) (b := 2 * ρ) (by linarith)
      (intervalIntegrable_const (c := H)) hic hmain
    have h8 : ∫ r in ρ..2 * ρ, 8 * π ^ 2 * (r ^ 2 * Q u x r) + 14 * E =
        8 * π ^ 2 * (∫ r in ρ..2 * ρ, r ^ 2 * Q u x r) + ρ * (14 * E) := by
      have hi : IntervalIntegrable (fun r => 8 * π ^ 2 * (r ^ 2 * Q u x r)) volume ρ (2 * ρ) :=
        (continuous_const.mul hr2Q).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [h8, intervalIntegral.integral_const, smul_eq_mul] at h1
    have hπ2 : π ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2]
    have h4 : ∫ r in ρ..2 * ρ, r ^ 2 * Q u x r ≤ 2 * ρ * E :=
      h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
    have h5 : ρ * H ≤ ρ * (174 * E) := by
      have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 8 * π ^ 2)
      have h7 := mul_le_mul_of_nonneg_right hπ2 (mul_nonneg hρ.le hE0)
      nlinarith only [h1, h6, h7]
    exact (le_of_mul_le_mul_left h5 hρ).trans (by linarith)
  have h1 := sq_integral_le hcirc.abs hππ
  simp only [sq_abs] at h1
  rw [hH] at h1
  have h4 : (∫ θ in (-π)..π, |u (x + circleMap 0 s θ)|) ^ 2 ≤ (40 * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hE0]
    have hH0 : 0 ≤ H := hH ▸ integral_nonneg hππ fun _ _ => sq_nonneg _
    have h5 : (π - -π) * H ≤ 8 * (180 * E) :=
      mul_le_mul (by linarith [Real.pi_lt_four]) hHE hH0 (by norm_num)
    linarith only [h1.trans h5, hE0]
  exact (sq_le_sq₀ (integral_nonneg hππ fun _ _ => abs_nonneg _)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))).1 h4

/-- Polar coordinates for a bounded function with bounded support. -/
theorem polar {G : ℂ → ℝ} (hG : Measurable G) {M R : ℝ} (hM : ∀ y, |G y| ≤ M)
    (hR : 0 ≤ R) (h0 : ∀ y, R ≤ ‖y‖ → G y = 0) :
    ∫ y, G y = ∫ r in (0)..R, r * ∫ θ in (-π)..π, G (circleMap 0 r θ) := by
  have hπ := Real.pi_pos
  have hsymm (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    simp [circleMap, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  set F : ℝ × ℝ → ℝ := fun p => p.1 * G (circleMap 0 p.1 p.2) with hF
  have hFm : Measurable F := by
    refine measurable_fst.mul (hG.comp ?_)
    refine Continuous.measurable ?_
    unfold circleMap
    fun_prop
  have h1 : ∫ y, G y = ∫ p in Ioc 0 R ×ˢ Ioo (-π) π, F p := by
    rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
    simp only [hsymm, smul_eq_mul]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) (prod_mono Ioc_subset_Ioi_self Subset.rfl) ?_
    rintro p ⟨hp, hn⟩
    have : R ≤ ‖circleMap 0 p.1 p.2‖ := by
      rw [norm_circleMap_zero, abs_of_pos (show 0 < p.1 from hp.1)]
      by_contra hlt
      exact hn ⟨⟨hp.1, (not_le.1 hlt).le⟩, hp.2⟩
    rw [h0 _ this, mul_zero]
  have hint : IntegrableOn F (Ioc 0 R ×ˢ Ioo (-π) π) (volume.prod volume) := by
    refine Measure.integrableOn_of_bounded (M := R * M) ?_ hFm.aestronglyMeasurable ?_
    · rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioo_lt_top).ne
    · refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)).mono fun p hp => ?_
      rw [hF, Real.norm_eq_abs, abs_mul, abs_of_pos hp.1.1]
      exact mul_le_mul hp.1.2 (hM _) (abs_nonneg _) hR
  rw [h1, Measure.volume_eq_prod, setIntegral_prod _ hint, integral_of_le hR]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
  rw [integral_of_le (by linarith : -π ≤ π), integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.integral_const_mul _ _

/-- A smooth function vanishing on every circle of radius in `[ρ, 2ρ]` somewhere has small
radial averages near the centre when its energy on the disk of radius `2ρ` is small. -/
theorem radial_pair_le {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : ∀ r ∈ Icc ρ (2 * ρ), ∃ θ ∈ Ioc (-π) π, u (x + circleMap 0 r θ) = 0)
    {ψ : ℂ → ℝ} (hψc : Continuous ψ) (hψ0 : ∀ y, 0 ≤ ψ y)
    (hψr : ∀ r θ, ψ (circleMap 0 r θ) = ψ (circleMap 0 r 0))
    (hψs : ∀ y, ψ y ≠ 0 → ρ / 4 ≤ ‖y‖ ∧ ‖y‖ < ρ / 2) :
    |∫ y, u (x + y) * ψ y| ≤
      40 * Real.sqrt (∫ y in ball x (2 * ρ), ‖fderiv ℝ u y‖ ^ 2) * ∫ y, ψ y := by
  have hπ := Real.pi_pos
  have hππ : (-π) ≤ π := by linarith
  have h2ρ : (0 : ℝ) ≤ 2 * ρ := by linarith
  have hψsupp : ∀ y, 2 * ρ ≤ ‖y‖ → ψ y = 0 := by
    intro y hy
    by_contra h
    linarith [(hψs y h).2]
  have hψcs : HasCompactSupport ψ := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) (2 * ρ))
    fun y hy => hψsupp y (by
      rw [mem_closedBall, dist_zero_right, not_le] at hy
      exact hy.le)
  obtain ⟨M, hM⟩ := hψc.bounded_above_of_compact_support hψcs
  have huc : Continuous (fun y => u (x + y)) := hu.continuous.comp (continuous_const.add continuous_id)
  obtain ⟨N, hN⟩ := (isCompact_closedBall (0 : ℂ) (2 * ρ)).exists_bound_of_continuousOn
    huc.continuousOn
  have hdc : Continuous (fun y => ‖fderiv ℝ u (x + y)‖ ^ 2) :=
    ((hu.continuous_fderiv one_ne_zero).comp (continuous_const.add continuous_id)).norm.pow 2
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) (2 * ρ)).exists_bound_of_continuousOn
    hdc.continuousOn
  -- energy in polar coordinates
  have hEn : ∫ y in ball x (2 * ρ), ‖fderiv ℝ u y‖ ^ 2 = ∫ r in (0)..(2 * ρ), r * Q u x r := by
    set G : ℂ → ℝ := (ball (0 : ℂ) (2 * ρ)).indicator (fun y => ‖fderiv ℝ u (x + y)‖ ^ 2) with hG
    have h1 : ∫ y in ball x (2 * ρ), ‖fderiv ℝ u y‖ ^ 2 = ∫ y, G y := by
      rw [← MeasureTheory.integral_indicator measurableSet_ball,
        ← integral_add_left_eq_self ((ball x (2 * ρ)).indicator fun y => ‖fderiv ℝ u y‖ ^ 2) x]
      congr 1
      funext y
      have hiff : x + y ∈ ball x (2 * ρ) ↔ y ∈ ball (0 : ℂ) (2 * ρ) := by simp [mem_ball, dist_eq_norm]
      by_cases h : y ∈ ball (0 : ℂ) (2 * ρ)
      · rw [hG, indicator_of_mem h, indicator_of_mem (hiff.2 h)]
      · rw [hG, indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h)]
    have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 (mem_closedBall_self h2ρ))
    rw [h1, polar (M := L) (R := 2 * ρ) (hdc.measurable.indicator measurableSet_ball) ?_ h2ρ ?_]
    · rw [integral_of_le h2ρ, integral_of_le h2ρ, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      change r * _ = r * Q u x r
      congr 1
      unfold Q
      refine integral_congr fun θ _ => ?_
      rw [indicator_of_mem]
      rw [mem_ball, dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
      exact hr.2
    · intro y
      by_cases hy : y ∈ ball (0 : ℂ) (2 * ρ)
      · rw [indicator_of_mem hy, ← Real.norm_eq_abs]
        exact hL y (ball_subset_closedBall hy)
      · rw [indicator_of_notMem hy, abs_zero]
        exact hL0
    · intro y hy
      rw [indicator_of_notMem]
      rw [mem_ball, dist_zero_right]
      exact not_lt.2 hy
  rw [hEn]
  set E := ∫ r in (0)..(2 * ρ), r * Q u x r with hE
  set p : ℝ → ℝ := fun r => ψ (circleMap 0 r 0) with hp
  have hpc : Continuous p := by
    refine hψc.comp ?_
    unfold circleMap
    fun_prop
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0 (mem_closedBall_self h2ρ))
  have hA : ∫ y, u (x + y) * ψ y =
      ∫ r in (0)..(2 * ρ), r * (p r * ∫ θ in (-π)..π, u (x + circleMap 0 r θ)) := by
    rw [polar (G := fun y => u (x + y) * ψ y) (M := N * M) (R := 2 * ρ)
      (huc.mul hψc).measurable ?_ h2ρ ?_]
    · refine integral_congr fun r _ => ?_
      change r * _ = r * _
      congr 1
      rw [← intervalIntegral.integral_const_mul]
      refine integral_congr fun θ _ => ?_
      change _ * ψ _ = ψ _ * _
      rw [hψr, mul_comm]
    · intro y
      by_cases hy : 2 * ρ ≤ ‖y‖
      · rw [hψsupp y hy, mul_zero, abs_zero]
        exact mul_nonneg hN0 hM0
      · rw [abs_mul]
        refine mul_le_mul (hN y ?_) (hM y) (abs_nonneg _) hN0
        rw [mem_closedBall, dist_zero_right]
        exact (not_le.1 hy).le
    · intro y hy
      rw [hψsupp y hy, mul_zero]
  have hB : ∫ y, ψ y = ∫ r in (0)..(2 * ρ), r * (p r * (2 * π)) := by
    rw [polar (M := M) (R := 2 * ρ) hψc.measurable (fun y => hM y) h2ρ hψsupp]
    refine integral_congr fun r _ => ?_
    change r * _ = r * _
    congr 1
    rw [integral_congr (g := fun _ => p r) (fun θ _ => hψr r θ), intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have hcI : Continuous (fun r => ∫ θ in (-π)..π, u (x + circleMap 0 r θ)) := by
    refine continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r θ => u (x + circleMap 0 r θ)) ?_ _ _
    refine hu.continuous.comp (continuous_const.add ?_)
    unfold circleMap
    fun_prop
  have hbound : ∀ r ∈ Ioc 0 (2 * ρ), ‖r * (p r * ∫ θ in (-π)..π, u (x + circleMap 0 r θ))‖ ≤
      40 * Real.sqrt E * (r * p r) := by
    intro r hr
    have hp0 : 0 ≤ p r := hψ0 _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hr.1, abs_of_nonneg hp0]
    by_cases h : p r = 0
    · simp [h]
    have h' := hψs _ h
    rw [norm_circleMap_zero, abs_of_pos hr.1] at h'
    have h1 := circle_abs_le hu hρ hz (s := r) ⟨h'.1, h'.2.le⟩
    have h2 := (abs_integral_le_integral_abs (μ := volume)
      (f := fun θ => u (x + circleMap 0 r θ)) hππ).trans h1
    calc r * (p r * |∫ θ in (-π)..π, u (x + circleMap 0 r θ)|)
        ≤ r * (p r * (40 * Real.sqrt E)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hp0) hr.1.le
      _ = 40 * Real.sqrt E * (r * p r) := by ring
  have hC := norm_integral_le_of_norm_le h2ρ (μ := volume)
    (Eventually.of_forall hbound)
    ((continuous_const.mul (continuous_id.mul hpc) : Continuous
      fun r => 40 * Real.sqrt E * (r * p r)).intervalIntegrable _ _)
  rw [← hA, Real.norm_eq_abs, intervalIntegral.integral_const_mul] at hC
  refine hC.trans ?_
  have h1 : ∫ r in (0)..(2 * ρ), r * p r ≤ ∫ y, ψ y := by
    rw [hB]
    refine integral_mono_on h2ρ ((continuous_id.mul hpc : Continuous fun r => r * p r
      ).intervalIntegrable _ _) ((continuous_id.mul (hpc.mul continuous_const) : Continuous
      fun r => r * (p r * (2 * π))).intervalIntegrable _ _) fun r hr => ?_
    have h2 : p r ≤ p r * (2 * π) :=
      le_mul_of_one_le_right (hψ0 _) (by linarith [Real.pi_gt_three])
    exact mul_le_mul_of_nonneg_left h2 hr.1
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

end IGBlueprint.PrintedIV.Ann
