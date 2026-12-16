import IGBlueprint.Lib.N21_3GreenRad
import IGBlueprint.Lib.N21_3Punct
import InteractingSLE.Spec.Coupling.WholeField8Shift

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory TopologicalSpace

open SupercriticalConformalCovariance (IsConformalBijection)
open QuantumZipper (H zeroGFFTestCov)

/-! # Node 21.3: harmonic averaging in the disc

The disc form of the harmonic averaging step of 21.3 (IG.tex, the computation `G_pp = G_0 − t`).

* `zeroGFFTestCov_sub_of_two`: for two domains `U₁, U₂ ⊆ ℍ` with conformal maps `ψᵢ : Uᵢ → 𝔻`,
  `ψᵢ(z) = 0`, and a radial test `a ≥ 0` about `z` supported in both,
  `Var_{U₂}(a) − Var_{U₁}(a) = (∫ a)² (log|ψ₁'(z)| − log|ψ₂'(z)|)`.
* `zeroGFFTestCov_disc_sub`: for `U ⊆ 𝔻` containing `B̄(0, δ)` and a conformal `Φ : U → 𝔻` with
  `Φ(0) = 0`, `Var_𝔻(a) − Var_U(a) = (∫ a)² log|Φ'(0)|` (translate by `2i` into `ℍ`).
* `zeroGFFTestCov_disc_diff_zero`: removing `0` from a domain in `𝔻` does not change the variance of
  a test supported away from `0`.

In the exterior chart of the plane picture, `Φ = g_t⁻¹ ∘ g_s` with `g_r = 1/F_r` normalized by
`g_r'(0) = e^{-r}`, so `log|Φ'(0)| = t − s`. -/

namespace IGBlueprint.Lib.N21_3

open InteractingSLE

/-- A smooth function vanishing off `B̄(z, δ)` is a test function on any open set containing
the ball. -/
def ballTest {U : Opens ℂ} {a : ℂ → ℝ} (hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) {z : ℂ}
    {δ : ℝ} (hsupp : ∀ x, δ < ‖x - z‖ → a x = 0) (hB : closedBall z δ ⊆ U) :
    LQGMetric.TestOn U :=
  have hts : tsupport a ⊆ closedBall z δ := closure_minimal (fun x hx => by
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    exact hx (hsupp x (not_le.1 h))) isClosed_closedBall
  ⟨a, hac, (isCompact_closedBall z δ).of_isClosed_subset (isClosed_tsupport a) hts,
    hts.trans hB⟩

theorem coe_ballTest {U : Opens ℂ} {a : ℂ → ℝ} (hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    {z : ℂ} {δ : ℝ} (hsupp : ∀ x, δ < ‖x - z‖ → a x = 0) (hB : closedBall z δ ⊆ U) :
    ⇑(ballTest hac hsupp hB) = a := rfl

theorem tsupport_subset_closedBall {a : ℂ → ℝ} {z : ℂ} {δ : ℝ}
    (hsupp : ∀ x, δ < ‖x - z‖ → a x = 0) : tsupport a ⊆ closedBall z δ :=
  closure_minimal (fun x hx => by
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    exact hx (hsupp x (not_le.1 h))) isClosed_closedBall

/-- **Two domains.** -/
theorem zeroGFFTestCov_sub_of_two {U₁ U₂ : Opens ℂ} (h₁ : (U₁ : Set ℂ) ⊆ H)
    (h₂ : (U₂ : Set ℂ) ⊆ H) {ψ₁ ψ₂ : ℂ → ℂ} (hψ₁ : IsConformalBijection ψ₁ U₁ (ball 0 1))
    (hψ₂ : IsConformalBijection ψ₂ U₂ (ball 0 1)) {z : ℂ} (hz₁ : ψ₁ z = 0) (hz₂ : ψ₂ z = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hB₁ : closedBall z δ ⊆ U₁) (hB₂ : closedBall z δ ⊆ U₂)
    {a : ℂ → ℝ} (hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (ha0 : ∀ x, 0 ≤ a x)
    (hsupp : ∀ x, δ < ‖x - z‖ → a x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), a (z + c * y) = a (z + y)) :
    zeroGFFTestCov U₂ a a - zeroGFFTestCov U₁ a a =
      (∫ x, a x) ^ 2 * (Real.log ‖deriv ψ₁ z‖ - Real.log ‖deriv ψ₂ z‖) := by
  have e₁ := zeroGFFTestCov_sub_eq_log_confRadius_radial h₁ hψ₁ hz₁ hδ hB₁
    (ballTest hac hsupp hB₁) ha0 hsupp hrad
  have e₂ := zeroGFFTestCov_sub_eq_log_confRadius_radial h₂ hψ₂ hz₂ hδ hB₂
    (ballTest hac hsupp hB₂) ha0 hsupp hrad
  simp only [coe_ballTest] at e₁ e₂
  linear_combination e₁ - e₂

/-- The translation `z ↦ z - c` as a bijection `U + c → U`. -/
theorem bijOn_sub_preimage (U : Set ℂ) (c : ℂ) :
    BijOn (fun z => z - c) ((fun z => z - c) ⁻¹' U) U :=
  ⟨fun _ h => h, fun _ _ _ _ h => sub_left_injective h,
    fun y hy => ⟨y + c, by simpa using hy, by simp⟩⟩

theorem zeroGFFTestCov_translate (D : Set ℂ) (c : ℂ) {a : ℂ → ℝ} (hac : Continuous a) :
    zeroGFFTestCov ((fun z => z - c) ⁻¹' D) (fun z => a (z - c)) (fun z => a (z - c)) =
      zeroGFFTestCov D a a := by
  have h := WholeField.zeroGFFTestCov_comp_add c ((fun z => z - c) ⁻¹' D)
    (ρ := fun z => a (z - c)) (σ := fun z => a (z - c))
    (hac.comp (continuous_sub_right c)) (hac.comp (continuous_sub_right c))
  simp only [add_sub_cancel_right] at h
  rw [← h]
  congr 1
  ext z; simp

/-- The shift used to move the unit disc into `ℍ`. -/
def shiftH : ℂ := 2 * I

theorem preimage_sub_shiftH_subset_H {U : Set ℂ} (hU : U ⊆ ball 0 1) :
    (fun z => z - shiftH) ⁻¹' U ⊆ H := by
  intro z hz
  have h := hU hz
  rw [mem_ball, dist_zero_right] at h
  have him : |(z - shiftH).im| < 1 := (abs_im_le_norm _).trans_lt h
  have : (z - shiftH).im = z.im - 2 := by simp [shiftH]
  rw [this, abs_lt] at him
  show 0 < z.im
  linarith

/-- **Harmonic averaging in the disc.** -/
theorem zeroGFFTestCov_disc_sub {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ ball 0 1) {Φ : ℂ → ℂ}
    (hΦ : IsConformalBijection Φ U (ball 0 1)) (hΦ0 : Φ 0 = 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : closedBall 0 δ ⊆ U) {a : ℂ → ℝ} (hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a)
    (ha0 : ∀ x, 0 ≤ a x) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y) :
    zeroGFFTestCov (ball 0 1) a a - zeroGFFTestCov U a a =
      (∫ x, a x) ^ 2 * Real.log ‖deriv Φ 0‖ := by
  set c := shiftH
  have hcont : Continuous a := hac.continuous
  let U₁ : Opens ℂ := ⟨(fun z => z - c) ⁻¹' U, hU.preimage (continuous_sub_right c)⟩
  let U₂ : Opens ℂ := ⟨(fun z => z - c) ⁻¹' ball 0 1, isOpen_ball.preimage (continuous_sub_right c)⟩
  have hd : DifferentiableOn ℂ (fun z => z - c) univ :=
    (differentiable_id.sub_const c).differentiableOn
  have hψ₁ : IsConformalBijection (fun z => Φ (z - c)) U₁ (ball 0 1) := by
    refine ⟨hΦ.1.comp (hd.mono (subset_univ _)) (fun _ h => h), ?_⟩
    exact hΦ.2.comp (bijOn_sub_preimage U c)
  have hψ₂ : IsConformalBijection (fun z => z - c) U₂ (ball 0 1) :=
    ⟨hd.mono (subset_univ _), bijOn_sub_preimage (ball 0 1) c⟩
  have hB' : ∀ V : Set ℂ, closedBall 0 δ ⊆ V → closedBall c δ ⊆ (fun z => z - c) ⁻¹' V :=
    fun V hV x hx => hV (by
      rw [mem_closedBall, dist_eq_norm] at hx ⊢; simpa using hx)
  have hBD : closedBall (0 : ℂ) δ ⊆ ball 0 1 := hB.trans hUD
  have key := zeroGFFTestCov_sub_of_two (U₁ := U₁) (U₂ := U₂)
    (preimage_sub_shiftH_subset_H hUD) (preimage_sub_shiftH_subset_H subset_rfl) hψ₁ hψ₂
    (z := c) (by simp [hΦ0]) (by simp) hδ (hB' U hB) (hB' (ball 0 1) hBD)
    (a := fun z => a (z - c)) (hac.comp (contDiff_id.sub contDiff_const))
    (fun x => ha0 _) (fun x hx => hsupp _ hx)
    (fun u y => by simp only [add_sub_cancel_left]; exact hrad u y)
  have t1 := zeroGFFTestCov_translate U c hcont
  have t2 := zeroGFFTestCov_translate (ball 0 1) c hcont
  have hd1 : deriv (fun z => Φ (z - c)) c = deriv Φ 0 := by
    rw [deriv_comp_sub_const]; simp
  have hd2 : deriv (fun z : ℂ => z - c) c = 1 := by
    rw [deriv_sub_const, deriv_id'']
  have hI : ∫ x, a (x - c) = ∫ x, a x := integral_sub_right_eq_self a c
  change zeroGFFTestCov ((fun z => z - c) ⁻¹' ball 0 1) (fun z => a (z - c)) (fun z => a (z - c))
    - zeroGFFTestCov ((fun z => z - c) ⁻¹' U) (fun z => a (z - c)) (fun z => a (z - c)) = _
    at key
  rw [t1, t2, hd1, hd2, hI, norm_one, Real.log_one, sub_zero] at key
  exact key

/-- **Removing the center.** For an open `U ⊆ 𝔻` and a test supported in `U \ {0}`,
`Var_{U \ {0}}(a) = Var_U(a)`. -/
theorem zeroGFFTestCov_disc_diff_zero {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ ball 0 1)
    {a : ℂ → ℝ} (hac : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a) (hcs : HasCompactSupport a)
    (hts : tsupport a ⊆ U \ {0}) :
    zeroGFFTestCov (U \ {0}) a a = zeroGFFTestCov U a a := by
  set c := shiftH
  have hcont : Continuous a := hac.continuous
  have hV : IsOpen ((fun z => z - c) ⁻¹' U) := hU.preimage (continuous_sub_right c)
  have hVH := preimage_sub_shiftH_subset_H hUD
  have hts' : tsupport (fun z => a (z - c)) ⊆ (fun z => z - c) ⁻¹' U \ {c} := by
    intro x hx
    have hx' : x - c ∈ tsupport a := by
      have h := tsupport_comp_subset_preimage a (continuous_sub_right c) hx
      exact h
    refine ⟨(hts hx').1, fun h => (hts hx').2 ?_⟩
    rw [mem_singleton_iff] at h ⊢
    rw [h, sub_self]
  let φ : LQGMetric.TestOn upperHalfPlaneOpens :=
    ⟨fun z => a (z - c), hac.comp (contDiff_id.sub contDiff_const),
      hcs.comp_homeomorph (Homeomorph.subRight c), hts'.trans (sdiff_subset.trans hVH)⟩
  have h := zeroGFFTestCov_diff_singleton hV hVH c φ hts'
  have e : (fun z => z - c) ⁻¹' U \ {c} = (fun z => z - c) ⁻¹' (U \ {0}) := by
    ext z; simp [sub_eq_zero]
  change zeroGFFTestCov ((fun z => z - c) ⁻¹' U \ {c}) (fun z => a (z - c)) (fun z => a (z - c))
    = zeroGFFTestCov ((fun z => z - c) ⁻¹' U) (fun z => a (z - c)) (fun z => a (z - c)) at h
  rw [e, zeroGFFTestCov_translate _ c hcont, zeroGFFTestCov_translate _ c hcont] at h
  exact h

end IGBlueprint.Lib.N21_3
