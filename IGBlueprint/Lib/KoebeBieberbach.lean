import IGBlueprint.Lib.Koebe
import QuantumZipper.Proofs.Complex.KoebeBasic

/-! The odd square-root transform reduces the second Bieberbach coefficient to the
first inverse-power coefficient of an injective exterior map. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.KoebeBieberbach

private theorem inv_sq_mem_ball {z : ℂ} (hz : 1 < ‖z‖) :
    z⁻¹ ^ 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_pow, norm_inv]
  have hinv : ‖z‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hz
  have hp : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  nlinarith

/-- The derivative of the reciprocal square-root factor is minus one quarter of (f''(0)).
The associated exterior function is injective and holomorphic outside the unit disk. -/
theorem exists_odd_exterior_factor {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (h0 : f 0 = 0) (h1 : deriv f 0 = 1) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) ∧ h 0 = 1 ∧
      deriv h 0 = -deriv (deriv f) 0 / 4 ∧
      DifferentiableOn ℂ (fun z => z * h (z⁻¹ ^ 2)) {z | 1 < ‖z‖} ∧
      InjOn (fun z => z * h (z⁻¹ ^ 2)) {z | 1 < ‖z‖} := by
  have h0D : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have hD : (ball (0 : ℂ) 1) ∈ 𝓝 0 := isOpen_ball.mem_nhds h0D
  let φ := dslope f 0
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := Koebe.differentiableOn_phi hd
  have hφ0 : φ 0 = 1 := Koebe.phi_zero h1
  have hφne : ∀ z ∈ ball (0 : ℂ) 1, φ z ≠ 0 := by
    intro z hz hz0
    have hval := Koebe.eq_mul_dslope h0 z
    change f z = z * φ z at hval
    rw [hz0, mul_zero, ← h0] at hval
    exact one_ne_zero (hφ0.symm.trans (hi hz h0D hval ▸ hz0))
  obtain ⟨q₀, hq₀d, hq₀⟩ := QuantumZipper.CA.Koebe.exists_sq_eq_of_ne_zero_ball hφd hφne
  have hq₀0 : q₀ 0 ^ 2 = 1 := (hq₀ 0 h0D).trans hφ0
  have hq₀ne : q₀ 0 ≠ 0 := by
    intro hz
    simp [hz] at hq₀0
  let q : ℂ → ℂ := fun z => q₀ z / q₀ 0
  have hqd : DifferentiableOn ℂ q (ball 0 1) := hq₀d.div_const _
  have hq0 : q 0 = 1 := div_self hq₀ne
  have hsquare : ∀ z ∈ ball (0 : ℂ) 1, q z ^ 2 = φ z := by
    intro z hz
    change (q₀ z / q₀ 0) ^ 2 = _
    rw [div_pow, hq₀ z hz, hq₀0, div_one]
  have hqne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := by
    intro z hz h
    exact hφne z hz (by rw [← hsquare z hz, h]; simp)
  let h : ℂ → ℂ := fun z => (q z)⁻¹
  have hhd : DifferentiableOn ℂ h (ball 0 1) := hqd.inv hqne
  have hh0 : h 0 = 1 := by simp [h, hq0]
  have hderφ : deriv (deriv f) 0 = 2 * deriv φ 0 := by
    have hEq : deriv f =ᶠ[𝓝 0] fun w => φ w + w * deriv φ w := by
      filter_upwards [hD] with w hw
      exact Koebe.deriv_eq hd h0 hw
    have hφ' := (hφd.differentiableAt hD).hasDerivAt
    have hφ'' := ((hφd.deriv isOpen_ball).differentiableAt hD).hasDerivAt
    have hsum := hφ'.add ((hasDerivAt_id (0 : ℂ)).mul hφ'')
    rw [hEq.deriv_eq]
    change deriv (φ + id * deriv φ) 0 = _
    rw [hsum.deriv]
    simp [id]
    ring
  have hderq : deriv φ 0 = 2 * deriv q 0 := by
    have hEq : φ =ᶠ[𝓝 0] fun w => q w ^ 2 := by
      filter_upwards [hD] with w hw
      exact (hsquare w hw).symm
    rw [hEq.deriv_eq, ((hqd.differentiableAt hD).hasDerivAt.fun_pow 2).deriv, hq0]
    norm_num
  have hderh : deriv h 0 = -deriv (deriv f) 0 / 4 := by
    have hh : HasDerivAt h (-deriv q 0 / q 0 ^ 2) 0 :=
      (hqd.differentiableAt hD).hasDerivAt.inv (hqne 0 h0D)
    rw [hh.deriv, hq0, hderφ, hderq]
    ring
  let F : ℂ → ℂ := fun z => z * h (z⁻¹ ^ 2)
  refine ⟨h, hhd, hh0, hderh, ?_, ?_⟩
  · intro z hz
    have hzlt : 1 < ‖z‖ := hz
    have hz0 : z ≠ 0 := by intro e; rw [e, norm_zero] at hzlt; linarith
    have hg : DifferentiableWithinAt ℂ (fun w : ℂ => w⁻¹ ^ 2) {w | 1 < ‖w‖} z :=
      ((differentiableWithinAt_id.inv hz0).pow 2)
    have hu : DifferentiableWithinAt ℂ (fun w => h (w⁻¹ ^ 2)) {w | 1 < ‖w‖} z :=
      DifferentiableWithinAt.comp (f := fun w : ℂ => w⁻¹ ^ 2) (g := h) z
        (hhd _ (inv_sq_mem_ball hzlt)) hg (fun w hw => inv_sq_mem_ball hw)
    exact differentiableWithinAt_id.mul hu
  · have hFInvSq : ∀ z : ℂ, 1 < ‖z‖ → (F z)⁻¹ ^ 2 = f (z⁻¹ ^ 2) := by
      intro z hz
      have hv := Koebe.eq_mul_dslope h0 (z⁻¹ ^ 2)
      change f (z⁻¹ ^ 2) = z⁻¹ ^ 2 * φ (z⁻¹ ^ 2) at hv
      change (z * (q (z⁻¹ ^ 2))⁻¹)⁻¹ ^ 2 = _
      rw [mul_inv, inv_inv, mul_pow, hsquare _ (inv_sq_mem_ball hz), hv]
    intro z hz w hw e
    change F z = F w at e
    have hzlt : 1 < ‖z‖ := hz
    have hwlt : 1 < ‖w‖ := hw
    have harg := hi (inv_sq_mem_ball hzlt) (inv_sq_mem_ball hwlt)
      ((hFInvSq z hzlt).symm.trans ((congrArg (fun x : ℂ => x⁻¹ ^ 2) e).trans (hFInvSq w hwlt)))
    rw [inv_pow, inv_pow, inv_inj] at harg
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp harg with he | he
    · exact he
    · have hneg : F z = -F w := by rw [he]; simp [F, h]
      have hne : F w ≠ 0 := by
        have hw0 : w ≠ 0 := by intro e'; rw [e', norm_zero] at hwlt; linarith
        exact mul_ne_zero hw0 (inv_ne_zero (hqne _ (inv_sq_mem_ball hwlt)))
      exfalso
      apply hne
      linear_combination (e.symm.trans hneg) / 2

/-- Any bound on the first inverse-power coefficient of the odd exterior transform gives
the normalized second Bieberbach coefficient bound. -/
theorem secondCoeffBound_of_exterior
    (harea : ∀ h : ℂ → ℂ, DifferentiableOn ℂ h (ball 0 1) → h 0 = 1 →
      DifferentiableOn ℂ (fun z => z * h (z⁻¹ ^ 2)) {z | 1 < ‖z‖} →
      InjOn (fun z => z * h (z⁻¹ ^ 2)) {z | 1 < ‖z‖} → ‖deriv h 0‖ ≤ 1)
    (f : ℂ → ℂ) (hd : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (h0 : f 0 = 0) (h1 : deriv f 0 = 1) : ‖deriv (deriv f) 0‖ ≤ 4 := by
  obtain ⟨h, hhd, hh0, hder, hFd, hFi⟩ := exists_odd_exterior_factor hd hi h0 h1
  have hbound := harea h hhd hh0 hFd hFi
  rw [hder, norm_div, norm_neg, show ‖(4 : ℂ)‖ = 4 by norm_num] at hbound
  linarith

end IGBlueprint.Lib.KoebeBieberbach
