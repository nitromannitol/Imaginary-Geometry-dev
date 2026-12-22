import IGBlueprint.Lib.N27_1FinBank

/-!
# Node 27.1, piece Q6: uniform estimates high up in the log chart

The slope of the correction `cor` of a hull is below one at points with `‖E ζ‖ ≤ 1/40`, for every
hull (`deriv_cor_lt`), so the diagonal of the normalized pair argument lies in `(-π, 0)` there.
`J_image_small`: the chart of the image of a small hull reads the image of a point far from
the hull near zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q6

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin
open IGBlueprint.Lib.N27_1Fin (Lg cor)
open IGBlueprint.Lib.N21_3 (puncDisc)

section Hull
variable {K : Set ℂ} (h : Hull K)
include h

theorem diskB_near {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖diskB (capOf K) (mapOf K) w - 1‖ ≤ 5 * ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp [diskB]
  · rw [diskB_of_ne h0]
    have h1 := h.F_est hw h0
    set c := capOf K
    have h2 : (Real.exp (-c) : ℂ) * (Real.exp c : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    have h3 : (Real.exp (-c) : ℂ) * w * localCoord (mapOf K) w - 1 =
        (Real.exp (-c) : ℂ) * w * (F K w - (Real.exp c : ℂ) / w) := by
      show (Real.exp (-c) : ℂ) * w * F K w - 1 = _
      rw [mul_sub]
      congr 1
      field_simp
      exact h2.symm
    rw [h3, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp (-c) * ‖w‖ * (5 * Real.exp c) := by gcongr
      _ = 5 * ‖w‖ * (Real.exp (-c) * Real.exp c) := by ring
      _ = 5 * ‖w‖ := by rw [← Real.exp_add]; simp

/-- The slope of the correction is below one at a uniform height. -/
theorem deriv_cor_lt {ζ : ℂ} (hζ : ‖E ζ‖ ≤ 1 / 40) : ‖deriv (cor (capOf K) (mapOf K)) ζ‖ < 1 := by
  obtain ⟨hb, -, hbe⟩ := logAt_diskB h.spec h.zero
  set b := logAt D (diskB (capOf K) (mapOf K)) 0 0
  set k := diskB (capOf K) (mapOf K) with hk
  set w := E ζ with hw
  have hwD : w ∈ D := by show w ∈ ball (0 : ℂ) 1; rw [mem_ball_zero_iff]; linarith
  have hkd : DifferentiableOn ℂ k D := (hb.cexp).congr fun z hz => (hbe z hz).symm
  have hsub : closedBall w (1 / 40) ⊆ closedBall 0 (1 / 20) := fun z hz => by
    rw [mem_closedBall_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hz
    have := norm_sub_norm_le z w
    linarith
  have hsD : closedBall w (1 / 40) ⊆ D := hsub.trans (closedBall_subset_ball (by norm_num))
  have h1 : HasDerivAt b (deriv b w) w := (hb.differentiableAt (isOpen_D'.mem_nhds hwD)).hasDerivAt
  have h2 : HasDerivAt k (Complex.exp (b w) * deriv b w) w :=
    h1.cexp.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_D'.mem_nhds hwD) fun z hz => (hbe z hz).symm)
  have h3 : ‖deriv (fun z => k z - 1) w‖ ≤ 1 / 4 / (1 / 40) := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) ?_ fun z hz => ?_
    · refine DifferentiableOn.diffContOnCl_ball (U := D) (hkd.sub_const 1) ?_
      exact hsD
    · have h4 := mem_closedBall_zero_iff.1 (hsub (sphere_subset_closedBall hz))
      refine (diskB_near h (by linarith)).trans ?_
      linarith
  rw [deriv_sub_const, h2.deriv, hbe w hwD, norm_mul] at h3
  have h5 : 7 / 8 ≤ ‖k w‖ := by
    have h6 := diskB_near h (w := w) (by linarith)
    have h7 := norm_sub_norm_le (1 : ℂ) (k w)
    rw [norm_one, norm_sub_rev] at h7
    linarith
  have h8 : HasDerivAt (cor (capOf K) (mapOf K)) (deriv b w * (E ζ * Complex.I)) ζ :=
    h1.comp ζ (E_deriv ζ)
  rw [h8.deriv, norm_mul, norm_mul, Complex.norm_I, mul_one]
  have h9 : 7 / 8 * ‖deriv b w‖ ≤ 1 / 4 / (1 / 40) := (mul_le_mul_of_nonneg_right h5 (norm_nonneg _)).trans h3
  calc ‖deriv b w‖ * ‖E ζ‖ ≤ ‖deriv b w‖ * (1 / 40) := by gcongr
    _ < 1 := by linarith

/-- On the diagonal the normalized pair argument lies in `(-π, 0)` at a uniform height. -/
theorem diag_mem {M : ℂ → ℂ → ℝ}
    (hn : ∀ z ∈ H, ∀ w ∈ H, (∀ τ : ℝ, 0 ≤ τ →
        ‖N4_2.dd (cor (capOf K) (mapOf K)) (z + τ * Complex.I) (w + τ * Complex.I)‖ < 1) →
          M z w ∈ Ioo (-π) 0) {ζ : ℂ} (hζ : ‖E ζ‖ ≤ 1 / 40) : M ζ ζ ∈ Ioo (-π) 0 := by
  have hH : ζ ∈ H := by
    rw [norm_E] at hζ
    show 0 < ζ.im
    by_contra h1
    have : 1 ≤ Real.exp (-ζ.im) := Real.one_le_exp (by linarith)
    linarith
  refine hn ζ hH ζ hH fun τ hτ => ?_
  unfold N4_2.dd
  rw [ite_eq_left rfl]
  refine deriv_cor_lt h ?_
  refine le_trans ?_ hζ
  rw [norm_E, norm_E]
  refine Real.exp_le_exp.2 ?_
  simp [hτ]

theorem norm_le_of_mem {z : ℂ} (hz : z ∈ K) : ‖z‖ ≤ 4 * Real.exp (capOf K) :=
  (KoebeAreaBound.exterior_estimates h.spec h.zero).1 z fun h1 => Hull.ext_disjoint h1 hz

theorem F_le {w : ℂ} (hw : ‖w‖ ≤ 1) (h0 : w ≠ 0) :
    ‖F K w‖ ≤ Real.exp (capOf K) * (‖w‖⁻¹ + 5) := by
  have h1 := h.F_est hw h0
  have h2 := norm_sub_norm_le (F K w) ((Real.exp (capOf K) : ℂ) / w)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_mul_inv] at h2
  linarith

theorem le_F {w : ℂ} (hw : ‖w‖ ≤ 1) (h0 : w ≠ 0) :
    Real.exp (capOf K) * (‖w‖⁻¹ - 5) ≤ ‖F K w‖ := by
  have h1 := h.F_est hw h0
  have h2 := norm_sub_norm_le ((Real.exp (capOf K) : ℂ) / w) (F K w)
  rw [norm_sub_rev, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, div_eq_mul_inv] at h2
  linarith

end Hull

/-- A map with modulus comparable to `ρ ‖z‖` near a small hull reads far points near zero. -/
theorem J_image_small {K : Set ℂ} (h : Hull K) {f : ℂ → ℂ} (h' : Hull (f '' K)) {ρ : ℝ} (hρ : 0 < ρ)
    (hK : ∀ z ∈ K, ‖f z‖ ≤ 2 * ρ * ‖z‖) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ = 1 / 1000)
    (hfw : ρ / 2 * ‖F K w‖ ≤ ‖f (F K w)‖) (hm : f (F K w) ∈ ext (f '' K)) :
    ‖J (f '' K) (f (F K w))‖ ≤ 1 / 40 := by
  set c := capOf K
  have hc := Real.exp_pos c
  have h1 : Real.exp (capOf (f '' K)) ≤ 8 * ρ * Real.exp c := by
    refine h'.cap_le ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff]
    have h2 := norm_le_of_mem h hz
    calc _ ≤ 2 * ρ * ‖z‖ := hK z hz
      _ ≤ 2 * ρ * (4 * Real.exp c) := by gcongr
      _ = _ := by ring
  have h2 := le_F h (by rw [hw]; norm_num) hw0
  rw [hw] at h2
  set w' := J (f '' K) (f (F K w)) with hw'
  have h3 := mem_punc.1 (h'.J_mem hm)
  have h4 := F_le h' h3.1.le h3.2
  rw [h'.F_J hm] at h4
  by_contra! hlt
  have h5 : ‖w'‖⁻¹ ≤ 40 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h6 : ‖f (F K w)‖ ≤ 8 * ρ * Real.exp c * 45 := by
    refine h4.trans ?_
    have : ‖w'‖⁻¹ + 5 ≤ 45 := by linarith
    gcongr
  have h7 : ρ / 2 * (Real.exp c * (995 : ℝ)) ≤ ‖f (F K w)‖ := by
    refine le_trans ?_ hfw
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h2) (by positivity)
    simp only [c]; norm_num
  have h8 : 0 < ρ * Real.exp c := by positivity
  nlinarith

end IGBlueprint.Lib.N27_1Q6
