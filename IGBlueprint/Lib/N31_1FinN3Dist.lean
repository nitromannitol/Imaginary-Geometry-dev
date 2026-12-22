import IGBlueprint.Lib.N24_3FinSeq
import IGBlueprint.Lib.N27_1Q14Own
import IGBlueprint.Lib.N27_1Q6High

/-!
# Node 31.1, piece N3: the image of a small disc under the exterior chart

For a hull of capacity zero the exterior chart `F K` in the disc has a derivative at least `(1 - ‖w‖) ^ N`, with one
exponent `N` for all hulls (`deriv_F_ge`). Hence in the cover chart `chE K` the image of the disc of radius `δ / 2`
at a point of height `δ` contains a disc of radius `c (δ / 2) ^ (N + 1)` (`ball_dist_sub`).
-/

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N24_3Fin (Hull capOf F R)
open IGBlueprint.Lib.N21_3 (puncDisc)
open IGBlueprint.Lib.N27_1Q14 (chE exp_punc)
open QuantumZipper.CA.Koebe

/-- The exponent of the lower bound for the derivative. -/
def dN : ℕ := ⌈3 * koebeDistExp⌉₊

theorem deriv_F_ge {K : Set ℂ} (h : Hull K) (hc : capOf K = 0) {w : ℂ} (hw : w ∈ (puncDisc : Set ℂ)) :
    (1 - ‖w‖) ^ dN ≤ ‖deriv (F K) w‖ := by
  have hw1 := N24_3Fin.mem_punc.1 hw
  have hwb : w ∈ ball (0 : ℂ) 1 := hw.1
  have hq : 0 < 1 - ‖w‖ := by linarith [hw1.1]
  have hq1 : 1 - ‖w‖ ≤ 1 := by linarith [norm_nonneg w]
  have h0 : ‖deriv (R K) 0‖ = 1 := by rw [h.R_deriv, hc]; simp
  have h1 := distortion_le_norm_deriv h.R_diff h.R_inj hwb
  have h2 := norm_sub_le_growth_global h.R_diff h.R_inj hwb
  rw [h0, dist_zero_right, div_one, one_mul] at h1 h2
  rw [h.R_zero, sub_zero] at h2
  have hC := koebeDistExp_pos
  set q := 1 - ‖w‖
  set p := q ^ koebeDistExp with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hq _
  rw [Real.rpow_neg hq.le, ← hp] at h2
  have h3 : ‖R K w‖ ≤ p⁻¹ := h2.trans (mul_le_of_le_one_left (inv_pos.2 hp0).le hw1.1.le)
  have hFd : HasDerivAt (F K) (deriv (F K) w) w :=
    (h.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hw)).hasDerivAt
  have hF0 := h.F_ne hw
  have hRd : deriv (R K) w = -deriv (F K) w / (F K w) ^ 2 :=
    ((hFd.inv hF0).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (N21_3.isOpen_puncDisc.mem_nhds hw) fun v hv => h.R_eq hv)).deriv
  have h4 : ‖deriv (F K) w‖ * ‖R K w‖ ^ 2 = ‖deriv (R K) w‖ := by
    rw [hRd, h.R_eq hw, norm_div, norm_neg, norm_pow, norm_inv]
    field_simp
  have h5 : p ≤ ‖deriv (F K) w‖ * p⁻¹ ^ 2 := by
    rw [← h4] at h1
    exact h1.trans (by gcongr)
  have h6 : p ^ 3 ≤ ‖deriv (F K) w‖ := by
    have := mul_le_mul_of_nonneg_right h5 (sq_nonneg p)
    calc p ^ 3 = p * p ^ 2 := by ring
      _ ≤ _ := this
      _ = _ := by field_simp
  refine le_trans ?_ h6
  rw [hp, ← Real.rpow_natCast (q ^ koebeDistExp) 3, ← Real.rpow_mul hq.le, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_ge hq hq1 ?_
  have := Nat.le_ceil (3 * koebeDistExp)
  unfold dN
  push_cast
  linarith

/-- The constant of `ball_dist_sub`. -/
def dc : ℝ := koebeCovConst / 3

theorem dc_pos : 0 < dc := div_pos koebeCovConst_pos (by norm_num)

theorem ball_dist_sub {K : Set ℂ} (h : Hull K) (hc : capOf K = 0) {y : ℂ} (h0 : 0 < y.im) (h1 : y.im ≤ 1 / 2) :
    ball (chE K y) (dc * (y.im / 2) ^ (dN + 1)) ⊆ chE K '' ball y (y.im / 2) := by
  set δ := y.im with hδ
  have hsub : ball y (δ / 2) ⊆ IGBlueprint.H := fun v hv => by
    have h2 := (Complex.abs_im_le_norm (v - y)).trans_lt (mem_ball_iff_norm.1 hv)
    rw [Complex.sub_im] at h2
    show 0 < v.im
    linarith [(abs_lt.1 h2).1]
  have hinj : InjOn (chE K) (ball y (δ / 2)) := by
    refine (N27_1Q14.chE_inj h y.re).mono fun v hv => ?_
    refine ⟨hsub hv, mem_ball_iff_norm.2 ?_⟩
    have h2 : ‖y - (y.re : ℂ)‖ = δ := by
      have h3 : y - (y.re : ℂ) = (δ : ℂ) * Complex.I := by apply Complex.ext <;> simp [hδ]
      rw [h3, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have h3 := norm_add_le (v - y) (y - (y.re : ℂ))
    rw [sub_add_sub_cancel] at h3
    linarith [mem_ball_iff_norm.1 hv]
  have hyH : y ∈ IGBlueprint.H := h0
  have hk := ball_subset_image_koebe ((N27_1Q14.chE_diff h).mono hsub) hinj
  refine (ball_subset_ball ?_).trans hk
  set w := Complex.exp (Complex.I * y) with hw
  have hwp : w ∈ (puncDisc : Set ℂ) := exp_punc hyH
  have hwn : ‖w‖ = Real.exp (-δ) := by rw [hw, Complex.norm_exp]; simp [hδ]
  have hd : HasDerivAt (chE K) (deriv (F K) w * (w * (Complex.I * 1))) y :=
    (h.F_diff.differentiableAt (N21_3.isOpen_puncDisc.mem_nhds hwp)).hasDerivAt.comp y
      ((hasDerivAt_id y).const_mul Complex.I).cexp
  rw [hd.deriv, mul_one, norm_mul, norm_mul, Complex.norm_I, mul_one]
  have h2 := deriv_F_ge h hc hwp
  have h3 : δ / 2 ≤ 1 - ‖w‖ := by
    rw [hwn, Real.exp_neg]
    have h4 := Real.add_one_le_exp δ
    have h5 : (Real.exp δ)⁻¹ ≤ (δ + 1)⁻¹ := inv_anti₀ (by linarith) h4
    have h6 : (δ + 1)⁻¹ ≤ 1 - δ / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have h4 : 1 / 3 ≤ ‖w‖ := by
    rw [hwn, Real.exp_neg, one_div]
    refine inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.2 (h1.trans (by norm_num : (1 / 2 : ℝ) ≤ 1))).trans ?_)
    linarith [Real.exp_one_lt_d9]
  have h5 : (δ / 2) ^ dN ≤ ‖deriv (F K) w‖ := (pow_le_pow_left₀ (by linarith) h3 _).trans h2
  have hK := koebeCovConst_pos
  calc dc * (δ / 2) ^ (dN + 1) = koebeCovConst * (δ / 2) * ((δ / 2) ^ dN * (1 / 3)) := by unfold dc; ring
    _ ≤ _ := by gcongr

end IGBlueprint.Lib.N31_1Fin
