import IGBlueprint.Lib.N5_4FinStab
import IGBlueprint.Lib.N5_4FinPt
import InteractingSLE.Foundations.Loewner.YuanCorollary13Slit

/-!
# Node 11.2: the flow of a driver near zero

`fl`: the flow `±√(z² + 4t)` of the zero driver off the imaginary axis. `far_all`: after a long time the flow of every driver close to
zero carries a compact set off the imaginary axis into two small neighbourhoods of `D` and `-D`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped NNReal

namespace IGBlueprint.Lib.N11_2FinUp

open IGBlueprint IGBlueprint.Lib.N5_4Fin
open QuantumZipper (IsForwardSol fwdMap)

/-- The side of a point. -/
def sg (z : ℂ) : ℂ := if 0 < z.re then 1 else -1

theorem sg_sq (z : ℂ) : sg z * sg z = 1 := by unfold sg; split_ifs <;> norm_num

theorem norm_sg (z : ℂ) : ‖sg z‖ = 1 := by unfold sg; split_ifs <;> simp

def fl (z : ℂ) (t : ℝ) : ℂ := sg z * (z ^ 2 + 4 * (t : ℂ)) ^ ((2 : ℂ)⁻¹)

theorem mem_slit {z : ℂ} (hz : z.re ≠ 0) {t : ℝ} (ht : 0 ≤ t) : z ^ 2 + 4 * (t : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases h : z.im = 0
  · left
    have h1 : 0 < z.re * z.re := mul_self_pos.2 hz
    simp only [add_re, sq, mul_re, ofReal_im, ofReal_re, re_ofNat, im_ofNat, h]
    linarith
  · right
    simp only [add_im, sq, mul_im, ofReal_im, ofReal_re, re_ofNat, im_ofNat]
    intro h0
    have h1 : z.re * z.im = 0 := by linarith
    exact (mul_ne_zero hz h) h1

theorem fl_sq (z : ℂ) (t : ℝ) : fl z t ^ 2 = z ^ 2 + 4 * (t : ℂ) := by
  rw [fl, mul_pow, Complex.cpow_ofNat_inv_pow, sq (sg z), sg_sq, one_mul]

theorem fl_ne {z : ℂ} (hz : z.re ≠ 0) {t : ℝ} (ht : 0 ≤ t) : fl z t ≠ 0 := fun h0 =>
  slitPlane_ne_zero (mem_slit hz ht) (by rw [← fl_sq, h0]; ring)

theorem fl_zero {z : ℂ} (hz : z.re ≠ 0) : fl z 0 = z := by
  unfold fl
  rw [ofReal_zero, mul_zero, add_zero]
  by_cases h : 0 < z.re
  · rw [InteractingSLE.YuanCorollary13.sq_cpow_inv_two h, sg, if_pos h, one_mul]
  · have h1 : 0 < (-z).re := by rw [neg_re]; exact neg_pos.2 ((not_lt.1 h).lt_of_ne hz)
    rw [show z ^ 2 = (-z) ^ 2 by ring, InteractingSLE.YuanCorollary13.sq_cpow_inv_two h1, sg, if_neg h]
    ring

theorem hasDerivAt_fl {z : ℂ} (hz : z.re ≠ 0) {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (fl z) (2 / fl z t) t := by
  have h := mem_slit hz ht
  have hf : HasDerivAt (fun w : ℂ => z ^ 2 + 4 * w) (4 * 1) (t : ℂ) :=
    ((hasDerivAt_id (t : ℂ)).const_mul (4 : ℂ)).const_add (z ^ 2)
  have hr := ((hf.cpow_const (c := (2 : ℂ)⁻¹) h).const_mul (sg z)).comp_ofReal
  have hne : (z ^ 2 + 4 * (t : ℂ)) ^ ((2 : ℂ)⁻¹) ≠ 0 := fun h0 => fl_ne hz ht (by rw [fl, h0, mul_zero])
  have hs : sg z ≠ 0 := fun h0 => by have := norm_sg z; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hval : 2 / fl z t = sg z * ((2 : ℂ)⁻¹ * (z ^ 2 + 4 * (t : ℂ)) ^ ((2 : ℂ)⁻¹ - 1) * (4 * 1)) := by
    unfold fl
    rw [show (2 : ℂ)⁻¹ - 1 = -(2 : ℂ)⁻¹ by norm_num, Complex.cpow_neg]
    field_simp
    rw [sq (sg z), sg_sq]
    norm_num
  rw [hval]
  exact hr

theorem sol_fl {z : ℂ} (hz : z.re ≠ 0) (T : ℝ) : IsForwardSol (fun _ => (0 : ℝ)) z T (fl z) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt (fl z) (2 / fl z t) t := fun t ht => hasDerivAt_fl hz ht.1
  have hne : ∀ t ∈ Icc (0 : ℝ) T, fl z t ≠ 0 := fun t ht => fl_ne hz ht.1
  have hcont : ContinuousOn (fl z) (Icc 0 T) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  refine ⟨hcont, fun t ht => ⟨hne t ht, ?_⟩⟩
  have hsub : uIcc 0 t ⊆ Icc 0 T := by
    rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fl z)
    (f' := fun s => 2 / fl z s) (fun s hs => hd s (hsub hs))
    ((continuousOn_const.div hcont fun s hs => hne s hs).mono hsub).intervalIntegrable
  rw [hint, fl_zero hz]
  simp

theorem fl_far (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖fl z t - sg z * ((2 * √t : ℝ) : ℂ)‖ ≤ ‖z‖ ^ 2 / (2 * √t) := by
  set D : ℝ := 2 * √t with hD
  have hD0 : 0 < D := by positivity
  set b := (z ^ 2 + 4 * (t : ℂ)) ^ ((2 : ℂ)⁻¹) with hb
  have hb2 : b ^ 2 = z ^ 2 + 4 * (t : ℂ) := Complex.cpow_ofNat_inv_pow _ 2
  have hre : 0 ≤ b.re := by rw [hb, Complex.cpow_inv_two_re]; positivity
  have hDD : (D : ℂ) ^ 2 = 4 * (t : ℂ) := by
    have h1 : D ^ 2 = 4 * t := by rw [hD, mul_pow, Real.sq_sqrt ht.le]; norm_num
    exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) h1
  have hprod : (b - D) * (b + D) = z ^ 2 := by linear_combination hb2 - hDD
  have hlow : D ≤ ‖b + D‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (abs_re_le_norm _))
    rw [add_re, ofReal_re]; linarith
  have h1 : fl z t - sg z * (D : ℂ) = sg z * (b - D) := by rw [fl, mul_sub]
  rw [h1, norm_mul, norm_sg, one_mul, le_div_iff₀ hD0, ← norm_pow, ← hprod, norm_mul]
  exact mul_le_mul_of_nonneg_left hlow (norm_nonneg _)

/-- **A driver near zero carries a compact set off the axis into two small balls.** -/
theorem far_all {Q : Set ℂ} (hQ : IsCompact Q) (hi : ∀ z ∈ Q, 0 ≤ z.im) (hre : ∀ z ∈ Q, z.re ≠ 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (T : ℝ≥0) (D ε m : ℝ), 0 < T ∧ 0 < D ∧ 0 < ε ∧ 0 < m ∧ ∀ W : ℝ → ℝ, Continuous W →
      (∀ t ∈ Icc (0 : ℝ) T, |(0 : ℝ) - W t| ≤ ε) → ∀ z ∈ Q, Alive W z T ∧ (∀ t ∈ Icc (0 : ℝ) T, m ≤ ‖fwdMap W t z‖) ∧
        ‖fwdMap W T z - sg z * (D : ℂ)‖ ≤ θ * D := by
  obtain ⟨R', hR'⟩ := hQ.isBounded.exists_norm_le
  set R : ℝ := max R' 1 with hR
  have hR0 : 0 < R := lt_max_of_lt_right one_pos
  have hRb : ∀ z ∈ Q, ‖z‖ ≤ R := fun z hz => (hR' z hz).trans (le_max_left _ _)
  set T' : ℝ := R ^ 2 / θ with hT'
  have hT0 : 0 < T' := by positivity
  set T : ℝ≥0 := ⟨T', hT0.le⟩ with hT
  have hTT : (T : ℝ) = T' := rfl
  set D : ℝ := 2 * √T' with hD
  have hD0 : 0 < D := by positivity
  have hDD : D ^ 2 = 4 * T' := by rw [hD, mul_pow, Real.sq_sqrt hT0.le]; norm_num
  obtain ⟨c, hc, hcl⟩ := (hQ.prod (isCompact_Icc (a := (0 : ℝ)) (b := T'))).exists_forall_le' (a := 0)
    (f := fun x : ℂ × ℝ => ‖x.1 ^ 2 + 4 * (x.2 : ℂ)‖) (by fun_prop)
    fun x hx => norm_pos_iff.2 (slitPlane_ne_zero (mem_slit (hre _ hx.1) hx.2.1))
  set δ : ℝ := √c / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hlow : ∀ z ∈ Q, ∀ t ∈ Icc (0 : ℝ) T', 4 * δ ≤ ‖fl z t‖ := by
    intro z hz t ht
    have h1 : c ≤ ‖fl z t‖ ^ 2 := by rw [← norm_pow, fl_sq]; exact hcl (z, t) ⟨hz, ht⟩
    rw [hδ, mul_div_cancel₀ _ (by norm_num)]
    exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, h1⟩
  set E : ℝ := Real.exp (2 / δ ^ 2 * T') with hE
  have hE0 : 0 < E := Real.exp_pos _
  set η : ℝ := min δ (θ * D / 2) with hη
  have hη0 : 0 < η := lt_min hδ0 (by positivity)
  set ε : ℝ := min δ (η / (E + 1)) with hε
  have hε0 : 0 < ε := lt_min hδ0 (by positivity)
  have hce : cmpErr δ T' 0 ε ≤ η := by
    have h1 : ε * (E + 1) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    unfold cmpErr
    rw [← hE]; linarith
  have hηδ : η ≤ δ := min_le_left _ _
  refine ⟨T, D, ε, 3 * δ, hT0, hD0, hε0, by positivity, fun W hW hWε z hz => ?_⟩
  obtain ⟨v, hv, hvd⟩ := transfer (U := fun _ => 0) continuous_const hW (hi z hz) (sol_fl (hre z hz) T') hT0.le hδ0
    (hlow z hz) hWε (min_le_left _ _) (by linarith)
  have hval : ∀ t ∈ Icc (0 : ℝ) T', fwdMap W t z = v t := fun t ht =>
    InteractingSLE.fwdMap_eq_of_isForwardSol hW hv ht
  refine ⟨⟨v, hv⟩, fun t ht => ?_, ?_⟩
  · rw [hval t ht]
    have h1 := hvd t ht
    have h2 := hlow z hz t ht
    have h3 := norm_sub_norm_le (fl z t) (v t)
    linarith
  · show ‖fwdMap W T' z - _‖ ≤ _
    rw [hval T' ⟨hT0.le, le_rfl⟩]
    have h1 := hvd T' ⟨hT0.le, le_rfl⟩
    have h2 := fl_far z hT0
    have h3 : ‖z‖ ^ 2 / D ≤ θ * D / 2 := by
      rw [div_le_iff₀ hD0]
      have h4 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hRb z hz) 2
      have h5 : θ * T' = R ^ 2 := by rw [hT']; field_simp
      nlinarith
    have h4 : η ≤ θ * D / 2 := min_le_right _ _
    have h5 : v T' - sg z * (D : ℂ) = (fl z T' - sg z * (D : ℂ)) - (fl z T' - v T') := by ring
    rw [h5]
    refine (norm_sub_le _ _).trans ?_
    linarith

end IGBlueprint.Lib.N11_2FinUp
