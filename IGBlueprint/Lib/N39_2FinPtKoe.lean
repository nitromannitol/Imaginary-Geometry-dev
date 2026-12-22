import IGBlueprint.Lib.N21_2FinKoebe

/-!
# Conformal radii of univalent images of the disc

For `F` univalent on the disc and `b` in the disc the number `‖F' b‖ (1 - ‖b‖²)` is comparable to the distance from `F b`
to the omitted values (`crad_le`, `le_crad`). `growth`: a point where `F` takes a value of size `‖F' 0‖ / 5` is not near `0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function
open scoped ComplexConjugate

namespace IGBlueprint.Lib.N39_2Fin
open IGBlueprint IGBlueprint.Lib

/-- The automorphism of the disc with `0 ↦ b`. -/
def mo (b z : ℂ) : ℂ := (z + b) / (1 + conj b * z)

theorem mo_den {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) : 1 + conj b * z ≠ 0 := by
  intro h
  have h1 : ‖conj b * z‖ = 1 := by
    rw [show conj b * z = -1 by linear_combination h, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_conj] at h1
  nlinarith [norm_nonneg b, norm_nonneg z]

theorem mo_zero (b : ℂ) : mo b 0 = b := by simp [mo]

theorem mo_mem {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) : ‖mo b z‖ < 1 := by
  have h0 := norm_pos_iff.2 (mo_den hb hz)
  rw [mo, norm_div, div_lt_one h0]
  refine lt_of_pow_lt_pow_left₀ 2 h0.le ?_
  have hb2 : Complex.normSq b < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg b]
  have hz2 : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im] at *
  nlinarith

theorem hasDerivAt_mo {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) :
    HasDerivAt (mo b) ((1 - conj b * b) / (1 + conj b * z) ^ 2) z := by
  have h1 : HasDerivAt (fun z : ℂ => z + b) 1 z := (hasDerivAt_id z).add_const b
  have h2 : HasDerivAt (fun z : ℂ => 1 + conj b * z) (conj b) z := by
    simpa using ((hasDerivAt_id z).const_mul (conj b)).const_add 1
  convert! h1.fun_div h2 (mo_den hb hz) using 1
  ring

theorem mo_neg {b z : ℂ} (hb : ‖b‖ < 1) (hz : ‖z‖ < 1) : mo (-b) (mo b z) = z := by
  have h1 := mo_den hb hz
  have h2 := mo_den (b := -b) (by rwa [norm_neg]) (mo_mem hb hz)
  have h3 : (1 : ℂ) - conj b * b ≠ 0 := by
    have := mo_den (b := -b) (z := b) (by rwa [norm_neg]) hb
    simpa [sub_eq_add_neg] using this
  unfold mo at h2 ⊢
  rw [div_eq_iff h2, map_neg]
  generalize conj b = c at *
  have h4 : (z + b) / (1 + c * z) * (1 + c * z) = z + b := div_mul_cancel₀ _ h1
  refine mul_right_cancel₀ h1 ?_
  linear_combination h4 + z * c * h4

theorem conj_mul_self (b : ℂ) : conj b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem mo_injOn {b : ℂ} (hb : ‖b‖ < 1) : InjOn (mo b) (ball 0 1) := fun z hz w hw h => by
  rw [← mo_neg hb (mem_ball_zero_iff.1 hz), h, mo_neg hb (mem_ball_zero_iff.1 hw)]

/-- **An omitted value bounds the conformal radius.** -/
theorem crad_le {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) (hi : InjOn F (ball 0 1)) {b v : ℂ}
    (hb : ‖b‖ < 1) (hv : v ∉ F '' ball 0 1) : ‖deriv F b‖ * (1 - ‖b‖ ^ 2) ≤ 4 * ‖F b - v‖ := by
  have hm : MapsTo (mo b) (ball 0 1) (ball 0 1) := fun z hz => mem_ball_zero_iff.2 (mo_mem hb (mem_ball_zero_iff.1 hz))
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have h1 := N21_2Fin.omit_bound (f := F ∘ mo b) (a := 0) (v := v) one_pos
    (hd.comp (fun z hz => (hasDerivAt_mo hb (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt) hm)
    (hi.comp (mo_injOn hb) hm) (fun ⟨z, hz, h⟩ => hv ⟨mo b z, hm hz, h⟩)
  have h2 : HasDerivAt F (deriv F b) (mo b 0) := by
    rw [mo_zero]
    exact (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hb))).hasDerivAt
  have h3 := (h2.comp 0 (hasDerivAt_mo hb h0)).deriv
  have hb2 : 0 ≤ 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  rw [h3, mul_zero, add_zero, one_pow, div_one, conj_mul_self, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg hb2, Function.comp_apply, mo_zero, div_one] at h1
  exact h1

/-- **A disc in the image bounds the conformal radius from below.** -/
theorem le_crad {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) (hi : InjOn F (ball 0 1)) {w : ℂ} {R : ℝ}
    (hw : ‖w‖ < 1) (hR : 0 < R) (hb : ball (F w) R ⊆ F '' ball 0 1) : R ≤ ‖deriv F w‖ * (1 - ‖w‖ ^ 2) := by
  have hwD : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw
  let k := invFunOn F (ball 0 1)
  have hk : DifferentiableOn ℂ k (F '' ball 0 1) := 
    SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball hd hi fun z hz => hi.leftInvOn_invFunOn hz
  have hkw : k (F w) = w := hi.leftInvOn_invFunOn hwD
  have hkm : ∀ v ∈ F '' ball 0 1, k v ∈ ball (0 : ℂ) 1 := fun v hv => invFunOn_mem hv
  have hn : ‖-w‖ < 1 := by rwa [norm_neg]
  have hF' : deriv F w ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi hwD
  have hkd : HasDerivAt k (deriv F w)⁻¹ (F w) := by
    have h1 : HasDerivAt k (deriv k (F w)) (F w) :=
      (hk.differentiableAt (mem_of_superset (ball_mem_nhds _ hR) hb)).hasDerivAt
    have h2 : HasDerivAt F (deriv F w) w := (hd.differentiableAt (isOpen_ball.mem_nhds hwD)).hasDerivAt
    have h3 : HasDerivAt (k ∘ F) 1 w := by
      refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hwD] with z hz using hi.leftInvOn_invFunOn hz
    have h4 := (h1.comp w h2).unique h3
    rwa [eq_inv_of_mul_eq_one_left h4] at h1
  have h1 := Complex.norm_deriv_le_div_of_mapsTo_ball (f := mo (-w) ∘ k) (c := F w) (R₁ := R) (R₂ := 1)
    (fun v hv => ((hasDerivAt_mo hn (mem_ball_zero_iff.1 (hkm v (hb hv)))).differentiableAt.comp_differentiableWithinAt v
      ((hk v (hb hv)).mono hb)))
    (fun v hv => by
      have h : (mo (-w) ∘ k) (F w) = 0 := by
        simp only [Function.comp_apply, hkw, mo, add_neg_cancel, zero_div]
      rw [h]
      exact mem_closedBall_zero_iff.2 (mo_mem hn (mem_ball_zero_iff.1 (hkm v (hb hv)))).le) hR
  have h2 : HasDerivAt (mo (-w)) (1 / (1 - conj w * w)) (k (F w)) := by
    rw [hkw]
    convert! hasDerivAt_mo hn hw using 1
    have h3 := mo_den hn hw
    simp only [map_neg] at h3 ⊢
    have h4 : (1 : ℂ) - conj w * w ≠ 0 := by simpa [sub_eq_add_neg] using h3
    rw [show (1 : ℂ) - -conj w * -w = 1 - conj w * w by ring, show (1 : ℂ) + -conj w * w = 1 - conj w * w by ring,
      div_eq_div_iff h4 (pow_ne_zero 2 h4)]
    ring
  have hb2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [(h2.comp (F w) hkd).deriv, conj_mul_self, norm_mul, norm_div, norm_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_of_nonneg hb2.le, norm_inv, one_div, ← mul_inv, one_div,
    inv_le_inv₀ (mul_pos hb2 (norm_pos_iff.2 hF')) hR] at h1
  linarith

theorem exp_small : (Real.exp (4.64 * (4 / 29)) - 1) / 4.64 < 1 / 5 := by
  have h1 : Real.exp 0.04 ≤ 1 / (1 - 0.04) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h2 : Real.exp (4.64 * (4 / 29)) = Real.exp 0.04 ^ 16 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp 0.04 ^ 16 ≤ (1 / (1 - 0.04)) ^ 16 := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
  rw [h2]
  have h4 : ((1 : ℝ) / (1 - 0.04)) ^ 16 < 1.928 := by norm_num
  rw [div_lt_iff₀ (by norm_num)]
  linarith

/-- **Growth.** -/
theorem growth {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1)) (hi : InjOn F (ball 0 1)) (h0 : F 0 = 0) {w : ℂ}
    (hw : ‖w‖ ≤ 4 / 29) : ‖F w‖ < 1 / 5 * ‖deriv F 0‖ := by
  have hF' : 0 < ‖deriv F 0‖ := norm_pos_iff.2
    (QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hi (mem_ball_self one_pos))
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * w‖ ≤ 4 / 29 := fun t ht => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.1, ht.2, norm_nonneg w]
  have hinD : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ ball (0 : ℂ) 1 := fun t ht =>
    mem_ball_zero_iff.2 ((hin t ht).trans_lt (by norm_num))
  have hl : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) * w) w t := fun t => by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
  have hd' := hd.deriv isOpen_ball
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => F (t * w)) (deriv F (t * w) * w) t := fun t ht =>
    ((hd.differentiableAt (isOpen_ball.mem_nhds (hinD t ht))).hasDerivAt).comp t (hl t)
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => deriv F (t * w)) (deriv (deriv F) (t * w) * w) t := fun t ht =>
    HasDerivAt.comp (h₂ := deriv F) (h := fun t : ℝ => (t : ℂ) * w) t
      ((hd'.differentiableAt (isOpen_ball.mem_nhds (hinD t ht))).hasDerivAt) (hl t)
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv F (t * w)‖ ≤ ‖deriv F 0‖ * Real.exp (4.64 * ‖w‖ * t) := by
    intro t ht
    have h4 := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t : ℝ => deriv F (t * w))
      (f' := fun t : ℝ => deriv (deriv F) (t * w) * w) (δ := ‖deriv F 0‖) (K := 4.64 * ‖w‖) (ε := 0) (a := 0) (b := 1)
      (fun t ht => (h2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h2 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp)
      (fun t ht => by
        have h5 := hin t (Ico_subset_Icc_self ht)
        have hsub : ball ((t : ℂ) * w) (25 / 29) ⊆ ball 0 1 := ball_subset_ball' (by
          rw [dist_zero_right]; linarith)
        have h6 := N21_2Fin.second_bound (by norm_num) (hd.mono hsub) (hi.mono hsub)
        rw [norm_mul, add_zero]
        norm_num at h6 ⊢
        nlinarith [norm_nonneg w]) t ht
    rwa [gronwallBound_ε0, sub_zero] at h4
  have h5 : ‖F w‖ ≤ ‖deriv F 0‖ * ((Real.exp (4.64 * (4 / 29)) - 1) / 4.64) := by
    let B : ℝ → ℝ := fun t => ‖deriv F 0‖ * ((Real.exp (4.64 * (4 / 29) * t) - 1) / 4.64)
    have h6 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t : ℝ => F (t * w))
      (f' := fun t : ℝ => deriv F (t * w) * w) (a := 0) (b := 1) (B := B)
      (B' := fun t => ‖deriv F 0‖ * (Real.exp (4.64 * (4 / 29) * t) * (4 / 29)))
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (h1 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [B, h0])
      (fun t => by
        have h7 : HasDerivAt (fun t : ℝ => 4.64 * (4 / 29) * t) (4.64 * (4 / 29)) t := by
          simpa using (hasDerivAt_id t).const_mul (4.64 * (4 / 29) : ℝ)
        convert! (((h7.exp).sub_const 1).div_const 4.64).const_mul ‖deriv F 0‖ using 1
        ring)
      (fun t ht => by
        have ht' := Ico_subset_Icc_self ht
        rw [norm_mul, ← mul_assoc]
        refine mul_le_mul ((h3 t ht').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))) hw
          (norm_nonneg _) (by positivity)
        have := mul_le_mul_of_nonneg_right hw ht'.1
        nlinarith) (right_mem_Icc.2 zero_le_one)
    simpa [B] using h6
  calc ‖F w‖ ≤ _ := h5
    _ < ‖deriv F 0‖ * (1 / 5) := mul_lt_mul_of_pos_left exp_small hF'
    _ = _ := mul_comm _ _

end IGBlueprint.Lib.N39_2Fin
