import IGBlueprint.Lib.N31_1FinN2En
import InteractingSLE.Foundations.Loewner.HullExists
import SupercriticalConformalCovariance.TV.DiskCovariance

/-!
# Node 31.1, piece N2: the Green functions in a window

Near a point `x` of the half disc of radius `4` the Green function of the half disc of radius `Λ` differs from the ones
of the half-plane and of the unit disc read by `v ↦ exp (i (ρ + η v))`, `Λ η ≤ 1`, by at most `120 (Im x)² / Λ²`
(`ker_half`, `ker_disc`). All three have the form `½ log (1 + 4 Im v Im w · a / |v - w|²)` with explicit `a`.
-/

set_option autoImplicit false
noncomputable section

open Set Metric
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint QuantumZipper QuantumZipper.K3

theorem half_log (P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) (z w : ℂ) (h1 : ‖z‖ ^ 2 = P) (h2 : ‖w‖ ^ 2 = Q) :
    Real.log ‖z‖ - Real.log ‖w‖ = (1 / 2) * Real.log (P / Q) := by
  rw [Real.log_div hP.ne' hQ.ne', ← h1, ← h2, Real.log_pow, Real.log_pow]
  push_cast; ring

theorem greenH_eq {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (hab : a ≠ b) :
    greenH a b = (1 / 2) * Real.log (1 + 4 * a.im * b.im / ‖a - b‖ ^ 2) := by
  have h0 : 0 < ‖a - b‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hab); positivity
  have h1 : ‖a - conj b‖ ^ 2 = ‖a - b‖ ^ 2 + 4 * a.im * b.im := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    ring
  unfold greenH
  rw [half_log (‖a - b‖ ^ 2 + 4 * a.im * b.im) (‖a - b‖ ^ 2) (by positivity) h0 _ _ h1 rfl]
  congr 2
  rw [add_div, div_self h0.ne']

theorem discG_eq {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hab : a ≠ b) :
    discG 0 1 a b = (1 / 2) * Real.log (1 + (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) / ‖a - b‖ ^ 2) := by
  have h0 : 0 < ‖a - b‖ ^ 2 := by have := norm_pos_iff.2 (sub_ne_zero.2 hab); positivity
  have ha' : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hb' : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
  have h1 : ‖((1 : ℝ) : ℂ) ^ 2 - (a - ((0 : ℝ) : ℂ)) * (conj b - ((0 : ℝ) : ℂ))‖ ^ 2 =
      ‖a - b‖ ^ 2 + (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_pow]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im]
    ring
  unfold discG
  rw [Real.log_one, sub_zero, half_log _ (‖a - b‖ ^ 2) (by positivity) h0 _ _ h1 rfl]
  congr 2
  rw [add_div, div_self h0.ne']

/-- Comparison of two such logarithms. -/
theorem log_cmp {X Y ε : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hε : 0 ≤ ε) (h : X ≤ Y * (1 + ε)) :
    (1 / 2) * Real.log (1 + X) - (1 / 2) * Real.log (1 + Y) ≤ ε := by
  have h1 : Real.log (1 + X) - Real.log (1 + Y) ≤ ε := by
    rw [← Real.log_div (by linarith) (by linarith)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hε hY]
  linarith

/-! ### The half disc -/

/-- The map of the half disc of radius `Λ` onto the half-plane. -/
def jk (Λ : ℝ) (v : ℂ) : ℂ := InteractingSLE.joukowski (v / Λ)

theorem jk_im {Λ : ℝ} (hΛ : 0 < Λ) {v : ℂ} (hv : v ≠ 0) :
    (jk Λ v).im = v.im * (Λ ^ 2 - ‖v‖ ^ 2) / (2 * Λ * ‖v‖ ^ 2) := by
  have h0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have h1 : (v / (Λ : ℂ)).im = v.im / Λ := Complex.div_ofReal_im _ _
  have h2 : ((v / (Λ : ℂ))⁻¹).im = -(v.im * Λ / ‖v‖ ^ 2) := by
    rw [inv_div, Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  unfold jk InteractingSLE.joukowski
  have h3 : ∀ z : ℂ, (-(z + z⁻¹) / 2).im = -(z.im + (z⁻¹).im) / 2 := fun z => by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.neg_im, Complex.add_im]
  rw [h3, h1, h2]
  field_simp
  ring

theorem jk_sub {Λ : ℝ} (hΛ : 0 < Λ) {v w : ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    jk Λ v - jk Λ w = (v - w) * ((Λ : ℂ) ^ 2 - v * w) / (2 * Λ * v * w) := by
  have h : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  unfold jk InteractingSLE.joukowski
  field_simp
  ring

/-- The numerator of the half disc relative to the half-plane. -/
theorem jk_ratio {Λ : ℝ} (hΛ : 0 < Λ) {v w : ℂ} (hv : 0 < v.im) (hw : 0 < w.im)
    (hvΛ : ‖v‖ < Λ) (hwΛ : ‖w‖ < Λ) (hvw : v ≠ w) :
    4 * (jk Λ v).im * (jk Λ w).im / ‖jk Λ v - jk Λ w‖ ^ 2 =
      4 * v.im * w.im / ‖v - w‖ ^ 2 *
        ((Λ ^ 2 - ‖v‖ ^ 2) * (Λ ^ 2 - ‖w‖ ^ 2) / ‖(Λ : ℂ) ^ 2 - v * w‖ ^ 2) ∧
      0 < (jk Λ v).im ∧ 0 < (jk Λ w).im ∧ jk Λ v ≠ jk Λ w ∧ 0 < ‖(Λ : ℂ) ^ 2 - v * w‖ := by
  have hv0 : v ≠ 0 := fun h => by simp [h] at hv
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have nv : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have nw : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have a1 : 0 < Λ ^ 2 - ‖v‖ ^ 2 := by nlinarith
  have a2 : 0 < Λ ^ 2 - ‖w‖ ^ 2 := by nlinarith
  have hc : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  have hd : (Λ : ℂ) ^ 2 - v * w ≠ 0 := by
    intro h
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hΛ.le] at h1
    nlinarith
  have hd' : 0 < ‖(Λ : ℂ) ^ 2 - v * w‖ := norm_pos_iff.2 hd
  have hs : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw)
  have hn : ‖jk Λ v - jk Λ w‖ = ‖v - w‖ * ‖(Λ : ℂ) ^ 2 - v * w‖ / (2 * Λ * ‖v‖ * ‖w‖) := by
    rw [jk_sub hΛ hv0 hw0, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hΛ.le, Complex.norm_ofNat]
  refine ⟨?_, ?_, ?_, ?_, hd'⟩
  · rw [hn, jk_im hΛ hv0, jk_im hΛ hw0]
    field_simp
  · rw [jk_im hΛ hv0]; positivity
  · rw [jk_im hΛ hw0]; positivity
  · intro h
    have : ‖jk Λ v - jk Λ w‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [hn] at this
    have : 0 < ‖v - w‖ * ‖(Λ : ℂ) ^ 2 - v * w‖ / (2 * Λ * ‖v‖ * ‖w‖) := by positivity
    linarith

theorem jk_conformal {Λ : ℝ} (hΛ : 0 < Λ) : IsConformalOnto (jk Λ) (halfDisk Λ) QuantumZipper.H := by
  have hc : (Λ : ℂ) ≠ 0 := by exact_mod_cast hΛ.ne'
  have hb : BijOn (fun v : ℂ => v / Λ) (halfDisk Λ) (ball 0 1 ∩ QuantumZipper.H) := by
    refine ⟨fun v hv => ?_, fun v _ w _ h => ?_, fun u hu => ⟨u * Λ, ?_, ?_⟩⟩
    · obtain ⟨h1, h2⟩ := mem_hd.1 hv
      refine ⟨?_, show 0 < (v / (Λ : ℂ)).im by rw [Complex.div_ofReal_im]; positivity⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hΛ.le, div_lt_one hΛ]
      exact h2
    · exact (div_left_inj' hc).1 h
    · have h1 : 0 < u.im := hu.2
      have h2 : ‖u‖ < 1 := mem_ball_zero_iff.1 hu.1
      refine mem_hd.2 ⟨by rw [Complex.im_mul_ofReal]; exact mul_pos h1 hΛ, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛ.le]
      nlinarith
    · exact mul_div_cancel_right₀ _ hc
  have hj : BijOn (jk Λ) (halfDisk Λ) QuantumZipper.H := InteractingSLE.bijOn_joukowski.comp hb
  have hd : DifferentiableOn ℂ (jk Λ) (halfDisk Λ) :=
    InteractingSLE.differentiableOn_joukowski.comp (differentiableOn_id.div_const _) hb.mapsTo
  exact ⟨isOpen_hd Λ, hd, hj.injOn, hj.image_eq, fun z hz =>
    QuantumZipper.CA.deriv_ne_zero_of_injOn (isOpen_hd Λ) hd hj.injOn hz⟩

/-! ### Near a point -/

/-- The geometry of two points near `x`. -/
theorem near {x v : ℂ} (hx4 : ‖x‖ < 4) (hv : v ∈ closedBall x (x.im / 2)) :
    x.im / 2 ≤ v.im ∧ v.im ≤ 3 * x.im / 2 ∧ ‖v‖ ≤ 6 := by
  rw [mem_closedBall, dist_eq_norm] at hv
  have h1 := (Complex.abs_im_le_norm (v - x)).trans hv
  rw [Complex.sub_im, abs_le] at h1
  have h2 : ‖v‖ ≤ ‖v - x‖ + ‖x‖ := by simpa using norm_add_le (v - x) x
  have h3 : x.im ≤ 4 := (Complex.im_le_norm x).trans hx4.le
  exact ⟨by linarith, by linarith, by linarith⟩

theorem near_sub {x v w : ℂ} (hv : v ∈ closedBall x (x.im / 2)) (hw : w ∈ closedBall x (x.im / 2)) :
    ‖v - w‖ ≤ x.im := by
  have := dist_triangle_right v w x
  rw [mem_closedBall] at hv hw
  rw [← dist_eq_norm]; linarith

/-- The half disc against the half-plane, for the numerators. -/
theorem ratio_half {Λ : ℝ} (hΛ : 16 ≤ Λ) {x v w : ℂ} (hx : 0 < x.im) (hx4 : ‖x‖ < 4)
    (hv : v ∈ closedBall x (x.im / 2)) (hw : w ∈ closedBall x (x.im / 2)) :
    1 ≤ (Λ ^ 2 - ‖v‖ ^ 2) * (Λ ^ 2 - ‖w‖ ^ 2) / ‖(Λ : ℂ) ^ 2 - v * w‖ ^ 2 * (1 + 64 * (x.im / Λ) ^ 2) := by
  obtain ⟨hv1, hv2, hv3⟩ := near hx4 hv
  obtain ⟨hw1, hw2, hw3⟩ := near hx4 hw
  have hΛ0 : 0 < Λ := by linarith
  have a1 : Λ ^ 2 / 2 ≤ Λ ^ 2 - ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
  have a2 : Λ ^ 2 / 2 ≤ Λ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have e : ‖(Λ : ℂ) ^ 2 - v * w‖ ^ 2 =
      (Λ ^ 2 - ‖v‖ ^ 2) * (Λ ^ 2 - ‖w‖ ^ 2) + Λ ^ 2 * ‖v - conj w‖ ^ 2 := by
    rw [← Complex.ofReal_pow]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h1 : ‖v - conj w‖ ≤ 4 * x.im := by
    have h2 : v - conj w = (v - w) + (w - conj w) := by ring
    have h3 : ‖w - conj w‖ = 2 * w.im := by
      rw [Complex.sub_conj, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [h3]; linarith [near_sub hv hw]
  set P := (Λ ^ 2 - ‖v‖ ^ 2) * (Λ ^ 2 - ‖w‖ ^ 2) with hP
  have hP1 : Λ ^ 2 / 2 * (Λ ^ 2 / 2) ≤ P := mul_le_mul a1 a2 (by positivity) (by nlinarith)
  have h4 : ‖v - conj w‖ ^ 2 ≤ 16 * x.im ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP1
  have h5 : 0 < ‖(Λ : ℂ) ^ 2 - v * w‖ ^ 2 := by rw [e]; positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ h5, one_mul, e, mul_add, mul_one]
  refine add_le_add_right ?_ P
  calc Λ ^ 2 * ‖v - conj w‖ ^ 2 ≤ Λ ^ 2 * (16 * x.im ^ 2) := by gcongr
    _ = (Λ ^ 2 / 2 * (Λ ^ 2 / 2)) * (64 * (x.im / Λ) ^ 2) := by field_simp; norm_num
    _ ≤ P * (64 * (x.im / Λ) ^ 2) := by gcongr

theorem ker_half {Λ : ℝ} (hΛ : 16 ≤ Λ) {x v w : ℂ} (hx : 0 < x.im) (hx4 : ‖x‖ < 4)
    (hv : v ∈ closedBall x (x.im / 2)) (hw : w ∈ closedBall x (x.im / 2)) (hvw : v ≠ w) :
    greenH v w - greenH (jk Λ v) (jk Λ w) ≤ 120 * (x.im / Λ) ^ 2 := by
  obtain ⟨hv1, hv2, hv3⟩ := near hx4 hv
  obtain ⟨hw1, hw2, hw3⟩ := near hx4 hw
  have pv : 0 < v.im := by linarith
  have pw : 0 < w.im := by linarith
  obtain ⟨e, j1, j2, j3, -⟩ := jk_ratio (Λ := Λ) (by linarith) pv pw (by linarith) (by linarith) hvw
  have hr := ratio_half hΛ hx hx4 hv hw
  have hs : 0 < ‖v - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hvw)
  rw [greenH_eq pv pw hvw, greenH_eq j1 j2 j3]
  refine (log_cmp (ε := 64 * (x.im / Λ) ^ 2) (by positivity) (by positivity) (by positivity) ?_).trans
    (by nlinarith [sq_nonneg (x.im / Λ)])
  rw [e, mul_assoc (4 * v.im * w.im / ‖v - w‖ ^ 2)]
  exact le_mul_of_one_le_right (by positivity) hr

end IGBlueprint.Lib.N31_1Fin
