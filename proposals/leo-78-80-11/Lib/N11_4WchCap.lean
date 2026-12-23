import IGBlueprint.Lib.N14_1FinTrcFwdShf
import IGBlueprint.Lib.N5_2P

/-!
# Node 11.4, `WallChange`: the cuts which shrink to a segment

`emb T a b` is the embedding of the closed half plane which takes `∞` to `0` and the interval `[-1, 1]` to an arc from the real point `a < 0`
(the image of `1`) to the real point `b > 0` (the image of `-1`). In the coordinate `w = -1/z` the arc is the upper half of an ellipse over
`[-1/b, -1/a]` whose height goes to `0` with `T`. So a closed set which meets the real line only at `0` is off the arc for small `T`
(`emb_off`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N11_4Wch
open IGBlueprint
open IGBlueprint.Lib.N14_1FinTrcFwd
open IGBlueprint.Lib.N9_3Fin (Cht)
open QuantumZipper (H)

/-- The map `z ↦ r z + m`. -/
def aff (r m : ℝ) : SphereMap := translate (m : ℂ) ∘ dilation r

theorem aff_pt (r m : ℝ) (z : ℂ) : aff r m (pt z) = pt (r * z + m) := rfl
theorem aff_pole (r m : ℝ) : aff r m pole = pole := rfl

theorem aff_cht {r : ℝ} (hr : 0 < r) (m : ℝ) : Cht (aff r m) where
  cont := ((IGBlueprint.Lib.N5_2.continuous_translate _).comp (N17_2Rev.continuous_dilation hr)).continuousOn
  inj := by
    intro p _ q _ e
    induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => rfl
      | coe w => exact absurd e.symm (OnePoint.coe_ne_infty _)
    | coe z =>
      induction q using OnePoint.rec with
      | infty => exact absurd e (OnePoint.coe_ne_infty _)
      | coe w =>
        have h1 : (r : ℂ) * z + m = r * w + m := OnePoint.coe_injective e
        have h2 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        exact congrArg pt (mul_left_cancel₀ h2 (add_right_cancel h1))
  up := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨r * z + m, ?_, rfl⟩
    show 0 < ((r : ℂ) * z + m).im
    have : 0 < z.im := hz
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    positivity
  diff := by
    have : localCoord (aff r m) = fun z => (r : ℂ) * z + m := rfl
    rw [this]; fun_prop

theorem exchange_real {x : ℝ} (hx : x ≠ 0) : exchange (realPt x) = realPt (-x⁻¹) := by
  have h1 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  show dilation (-1) (if (x : ℂ) = 0 then pole else pt (x : ℂ)⁻¹) = _
  rw [ite_eq_right h1]
  show pt (((-1 : ℝ) : ℂ) * (x : ℂ)⁻¹) = pt _
  congr 1; push_cast; ring

/-- The image of a point of the cut under the shift is near the real line. -/
theorem Sh_low {T x : ℝ} (hT : 0 ≤ T) (hx : |x| ≤ 1) : |(Sh T x).re| ≤ Real.cosh T ∧ 0 ≤ (Sh T x).im ∧ (Sh T x).im ≤ Real.sinh T := by
  have hm := R_mem (z := (x : ℂ)) (by simp)
  have h1 := R_unit hx
  obtain ⟨g1, g2⟩ := grow hT hm
  rw [h1, mul_one] at g2
  have hE := Real.exp_pos T
  set w : ℂ := Real.exp T * R x with hw
  have hre : |w.re| ≤ Real.exp T := g2 ▸ Complex.abs_re_le_norm w
  have him : w.im ≤ Real.exp T := g2 ▸ Complex.im_le_norm w
  have e1 : (J w).im = w.im * (1 - (Real.exp T ^ 2)⁻¹) / 2 := by rw [J_im, g2]
  have e2 : (J w).re = w.re * (1 + (Real.exp T ^ 2)⁻¹) / 2 := by
    unfold J
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by simp, Complex.div_ofReal_re, Complex.add_re, Complex.inv_re, Complex.normSq_eq_norm_sq, g2]
    ring
  have h3 : (Real.exp T ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_exp hT))
  have h4 : 0 < (Real.exp T ^ 2)⁻¹ := by positivity
  have e3 : Real.exp T * (Real.exp T ^ 2)⁻¹ = Real.exp (-T) := by rw [Real.exp_neg]; field_simp
  refine ⟨?_, J_up g1, ?_⟩
  · show |(J w).re| ≤ _
    rw [e2, Real.cosh_eq, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 + (Real.exp T ^ 2)⁻¹), abs_two, ← e3]
    have := mul_le_mul_of_nonneg_right hre (by linarith : 0 ≤ 1 + (Real.exp T ^ 2)⁻¹)
    linarith
  · show (J w).im ≤ _
    rw [e1, Real.sinh_eq, ← e3]
    have := mul_le_mul_of_nonneg_right him (by linarith : 0 ≤ 1 - (Real.exp T ^ 2)⁻¹)
    linarith

theorem R_ge {x : ℝ} (hx : 1 ≤ x) : ∃ y : ℝ, 1 ≤ y ∧ R x = y := by
  have h0 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hs := Real.sqrt_nonneg (x ^ 2 - 1)
  have hq := Real.sq_sqrt h0
  set s := √(x ^ 2 - 1)
  have hy : 1 ≤ x + s := by linarith
  refine ⟨x + s, hy, ?_⟩
  have hE : ((x + s : ℝ) : ℂ) ∈ Ex := ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hy, by simp⟩
  rw [← R_J hE]
  congr 1
  unfold J
  have h1 : (x + s) * (x - s) = 1 := by nlinarith
  have h2 : (x + s)⁻¹ = x - s := inv_eq_of_mul_eq_one_right h1
  rw [← Complex.ofReal_inv, h2]; push_cast; ring

theorem J_neg (w : ℂ) : J (-w) = -J w := by unfold J; rw [inv_neg]; ring

/-- The shift on the real line: it goes outwards from `cosh T`. -/
theorem Sh_ge {T x : ℝ} (hT : 0 ≤ T) (hx : 1 ≤ x) : ∃ y : ℝ, Real.cosh T ≤ y ∧ Sh T x = y ∧ Sh T (-x : ℝ) = (-y : ℝ) := by
  obtain ⟨r, hr, e⟩ := R_ge hx
  have hE := Real.exp_pos T
  have h1 := Real.one_le_exp hT
  have hr0 : 0 < r := by linarith
  have e' : R ((-x : ℝ) : ℂ) = ((-r : ℝ) : ℂ) := by
    have hm : ((-r : ℝ) : ℂ) ∈ Ex := ⟨by rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr0]; exact hr, by simp⟩
    rw [← R_J hm]
    congr 1
    rw [Complex.ofReal_neg, Complex.ofReal_neg, J_neg, ← e, J_R]
  have key : ∀ v : ℝ, J (Real.exp T * (v : ℂ)) = (((Real.exp T * v + (Real.exp T * v)⁻¹) / 2 : ℝ) : ℂ) := fun v => by unfold J; push_cast; ring
  refine ⟨(Real.exp T * r + (Real.exp T * r)⁻¹) / 2, ?_, ?_, ?_⟩
  · rw [Real.cosh_eq, Real.exp_neg]
    have hge : Real.exp T ≤ Real.exp T * r := le_mul_of_one_le_right hE.le hr
    set a := Real.exp T
    set b := a * r
    have hb : 0 < b := by positivity
    have h2 : 0 ≤ (b - a) * (a * b - 1) := mul_nonneg (by linarith) (by nlinarith)
    have h3 : b + b⁻¹ - (a + a⁻¹) = (b - a) * (a * b - 1) / (a * b) := by field_simp; ring
    have h4 : 0 ≤ b + b⁻¹ - (a + a⁻¹) := h3 ▸ div_nonneg h2 (by positivity)
    linarith
  · unfold Sh; rw [e, key]
  · unfold Sh; rw [e', key]; congr 1; rw [mul_neg, inv_neg]; ring

/-- **The embedding.** -/
def emb (T a b : ℝ) : SphereMap := exchange ∘ aff ((b⁻¹ - a⁻¹) / 2 / Real.cosh T) ((-a⁻¹ - b⁻¹) / 2) ∘ shS T

variable {T a b : ℝ}

theorem emb_cht (hT : 0 < T) (ha : a < 0) (hb : 0 < b) : Cht (emb T a b) := by
  have h1 := inv_lt_zero.2 ha
  have h2 := inv_pos.2 hb
  exact N9_3Fin.cht_exchange.comp ((aff_cht (div_pos (by linarith) (Real.cosh_pos T)) _).comp (shS_cht hT))

theorem emb_pole : emb T a b pole = pt 0 := by
  show exchange pole = _
  exact N17_2Ends.exchange_pole

/-- The points beyond the cut go to the real points between `a` and `0`, and between `0` and `b`. -/
theorem emb_real (hT : 0 < T) (ha : a < 0) (hb : 0 < b) {x : ℝ} (hx : 1 ≤ x) :
    (∃ p ∈ Ico a 0, emb T a b (realPt x) = realPt p) ∧ ∃ p ∈ Ioc 0 b, emb T a b (realPt (-x)) = realPt p := by
  obtain ⟨y, hy, e1, e2⟩ := Sh_ge hT.le hx
  have h1 := inv_lt_zero.2 ha
  have h2 := inv_pos.2 hb
  have hc := Real.cosh_pos T
  set r := (b⁻¹ - a⁻¹) / 2 with hr
  have hr0 : 0 < r := by linarith
  have hry : r ≤ r / Real.cosh T * y := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; exact mul_le_mul_of_nonneg_left hy hr0.le
  have k1 : emb T a b (realPt x) = exchange (realPt (r / Real.cosh T * y + (-a⁻¹ - b⁻¹) / 2)) := by
    show exchange (aff (r / Real.cosh T) ((-a⁻¹ - b⁻¹) / 2) (pt (Sh T x))) = _
    rw [e1, aff_pt]; congr 2; push_cast; ring
  have k2 : emb T a b (realPt (-x)) = exchange (realPt (r / Real.cosh T * (-y) + (-a⁻¹ - b⁻¹) / 2)) := by
    show exchange (aff (r / Real.cosh T) ((-a⁻¹ - b⁻¹) / 2) (pt (Sh T (-x : ℝ)))) = _
    rw [e2, aff_pt]; congr 2; push_cast; ring
  have m1 : -a⁻¹ ≤ r / Real.cosh T * y + (-a⁻¹ - b⁻¹) / 2 := by linarith
  have m2 : r / Real.cosh T * (-y) + (-a⁻¹ - b⁻¹) / 2 ≤ -b⁻¹ := by linarith
  refine ⟨⟨_, ⟨?_, ?_⟩, k1.trans (exchange_real (by linarith))⟩, _, ⟨?_, ?_⟩, k2.trans (exchange_real (by linarith))⟩
  · have h3 := inv_anti₀ (by linarith : 0 < -a⁻¹) m1
    rw [inv_neg, inv_inv] at h3; linarith
  · exact neg_lt_zero.2 (inv_pos.2 (by linarith))
  · exact neg_pos.2 (inv_lt_zero.2 (by linarith))
  · set v := r / Real.cosh T * (-y) + (-a⁻¹ - b⁻¹) / 2
    have h3 := inv_anti₀ h2 (by linarith : b⁻¹ ≤ -v)
    rwa [inv_neg, inv_inv] at h3

theorem Sh_one : Sh T ((1 : ℝ) : ℂ) = Real.cosh T := by
  have h1 : R ((1 : ℝ) : ℂ) = 1 := by
    have hm : (1 : ℂ) ∈ Ex := ⟨by simp, by simp⟩
    have := R_J hm
    rwa [show J 1 = ((1 : ℝ) : ℂ) by unfold J; norm_num] at this
  unfold Sh
  rw [h1, mul_one]
  unfold J
  rw [Real.cosh_eq, Real.exp_neg]; push_cast; ring

theorem emb_ends (hT : 0 < T) (ha : a < 0) (hb : 0 < b) : emb T a b (realPt 1) = realPt a ∧ emb T a b (realPt (-1)) = realPt b := by
  have h1 := inv_lt_zero.2 ha
  have h2 := inv_pos.2 hb
  have hc : Real.cosh T ≠ 0 := (Real.cosh_pos T).ne'
  have e2 : Sh T ((-1 : ℝ) : ℂ) = ((-Real.cosh T : ℝ) : ℂ) := by
    obtain ⟨y, -, e1, e2⟩ := Sh_ge hT.le (le_refl (1 : ℝ))
    rw [Sh_one] at e1
    rw [e2, ← Complex.ofReal_injective e1]
  constructor
  · have : emb T a b (realPt 1) = exchange (realPt (-a⁻¹)) := by
      show exchange (aff _ _ (pt (Sh T (1 : ℝ)))) = _
      rw [Sh_one, aff_pt, ← Complex.ofReal_mul, div_mul_cancel₀ _ hc]; congr 2; push_cast; ring
    rw [this, exchange_real (by linarith), inv_neg, inv_inv, neg_neg]
  · have : emb T a b (realPt (-1)) = exchange (realPt (-b⁻¹)) := by
      show exchange (aff _ _ (pt (Sh T (-1 : ℝ)))) = _
      rw [e2, aff_pt, ← Complex.ofReal_mul, mul_neg, div_mul_cancel₀ _ hc]; congr 2; push_cast; ring
    rw [this, exchange_real (by linarith), inv_neg, inv_inv, neg_neg]

theorem emb_cut (hT : 0 < T) (ha : a < 0) (hb : 0 < b) {x : ℝ} (hx : |x| < 1) : emb T a b (realPt x) ∈ half := by
  have h1 := inv_lt_zero.2 ha
  have h2 := inv_pos.2 hb
  exact N9_3Fin.cht_exchange.up ((aff_cht (div_pos (by linarith) (Real.cosh_pos T)) _).up ⟨_, Sh_cut hT hx, rfl⟩)

/-- **The cuts leave every closed set which meets the line only at `0`.** -/
theorem emb_off (ha : a < 0) (hb : 0 < b) {C : Set Sph} (hC : IsClosed C) (h0 : ∀ x : ℝ, realPt x ∈ C → x = 0) (hp : pole ∉ C) :
    ∃ δ > 0, ∀ T, 0 < T → T < δ → ∀ x : ℝ, |x| ≤ 1 → emb T a b (realPt x) ∉ C := by
  have h1 := inv_lt_zero.2 ha
  have h2 := inv_pos.2 hb
  set r := (b⁻¹ - a⁻¹) / 2 with hr
  set m := (-a⁻¹ - b⁻¹) / 2 with hm
  have hr0 : 0 < r := by linarith
  set K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc (-b⁻¹) (-a⁻¹) with hK
  have cK : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  set D : Set ℂ := {z | exchange (pt z) ∈ C} with hD
  have cD : IsClosed D := hC.preimage (N17_2Rev.continuous_exchange.comp OnePoint.continuous_coe)
  have hd : Disjoint K D := disjoint_left.2 (by
    rintro _ ⟨x, -, rfl⟩ h3
    by_cases hx : x = 0
    · refine hp ?_
      have : exchange (pt ((x : ℝ) : ℂ)) ∈ C := h3
      rwa [hx, Complex.ofReal_zero, N7_1C.exchange_zero] at this
    · have h4 : exchange (realPt x) ∈ C := h3
      rw [exchange_real hx] at h4
      exact hx (inv_eq_zero.1 (neg_eq_zero.1 (h0 _ h4))))
  obtain ⟨η, hη, h3⟩ := hd.exists_thickenings cK cD
  refine ⟨η / (2 * r), div_pos hη (by linarith), fun T hT hTδ x hx hmem => ?_⟩
  obtain ⟨s1, s2, s3⟩ := Sh_low hT.le hx
  have hc := Real.cosh_pos T
  set z : ℂ := (r / Real.cosh T : ℝ) * Sh T x + (m : ℝ) with hz
  have hzD : z ∈ D := hmem
  have q0 : 0 < r / Real.cosh T := div_pos hr0 hc
  have zre : z.re = r / Real.cosh T * (Sh T x).re + m := by
    rw [hz, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  have zim : z.im = r / Real.cosh T * (Sh T x).im := by
    rw [hz, Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
  have b1 : |r / Real.cosh T * (Sh T x).re| ≤ r := by
    rw [abs_mul, abs_of_pos q0, div_mul_eq_mul_div, div_le_iff₀ hc]
    exact mul_le_mul_of_nonneg_left s1 hr0.le
  have hzK : ((z.re : ℝ) : ℂ) ∈ K := by
    have := abs_le.1 b1
    exact ⟨_, ⟨by rw [zre]; linarith [this.1], by rw [zre]; linarith [this.2]⟩, rfl⟩
  have b2 : r / Real.cosh T * (Sh T x).im < η := by
    have t1 : Real.sinh T ≤ 2 * T * Real.cosh T := by
      have t2 := Real.add_one_le_exp (-(2 * T))
      have t3 : Real.exp T * Real.exp (-(2 * T)) = Real.exp (-T) := by rw [← Real.exp_add]; congr 1; ring
      have t4 := mul_le_mul_of_nonneg_left t2 (Real.exp_pos T).le
      have t5 := mul_pos hT (Real.exp_pos (-T))
      rw [t3] at t4
      rw [Real.sinh_eq, Real.cosh_eq]; linarith
    rw [lt_div_iff₀ (by linarith)] at hTδ
    calc r / Real.cosh T * (Sh T x).im ≤ r / Real.cosh T * (2 * T * Real.cosh T) := mul_le_mul_of_nonneg_left (s3.trans t1) q0.le
      _ = T * (2 * r) := by field_simp
      _ < η := hTδ
  have b3 : dist z ((z.re : ℝ) : ℂ) < η := by
    have : z - ((z.re : ℝ) : ℂ) = ((z.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
    rw [dist_eq_norm, this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, zim, abs_of_nonneg (mul_nonneg q0.le s2)]
    exact b2
  exact disjoint_left.1 h3 (mem_thickening_iff.2 ⟨_, hzK, b3⟩) (self_subset_thickening hη _ hzD)

end IGBlueprint.Lib.N11_4Wch
