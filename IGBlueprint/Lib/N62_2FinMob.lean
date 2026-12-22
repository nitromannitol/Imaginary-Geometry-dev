import IGBlueprint.Lib.N27_1Q13Hit

/-!
# Node 62.2: the automorphism of the half-plane which carries the model trial

`mob q y t w = q + y * (w + t) / (1 - t * w)` sends `i` to `q + y * i` and `0` to the real point `q + y * t`. Its divided difference is
`y * (1 + t ^ 2) / ((1 - t * u) * (1 - t * v))`, so `-arg (1 - t * u) - arg (1 - t * v)` is a continuous argument of it (`dd_arg`), and
`mob_arg` compares the directions to a real point before and after the map.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N62_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (argOf_arg argOf_inv' argOf_diff)

def den (t : ℝ) (w : ℂ) : ℂ := 1 - t * w

/-- The automorphism of the half-plane. -/
def mob (q y t : ℝ) (w : ℂ) : ℂ := q + y * ((w + t) / den t w)

variable {q y t : ℝ}

theorem den_re (t : ℝ) (w : ℂ) : (den t w).re = 1 - t * w.re := by simp [den]
theorem den_im (t : ℝ) (w : ℂ) : (den t w).im = -(t * w.im) := by simp [den]

theorem den_slit {w : ℂ} (hw : w ∈ H) : den t w ∈ Complex.slitPlane := by
  have hw : 0 < w.im := hw
  rcases eq_or_ne t 0 with rfl | ht
  · left; rw [den_re]; norm_num
  · right; rw [den_im]; exact neg_ne_zero.2 (mul_ne_zero ht hw.ne')

theorem den_real {x : ℝ} : den t (x : ℂ) = ((1 - t * x : ℝ) : ℂ) := by unfold den; push_cast; ring

theorem den_cont (t : ℝ) : Continuous (den t) := by unfold den; fun_prop

theorem den_ne {w : ℂ} (hw : w ∈ H) : den t w ≠ 0 := Complex.slitPlane_ne_zero (den_slit hw)

theorem mob_sub (q y t : ℝ) {u v : ℂ} (hu : den t u ≠ 0) (hv : den t v ≠ 0) :
    mob q y t u - mob q y t v = ((y * (1 + t ^ 2) : ℝ) : ℂ) * (u - v) * ((den t u)⁻¹ * (den t v)⁻¹) := by
  unfold mob
  push_cast
  field_simp
  unfold den
  ring

theorem mob_deriv (q y t : ℝ) {u : ℂ} (hu : den t u ≠ 0) :
    HasDerivAt (mob q y t) (((y * (1 + t ^ 2) : ℝ) : ℂ) * ((den t u)⁻¹ * (den t u)⁻¹)) u := by
  have h1 : HasDerivAt (den t) (-(t : ℂ)) u :=
    (((hasDerivAt_id u).const_mul (t : ℂ)).const_sub 1).congr_deriv (by rw [mul_one])
  have h2 := ((((hasDerivAt_id u).add_const (t : ℂ)).div h1 hu).const_mul (y : ℂ)).const_add (q : ℂ)
  refine h2.congr_deriv ?_
  push_cast
  field_simp
  simp only [id_eq]
  unfold den
  ring

theorem mob_I (q y t : ℝ) : mob q y t Complex.I = q + y * Complex.I := by
  have h : den t Complex.I ≠ 0 := den_ne (show 0 < Complex.I.im by simp)
  have e : Complex.I + t = Complex.I * den t Complex.I := by
    unfold den
    have := Complex.I_mul_I
    linear_combination (t : ℂ) * this
  unfold mob
  rw [e, mul_div_cancel_right₀ _ h]

theorem mob_real (q y t x : ℝ) : mob q y t (x : ℂ) = ((q + y * ((x + t) / (1 - t * x)) : ℝ) : ℂ) := by
  unfold mob; rw [den_real]; push_cast; ring

theorem mob_im (hy : 0 < y) {w : ℂ} (hw : w ∈ H) : mob q y t w ∈ H := by
  have hd := den_ne (t := t) hw
  have hw : 0 < w.im := hw
  have h1 : (mob q y t w).im = y * ((1 + t ^ 2) * w.im / Complex.normSq (den t w)) := by
    unfold mob
    rw [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.div_im, den_re, den_im]
    simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re, add_zero]
    ring
  show 0 < (mob q y t w).im
  rw [h1]
  have := Complex.normSq_pos.2 hd
  positivity

theorem mob_diff (q y t : ℝ) : DifferentiableOn ℂ (mob q y t) H := fun _ hu =>
  (mob_deriv q y t (den_ne hu)).differentiableAt.differentiableWithinAt

theorem mob_inj (hy : 0 < y) : InjOn (mob q y t) H := fun u hu v hv h => by
  have h1 := mob_sub q y t (den_ne hu) (den_ne hv)
  rw [h, sub_self] at h1
  have h2 : ((y * (1 + t ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have h3 := mul_ne_zero (inv_ne_zero (den_ne (t := t) hu)) (inv_ne_zero (den_ne (t := t) hv))
  exact sub_eq_zero.1 (((mul_eq_zero.1 ((mul_eq_zero.1 h1.symm).resolve_right h3)).resolve_left h2))

theorem argOf_turns {a : ℝ} {w : ℂ} (h : ArgOf a w) (n : ℤ) : ArgOf (a + n * (2 * π)) w := by
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  unfold cis
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-n, by push_cast; ring⟩

/-- The argument of the slope. -/
def turnA (t : ℝ) (n : ℤ) (u v : ℂ) : ℝ := -(den t u).arg + -(den t v).arg + n * (2 * π)

theorem turnA_slope (hy : 0 < y) (n : ℤ) {u v : ℂ} (hu : den t u ≠ 0) (hv : den t v ≠ 0) :
    ArgOf (turnA t n u v) (((y * (1 + t ^ 2) : ℝ) : ℂ) * ((den t u)⁻¹ * (den t v)⁻¹)) :=
  argOf_turns (N27_1Q13.argOf_pos_mul (by positivity) (N27_2.arg_mul (argOf_inv' (argOf_arg hu)) (argOf_inv' (argOf_arg hv)))) n

theorem turnA_cont (t : ℝ) (n : ℤ) : ContinuousOn (Function.uncurry (turnA t n)) (H ×ˢ H) := by
  have h : ContinuousOn (fun w => (den t w).arg) H := fun w hw =>
    ((Complex.continuousAt_arg (den_slit hw)).comp (den_cont t).continuousAt).continuousWithinAt
  exact (((h.comp continuousOn_fst fun p hp => hp.1).neg).add ((h.comp continuousOn_snd fun p hp => hp.2).neg)).add continuousOn_const

/-- The lift of the argument of the derivative. -/
def turn (t : ℝ) (n : ℤ) (u : ℂ) : ℝ := turnA t n u u

theorem turn_lift (q : ℝ) (hy : 0 < y) (t : ℝ) (n : ℤ) : Lift H (mob q y t) (turn t n) :=
  ⟨ContinuousOn.comp (g := Function.uncurry (turnA t n)) (f := fun u : ℂ => (u, u)) (turnA_cont t n) (by fun_prop) fun u hu => ⟨hu, hu⟩, fun u hu => by
    rw [(mob_deriv q y t (den_ne hu)).deriv]; exact turnA_slope hy n (den_ne hu) (den_ne hu)⟩

/-- On the real line near zero the lift is `n` full turns. -/
theorem turn_tendsto (n : ℤ) {x : ℝ} (hx : 0 < 1 - t * x) : Tendsto (turn t n) (𝓝[H] (x : ℂ)) (𝓝 (n * (2 * π))) := by
  have h0 : (den t (x : ℂ)).arg = 0 := by rw [den_real]; exact Complex.arg_ofReal_of_nonneg hx.le
  have h1 : Tendsto (fun w => (den t w).arg) (𝓝[H] (x : ℂ)) (𝓝 0) := by
    rw [← h0]
    refine ((Complex.continuousAt_arg ?_).comp (den_cont t).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    left; rw [den_re, Complex.ofReal_re]; exact hx
  have h2 := (h1.neg.add h1.neg).add_const ((n : ℝ) * (2 * π))
  rw [show -(0 : ℝ) + -0 + n * (2 * π) = n * (2 * π) by ring] at h2
  exact h2

/-- The map seen from the seed. -/
def mobI (q y t : ℝ) (u : ℂ) : ℂ := mob q y t (u + Complex.I) - (q + y * Complex.I)

theorem dd_arg (q : ℝ) (hy : 0 < y) (t : ℝ) (n : ℤ) {u v : ℂ} (hu : u + Complex.I ∈ H) (hv : v + Complex.I ∈ H) :
    ArgOf (turnA t n (u + Complex.I) (v + Complex.I)) (N4_2.dd (mobI q y t) u v) := by
  have h1 := turnA_slope hy n (den_ne (t := t) hu) (den_ne (t := t) hv)
  unfold N4_2.dd
  split_ifs with h
  · subst h
    have h2 : HasDerivAt (mobI q y t) (((y * (1 + t ^ 2) : ℝ) : ℂ) * ((den t (u + Complex.I))⁻¹ * (den t (u + Complex.I))⁻¹)) u := by
      have := (HasDerivAt.comp u (mob_deriv q y t (den_ne hu)) ((hasDerivAt_id u).add_const Complex.I)).sub_const (q + y * Complex.I)
      rw [mul_one] at this
      exact this
    rw [h2.deriv]; exact h1
  · have h2 : (mobI q y t u - mobI q y t v) / (u - v) =
        ((y * (1 + t ^ 2) : ℝ) : ℂ) * ((den t (u + Complex.I))⁻¹ * (den t (v + Complex.I))⁻¹) := by
      have h3 := mob_sub q y t (den_ne (t := t) hu) (den_ne (t := t) hv)
      have e : mobI q y t u - mobI q y t v = mob q y t (u + Complex.I) - mob q y t (v + Complex.I) := by unfold mobI; ring
      rw [e, h3, div_eq_iff (sub_ne_zero.2 h)]
      ring
    rw [h2]; exact h1

/-- **The direction to a real point after the map.** -/
theorem mob_arg (q : ℝ) (hy : 0 < y) {x : ℝ} (hx : 0 < 1 - t * x) (n : ℤ) {p : ℂ} (hp : p ∈ H) :
    ((x : ℂ) - p).arg + turnA t n p x = (mob q y t x - mob q y t p).arg + n * (2 * π) := by
  have hpd := den_ne (t := t) hp
  have hm := mob_im (q := q) (t := t) hy hp
  have hxd : den t (x : ℂ) ≠ 0 := by rw [den_real]; exact Complex.ofReal_ne_zero.2 hx.ne'
  have hp : 0 < p.im := hp
  have hm : 0 < (mob q y t p).im := hm
  have h0 : (den t (x : ℂ)).arg = 0 := by rw [den_real]; exact Complex.arg_ofReal_of_nonneg hx.le
  have i1 : ((x : ℂ) - p).im < 0 := by simpa using hp
  have i2 : (mob q y t x - mob q y t p).im < 0 := by
    rw [mob_real, Complex.sub_im, Complex.ofReal_im]; linarith
  have a1 := Complex.arg_neg_iff.2 i1
  have a2 := Complex.arg_neg_iff.2 i2
  have b1 := Complex.neg_pi_lt_arg ((x : ℂ) - p)
  have b2 := Complex.neg_pi_lt_arg (mob q y t x - mob q y t p)
  have b3 := Complex.neg_pi_lt_arg (den t p)
  have b4 := Complex.arg_le_pi (den t p)
  have b5 : (den t p).arg ≠ π := (Complex.mem_slitPlane_iff_arg.1 (den_slit (t := t) hp)).1
  have b4 := lt_of_le_of_ne b4 b5
  -- both sides are arguments of the same number
  have h1 : ArgOf (((x : ℂ) - p).arg + turnA t 0 x p) (mob q y t x - mob q y t p) := by
    rw [mob_sub q y t hxd hpd]
    have h2 := N27_2.arg_mul (argOf_arg (show (x : ℂ) - p ≠ 0 from fun h => by rw [h] at i1; simp at i1))
      (turnA_slope (y := y) hy 0 hxd hpd)
    convert h2 using 1
    ring
  obtain ⟨m, hm'⟩ : ∃ m : ℤ, ((x : ℂ) - p).arg + turnA t 0 x p = (mob q y t x - mob q y t p).arg + m * (2 * π) := by
    have h3 := argOf_arg h1.1
    have h4 := h1.2.symm.trans h3.2
    have h5 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1.1)) h4
    unfold cis at h5
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
    refine ⟨m, ?_⟩
    have h6 : (((((x : ℂ) - p).arg + turnA t 0 x p : ℝ) : ℂ)) * Complex.I =
      (((mob q y t x - mob q y t p).arg + m * (2 * π) : ℝ) : ℂ) * Complex.I := by rw [hm]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h6
  have hm0 : m = 0 := by
    simp only [turnA, h0, Int.cast_zero, zero_mul, add_zero, neg_zero, zero_add] at hm'
    have hpi := Real.pi_pos
    have key : -(1 : ℝ) < m ∧ (m : ℝ) < 1 := by
      rcases lt_trichotomy t 0 with ht | ht | ht
      · have : 0 < (den t p).arg ∨ (den t p).arg = 0 := by
          have : 0 ≤ (den t p).arg := Complex.arg_nonneg_iff.2 (by rw [den_im]; nlinarith)
          exact this.lt_or_eq.imp id Eq.symm
        have h7 : 0 ≤ (den t p).arg := by rcases this with h | h <;> linarith
        constructor <;> nlinarith
      · have h7 : (den t p).arg = 0 := by rw [ht]; simp [den]
        rw [h7] at hm'
        constructor <;> nlinarith
      · have h7 : (den t p).arg < 0 := Complex.arg_neg_iff.2 (by rw [den_im]; nlinarith)
        constructor <;> nlinarith
    have k1 : (-1 : ℤ) < m := by exact_mod_cast key.1
    have k2 : m < 1 := by exact_mod_cast key.2
    omega
  rw [hm0] at hm'
  simp only [turnA, Int.cast_zero, zero_mul, add_zero] at hm' ⊢
  linarith

end IGBlueprint.Lib.N62_2Fin
