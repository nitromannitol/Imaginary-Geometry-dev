import IGBlueprint.Lib.N65_1FinKoe

/-!
# Node 65.1: the windows which avoid two rays

`kb A β z = Az/(1+βz+z²)` for `0 < A`, `|β| < 2`: the chart of the unit disk onto the plane without the two real rays `bad A β`. The windows
`Vb A β n` are the images of the disks of radius `rn n`; they exhaust the plane without the rays. `exists_rays`: every interval around `0` is the
free interval of such a chart.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N65_1Fin

open IGBlueprint IGBlueprint.Lib

/-- The chart of the plane without two rays. -/
def kb (A β : ℝ) (z : ℂ) : ℂ := A*z/(1+β*z+z^2)

/-- The two rays. -/
def bad (A β : ℝ) : Set ℂ := {z | z.im = 0 ∧ z.re ≠ 0 ∧ |A/z.re - β| ≤ 2}

/-- The real points between the rays are free. -/
theorem exists_rays {x y : ℝ} (hx : x < 0) (hy : 0 < y) : ∃ A β : ℝ, 0 < A ∧ |β| < 2 ∧ ∀ z : ℂ, z ∈ bad A β ↔ z.im = 0 ∧ (z.re ≤ x ∨ y ≤ z.re) := by
  have hd : 0 < y - x := by linarith
  refine ⟨4*(-x)*y/(y-x), 2*(-x-y)/(y-x), by have : 0 < -x := by linarith
                                             positivity, ?_, fun z => ?_⟩
  · rw [abs_div, abs_of_pos hd, div_lt_iff₀ hd, abs_lt]; constructor <;> linarith
  · refine and_congr_right fun _ => ?_
    set u := z.re
    constructor
    · rintro ⟨h0, h1⟩
      have e : 4*(-x)*y/(y-x)/u - 2*(-x-y)/(y-x) = 2*(2*(-x)*y - (-x-y)*u)/((y-x)*u) := by field_simp; ring
      rw [e, abs_div, div_le_iff₀ (abs_pos.2 (mul_ne_zero hd.ne' h0)), ← sq_le_sq₀ (abs_nonneg _) (by positivity), mul_pow, sq_abs, sq_abs] at h1
      by_contra hn
      push Not at hn
      nlinarith [mul_pos (sub_pos.2 hn.1) (sub_pos.2 hn.2), mul_pos (neg_pos.2 hx) hy, mul_pos (mul_pos (neg_pos.2 hx) hy) (mul_pos (sub_pos.2 hn.1) (sub_pos.2 hn.2))]
    · intro h
      have h0 : u ≠ 0 := by rintro e; rw [e] at h; rcases h with h | h <;> linarith
      refine ⟨h0, ?_⟩
      have e : 4*(-x)*y/(y-x)/u - 2*(-x-y)/(y-x) = 2*(2*(-x)*y - (-x-y)*u)/((y-x)*u) := by field_simp; ring
      rw [e, abs_div, div_le_iff₀ (abs_pos.2 (mul_ne_zero hd.ne' h0)), ← sq_le_sq₀ (abs_nonneg _) (by positivity), mul_pow, sq_abs, sq_abs]
      have h2 : 0 ≤ (u - x)*(u - y) := by
        rcases h with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
        · exact mul_nonneg (by linarith) (by linarith)
      nlinarith [mul_nonneg (mul_pos (neg_pos.2 hx) hy).le h2]

section Kb

variable {A β : ℝ} (hA : 0 < A) (hβ : |β| < 2)
include hβ

theorem kb_den {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 1 + (β:ℂ)*z + z^2 ≠ 0 := fun h => by
  have hb := abs_lt.1 hβ
  have hz' : z.re*z.re + z.im*z.im < 1 := by
    rw [mem_ball_zero_iff] at hz
    rw [← normSq_apply, normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pow_two, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, one_im, mul_im, zero_re, zero_im, add_zero, zero_add] at h1 h2
  by_cases h3 : z.im = 0
  · rw [h3] at h1; nlinarith [sq_nonneg (z.re + β/2)]
  · have h4 : β + 2*z.re = 0 := by
      have : z.im*(β + 2*z.re) = 0 := by linear_combination h2
      exact (mul_eq_zero.1 this).resolve_left h3
    have h5 : β = -2*z.re := by linarith
    rw [h5] at h1; nlinarith

theorem kb_diff : DifferentiableOn ℂ (kb A β) (ball 0 1) := fun z hz => by
  unfold kb
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (differentiableAt_id.const_mul _).div (((differentiableAt_const _).add (differentiableAt_id.const_mul _)).add (differentiableAt_id.pow 2)) (kb_den hβ hz)

include hA in
theorem kb_inj : InjOn (kb A β) (ball 0 1) := by
  intro z hz w hw h
  unfold kb at h
  have h4 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [div_eq_div_iff (kb_den hβ hz) (kb_den hβ hw)] at h
  have h1 : (z - w)*(1 - z*w) = 0 := by
    have h2 : z*(1+β*w+w^2) = w*(1+β*z+z^2) := mul_left_cancel₀ h4 (by linear_combination h)
    linear_combination h2
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact sub_eq_zero.1 h2
  · exfalso
    rw [mem_ball_zero_iff] at hz hw
    have h3 : ‖z*w‖ = 1 := by rw [show z*w = 1 by linear_combination -h2]; simp
    rw [norm_mul] at h3
    nlinarith [norm_nonneg z, norm_nonneg w]

omit hβ in
theorem kb_conj (z : ℂ) : kb A β (conj z) = conj (kb A β z) := by
  unfold kb
  simp only [map_div₀, map_mul, map_pow, map_add, map_one, conj_ofReal]

omit hβ in
theorem kb_real (x : ℝ) : (kb A β x).im = 0 := by
  have : kb A β x = ((A*x/(1+β*x+x^2) : ℝ) : ℂ) := by unfold kb; push_cast; ring
  rw [this, ofReal_im]

include hA in
theorem kb_up {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) (h : 0 < z.im) : 0 < (kb A β z).im := by
  have a1 := kb_den hβ hz
  have h5 : 0 < normSq (1+β*z+z^2) := normSq_pos.2 a1
  have e1 : kb A β z = ((A/normSq (1+β*z+z^2) : ℝ) : ℂ) * (z*conj (1+β*z+z^2)) := by
    have h2 : (normSq (1+β*z+z^2) : ℂ) = (1+β*z+z^2)*conj (1+β*z+z^2) := (Complex.mul_conj _).symm
    have h3 : conj (1+β*z+z^2) ≠ 0 := (map_ne_zero _).2 a1
    unfold kb
    push_cast
    rw [h2, div_mul_eq_mul_div, ← mul_assoc, mul_div_mul_right _ _ h3]
  have e2 : (z*conj (1+β*z+z^2)).im = z.im*(1 - normSq z) := by
    rw [normSq_apply]
    simp only [map_add, map_one, map_mul, conj_ofReal, pow_two, mul_im, add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, one_im, conj_re, conj_im, zero_add, add_zero]
    ring
  rw [e1, im_ofReal_mul, e2]
  have h4 : normSq z < 1 := by
    rw [mem_ball_zero_iff] at hz
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have : 0 < 1 - normSq z := by linarith
  positivity

omit hβ in
include hA in
theorem kb_surj_aux {ζ z z' : ℂ} (h0 : ζ ≠ 0) (hb : ζ ∉ bad A β) (h1 : z*z' = 1) (h2 : z + z' = A/ζ - β) (hle : ‖z‖ ≤ 1) :
    z ∈ ball (0:ℂ) 1 ∧ kb A β z = ζ := by
  have hA' : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hz0 : z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have h3 : ‖z‖ < 1 := by
    refine lt_of_le_of_ne hle fun he => hb ?_
    have h4 : z' = conj z := by
      have h5 : z * conj z = 1 := by rw [Complex.mul_conj, normSq_eq_norm_sq, he]; simp
      exact mul_left_cancel₀ hz0 (h1.trans h5.symm)
    have h5 : ((2*z.re + β : ℝ) : ℂ) = A/ζ := by
      rw [h4, Complex.add_conj] at h2
      push_cast at h2 ⊢
      linear_combination h2
    have h6 : (2*z.re + β : ℝ) ≠ 0 := fun e => by
      rw [e, ofReal_zero] at h5
      exact div_ne_zero hA' h0 h5.symm
    have h7 : ζ = ((A/(2*z.re + β) : ℝ) : ℂ) := by
      have h6' : ((2*z.re + β : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h6
      rw [ofReal_div, eq_div_iff h6', h5, mul_div_cancel₀ _ h0]
    have h8 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hle
    refine ⟨by rw [h7, ofReal_im], by rw [h7, ofReal_re]; exact div_ne_zero hA.ne' h6, ?_⟩
    rw [h7, ofReal_re, div_div_cancel₀ hA.ne', add_sub_cancel_right, abs_mul, abs_two]
    linarith
  have h4 : z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.2 h3
  refine ⟨h4, ?_⟩
  have h5 : 1+β*z+z^2 = z*(A/ζ) := by linear_combination z*h2 - h1
  unfold kb
  rw [h5]
  field_simp

omit hβ in
include hA in
theorem kb_surj {ζ : ℂ} (hb : ζ ∉ bad A β) : ∃ z ∈ ball (0:ℂ) 1, kb A β z = ζ := by
  by_cases h0 : ζ = 0
  · exact ⟨0, mem_ball_self one_pos, by rw [h0]; simp [kb]⟩
  set m : ℂ := A/ζ - β
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (m^2 - 4) (n := 2) two_pos
  have h1 : (m+r)/2*((m-r)/2) = 1 := by linear_combination -hr/4
  have h2 : (m+r)/2 + (m-r)/2 = m := by ring
  rcases le_total ‖(m+r)/2‖ 1 with h | h
  · exact ⟨_, kb_surj_aux hA h0 hb h1 h2 h⟩
  · refine ⟨_, kb_surj_aux hA h0 hb (by rw [mul_comm]; exact h1) (by rw [add_comm]; exact h2) ?_⟩
    have h3 : ‖(m+r)/2‖*‖(m-r)/2‖ = 1 := by rw [← norm_mul, h1]; simp
    nlinarith [norm_nonneg ((m-r)/2)]

include hA in
theorem kb_off {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : kb A β z ∉ bad A β := by
  rintro ⟨h1, h0, h2⟩
  have h3 : z.im = 0 := by
    rcases lt_trichotomy z.im 0 with h | h | h
    · have h4 := kb_up hA hβ (z := conj z) (by rw [mem_ball_zero_iff] at hz ⊢; rwa [RCLike.norm_conj]) (by rw [conj_im]; linarith)
      rw [kb_conj, conj_im, h1] at h4; simp at h4
    · exact h
    · exact absurd h1 (kb_up hA hβ hz h).ne'
  have h4 : z = ((z.re : ℝ) : ℂ) := Complex.ext rfl (by rw [h3, ofReal_im])
  have h5 : kb A β z = ((A*z.re/(1+β*z.re+z.re^2) : ℝ) : ℂ) := by rw [h4]; unfold kb; push_cast; simp
  rw [h5, ofReal_re] at h0 h2
  have hx : z.re ≠ 0 := fun e => h0 (by rw [e]; simp)
  have hd : 1+β*z.re+z.re^2 ≠ 0 := fun e => h0 (by rw [e]; simp)
  have e : A/(A*z.re/(1+β*z.re+z.re^2)) - β = (1 + z.re^2)/z.re := by field_simp; ring
  have h6 : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)
  have h7 := abs_pos.2 hx
  rw [e, abs_div, div_le_iff₀ h7, abs_of_pos (by positivity : (0:ℝ) < 1 + z.re^2), ← sq_abs] at h2
  nlinarith [sq_nonneg (1 - |z.re|), mul_pos (sub_pos.2 h6) (sub_pos.2 h6)]

end Kb

/-! ### The windows -/

/-- The chart of the window `n`. -/
def Lb (A β : ℝ) (n : ℕ) (z : ℂ) : ℂ := kb A β (rn n*z)

/-- The window `n`. -/
def Vb (A β : ℝ) (n : ℕ) : Set ℂ := kb A β '' ball 0 (rn n)

section Win

variable {A β : ℝ} (hA : 0 < A) (hβ : |β| < 2)
include hA hβ

theorem Lb_sym (n : ℕ) : ∃ θ, N63_6Fin.Sym (Lb A β n) θ := by
  have h0 := rn_mem n
  refine N63_6Fin.to_sym ⟨one_pos, ?_, ?_, fun x _ => ?_, fun z hz h => ?_, by simp [Lb, kb]⟩
  · exact (kb_diff hβ).comp (differentiableOn_id.const_mul _) fun z hz => rn_sub n (rn_ball n hz)
  · intro z hz w hw h
    exact mul_left_cancel₀ (by exact_mod_cast h0.1.ne') (kb_inj hA hβ (rn_sub n (rn_ball n hz)) (rn_sub n (rn_ball n hw)) h)
  · have := kb_real (A := A) (β := β) (rn n*x)
    push_cast at this; exact this
  · refine kb_up hA hβ (rn_sub n (rn_ball n hz)) ?_
    rw [im_ofReal_mul]; exact mul_pos h0.1 h

omit hA hβ in
theorem Lb_image (n : ℕ) : Lb A β n '' ball 0 1 = Vb A β n := by
  have h0 := rn_mem n
  ext ζ
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨_, rn_ball n hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z/rn n, ?_, ?_⟩
    · rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos h0.1, div_lt_one h0.1]; exact hz
    · unfold Lb; congr 1
      have : (rn n:ℂ) ≠ 0 := by exact_mod_cast h0.1.ne'
      field_simp

theorem Vb_open (n : ℕ) : IsOpen (Vb A β n) :=
  QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball ((kb_diff hβ).mono (rn_sub n)) ((kb_inj hA hβ).mono (rn_sub n))

/-- The closure of a window is compact and avoids the rays. -/
theorem Vb_closure (n : ℕ) : IsCompact (closure (Vb A β n)) ∧ ∀ z ∈ closure (Vb A β n), z ∉ bad A β := by
  have h1 : IsCompact (kb A β '' closedBall 0 (rn n)) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((kb_diff hβ).continuousOn.mono (closedBall_subset_ball (rn_mem n).2))
  have h2 : closure (Vb A β n) ⊆ kb A β '' closedBall 0 (rn n) := closure_minimal (image_mono ball_subset_closedBall) h1.isClosed
  refine ⟨h1.of_isClosed_subset isClosed_closure h2, fun z hz => ?_⟩
  obtain ⟨u, hu, rfl⟩ := h2 hz
  exact kb_off hA hβ (closedBall_subset_ball (rn_mem n).2 hu)

omit hβ in
theorem kb_ball {ζ : ℂ} (hb : ζ ∉ bad A β) : ∃ n, ∃ u ∈ ball (0:ℂ) (rn n), kb A β u = ζ := by
  obtain ⟨u, hu, rfl⟩ := kb_surj hA hb
  rw [mem_ball_zero_iff] at hu
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hu)
  refine ⟨n, u, mem_ball_zero_iff.2 ?_, rfl⟩
  have : 1/((n:ℝ)+2) ≤ 1/((n:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  unfold rn; linarith

/-- **The windows exhaust the plane without the rays.** -/
theorem Vb_covers {S : Set ℂ} (hS : IsCompact S) (h : ∀ z ∈ S, z ∉ bad A β) : ∃ n, S ⊆ Vb A β n := by
  refine hS.elim_directed_cover (Vb A β) (Vb_open hA hβ) (fun z hz => ?_) (Monotone.directed_le fun n m hnm => image_mono (ball_subset_ball (rn_mono hnm)))
  obtain ⟨n, u, hu, e⟩ := kb_ball hA (h z hz)
  exact mem_iUnion.2 ⟨n, u, hu, e⟩

/-- **The rest of the half-plane** is connected and reaches infinity. -/
theorem Vb_rest (n : ℕ) : IsPreconnected (QuantumZipper.H \ Vb A β n) := by
  have h0 := rn_mem n
  have e : QuantumZipper.H \ Vb A β n = (fun p : ℝ × ℝ => kb A β (p.1*exp (p.2*I))) '' (Ico (rn n) 1 ×ˢ Ioo 0 π) := by
    ext ζ
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : 0 < ζ.im := h1
      obtain ⟨u, hu, rfl⟩ := kb_surj hA (ζ := ζ) (fun h : ζ ∈ bad A β => h1'.ne' h.1)
      have h3 : 0 < u.im := by
        rcases lt_trichotomy u.im 0 with h | h | h
        · have h4 := kb_up hA hβ (z := conj u) (by rw [mem_ball_zero_iff] at hu ⊢; rwa [RCLike.norm_conj]) (by rw [conj_im]; linarith)
          rw [kb_conj, conj_im] at h4; linarith
        · have h4 : u = ((u.re : ℝ) : ℂ) := Complex.ext rfl (by rw [h, ofReal_im])
          rw [h4, kb_real] at h1'; exact absurd h1' (lt_irrefl _)
        · exact h
      have hu0 : u ≠ 0 := fun h => by rw [h] at h3; simp at h3
      refine ⟨(‖u‖, arg u), ⟨⟨not_lt.1 fun h => h2 ⟨u, mem_ball_zero_iff.2 h, rfl⟩, mem_ball_zero_iff.1 hu⟩, ?_, ?_⟩, ?_⟩
      · exact (Complex.arg_nonneg_iff.2 h3.le).lt_of_ne fun h => h3.ne' (Complex.arg_eq_zero_iff.1 h.symm).2
      · exact Complex.arg_lt_pi_iff.2 (Or.inr h3.ne')
      · show kb A β _ = _
        rw [Complex.norm_mul_exp_arg_mul_I]
    · rintro ⟨⟨r, t⟩, ⟨⟨hr, hr1⟩, ht, ht'⟩, rfl⟩
      have hr0 : 0 < r := h0.1.trans_le hr
      have hn : ‖(r:ℂ)*exp (t*I)‖ = r := by rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      have hb : (r:ℂ)*exp (t*I) ∈ ball (0:ℂ) 1 := by rw [mem_ball_zero_iff, hn]; exact hr1
      refine ⟨kb_up hA hβ hb ?_, ?_⟩
      · rw [im_ofReal_mul, exp_ofReal_mul_I_im]; exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi ht ht')
      · rintro ⟨u, hu, h1⟩
        have h2 := kb_inj hA hβ (rn_sub n hu) hb h1
        rw [h2, mem_ball_zero_iff, hn] at hu
        exact absurd hr (not_le.2 hu)
  rw [e]
  refine ((isPreconnected_Ico).prod isPreconnected_Ioo).image _ ?_
  refine (kb_diff hβ).continuousOn.comp (by fun_prop) ?_
  rintro ⟨r, t⟩ ⟨⟨hr, hr1⟩, -⟩
  have hr0 : 0 < r := h0.1.trans_le hr
  rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1

omit hA hβ in
theorem Vb_zero (n : ℕ) : (0:ℂ) ∈ Vb A β n := ⟨0, mem_ball_self (rn_mem n).1, by simp [kb]⟩

end Win

end IGBlueprint.Lib.N65_1Fin
