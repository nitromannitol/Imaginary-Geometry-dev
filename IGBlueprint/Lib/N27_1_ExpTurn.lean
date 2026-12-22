import IGBlueprint.Lib.N27_1_NormPairs
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- The divided difference of the exponential at the origin. -/
def expQuot (d : ℂ) : ℂ := dslope Complex.exp 0 d

theorem expQuot_zero : expQuot 0 = 1 := by
  rw [expQuot, dslope_same, Complex.deriv_exp, Complex.exp_zero]

theorem expQuot_mul (d : ℂ) : d * expQuot d = Complex.exp d - 1 := by
  have h := sub_smul_dslope Complex.exp 0 d
  simpa [expQuot, smul_eq_mul] using h

theorem continuous_expQuot : Continuous expQuot := by
  refine continuous_iff_continuousAt.2 fun d => ?_
  by_cases hd : d = 0
  · rw [hd]
    exact continuousAt_dslope_same.2 Complex.differentiable_exp.differentiableAt
  · exact (continuousAt_dslope_of_ne hd).2 Complex.continuous_exp.continuousAt

theorem expQuot_mem_slitPlane {d : ℂ} (hd : |d.im| < π) : expQuot d ∈ slitPlane := by
  by_cases h0 : d = 0
  · rw [h0, expQuot_zero]
    exact Or.inl (by simp)
  rw [mem_slitPlane_iff]
  by_contra h
  rw [not_or, not_lt, not_not] at h
  obtain ⟨hre, him⟩ := h
  have hE : expQuot d = ((expQuot d).re : ℂ) := by
    refine Complex.ext (by simp) ?_
    simpa using him
  have h1 := expQuot_mul d
  rw [hE] at h1
  have h2 := congrArg Complex.im h1
  have h3 := congrArg Complex.re h1
  simp only [mul_im, mul_re, ofReal_re, ofReal_im, mul_zero, zero_add, sub_zero, sub_im,
    one_im, sub_re, one_re, Complex.exp_im, Complex.exp_re] at h2 h3
  obtain ⟨hl, hu⟩ := abs_lt.1 hd
  have hea := Real.exp_pos d.re
  rcases lt_trichotomy d.im 0 with hb | hb | hb
  · have h4 : Real.sin d.im < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hb hl
    nlinarith [mul_neg_of_pos_of_neg hea h4, mul_nonneg_of_nonpos_of_nonpos hre hb.le]
  · rw [hb] at h3
    simp only [Real.cos_zero, mul_one] at h3
    have ha : d.re ≠ 0 := fun ha => h0 (Complex.ext (by simpa using ha) (by simpa using hb))
    rcases lt_or_gt_of_ne ha with ha | ha
    · have h5 : Real.exp d.re < 1 := Real.exp_lt_one_iff.2 ha
      nlinarith [mul_nonneg_of_nonpos_of_nonpos hre ha.le]
    · have h5 : 1 < Real.exp d.re := Real.one_lt_exp_iff.2 ha
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hre ha.le]
  · have h4 : 0 < Real.sin d.im := Real.sin_pos_of_pos_of_lt_pi hb hu
    nlinarith [mul_pos hea h4, mul_nonpos_of_nonpos_of_nonneg hre hb.le]

theorem expTurn_eq (u v : ℂ) : expTurn u v = u.im + (expQuot (v - u)).arg := by
  unfold expTurn
  by_cases h : u = v
  · rw [if_pos h, h, sub_self, expQuot_zero, Complex.arg_one]
  · rw [if_neg h]
    have h1 : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    have h2 : expQuot (v - u) = (Complex.exp (v - u) - 1) / (v - u) := by
      rw [eq_div_iff h1, mul_comm]
      exact expQuot_mul _
    rw [h2]

theorem tendsto_expTurn {ι : Type*} {l : Filter ι} {a c : ι → ℂ} {u v : ℂ}
    (ha : Tendsto a l (𝓝 u)) (hc : Tendsto c l (𝓝 v)) (h : |v.im - u.im| < π) :
    Tendsto (fun i => expTurn (a i) (c i)) l (𝓝 (expTurn u v)) := by
  simp only [expTurn_eq]
  have h1 : expQuot (v - u) ∈ slitPlane := expQuot_mem_slitPlane (by simpa using h)
  refine ((Complex.continuous_im.tendsto u).comp ha).add ?_
  exact (Complex.continuousAt_arg h1).tendsto.comp
    ((continuous_expQuot.tendsto _).comp (hc.sub ha))

theorem expTurn_comm {u v : ℂ} (h : |v.im - u.im| < π) : expTurn u v = expTurn v u := by
  set S : Set ℂ := {d : ℂ | -π < d.im} ∩ {d : ℂ | d.im < π} with hS
  have hSpre : IsPreconnected S :=
    ((convex_halfSpace_im_gt (-π)).inter (convex_halfSpace_im_lt π)).isPreconnected
  set f : ℂ → ℝ := fun d => -d.im + (expQuot d).arg - (expQuot (-d)).arg with hf
  have hneg : ∀ d ∈ S, -d ∈ S := by
    intro d hd
    refine ⟨?_, ?_⟩
    · show -π < (-d).im
      rw [neg_im]
      exact neg_lt_neg hd.2
    · show (-d).im < π
      rw [neg_im]
      have := hd.1
      exact neg_lt.1 this
  have hsl : ∀ d ∈ S, expQuot d ∈ slitPlane := fun d hd =>
    expQuot_mem_slitPlane (abs_lt.2 ⟨hd.1, hd.2⟩)
  have hfc : ContinuousOn f S := by
    intro d hd
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun d => (expQuot d).arg) d :=
      (Complex.continuousAt_arg (hsl d hd)).comp continuous_expQuot.continuousAt
    have h3 : ContinuousAt (fun d => expQuot (-d)) d :=
      (continuous_expQuot.comp continuous_neg).continuousAt
    have h2 : ContinuousAt (fun d => (expQuot (-d)).arg) d :=
      (Complex.continuousAt_arg (hsl _ (hneg d hd))).comp (f := fun d => expQuot (-d)) h3
    exact (Complex.continuous_im.continuousAt.neg.add h1).sub h2
  have hturn : ∀ d ∈ S, ∃ n : ℤ, f d = n * (2*π) := by
    intro d hd
    have hE0 : expQuot d ≠ 0 := slitPlane_ne_zero (hsl d hd)
    have hE1 : expQuot (-d) ≠ 0 := slitPlane_ne_zero (hsl _ (hneg d hd))
    have hrel : expQuot (-d) = Complex.exp (-d) * expQuot d := by
      by_cases h0 : d = 0
      · rw [h0, neg_zero, Complex.exp_zero, one_mul]
      have h1 := expQuot_mul d
      have h2 := expQuot_mul (-d)
      have h3 : Complex.exp (-d) * Complex.exp d = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      apply mul_left_cancel₀ (neg_ne_zero.2 h0)
      rw [h2]
      linear_combination Complex.exp (-d) * h1 + h3
    have h4 := Complex.norm_mul_exp_arg_mul_I (expQuot (-d))
    have h5 := Complex.norm_mul_exp_arg_mul_I (expQuot d)
    have h6 : (‖expQuot (-d)‖ : ℂ) = Real.exp (-d.re) * ‖expQuot d‖ := by
      rw [hrel, norm_mul, Complex.norm_exp, neg_re, Complex.ofReal_mul]
    have h7 : Complex.exp (-d) =
        (Real.exp (-d.re) : ℂ) * Complex.exp (((-d.im : ℝ) : ℂ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      exact Complex.ext (by simp) (by simp)
    have h8 : Complex.exp ((((expQuot (-d)).arg : ℝ) : ℂ) * I) =
        Complex.exp (((-d.im + (expQuot d).arg : ℝ) : ℂ) * I) := by
      apply mul_left_cancel₀ (show (‖expQuot (-d)‖ : ℂ) ≠ 0 by
        exact_mod_cast norm_ne_zero_iff.2 hE1)
      rw [h4]
      conv_lhs => rw [hrel, h7, ← h5]
      rw [h6, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring
    have h9 : Complex.exp (((f d : ℝ) : ℂ) * I) = 1 := by
      have h10 : f d = (-d.im + (expQuot d).arg) - (expQuot (-d)).arg := by rw [hf]
      rw [h10, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h8,
        div_self (Complex.exp_ne_zero _)]
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h9
    refine ⟨n, ?_⟩
    have h11 := congrArg Complex.im hn
    simpa using h11
  have h0S : (0:ℂ) ∈ S := by
    refine ⟨?_, ?_⟩
    · show -π < (0:ℂ).im
      simpa using Real.pi_pos
    · show (0:ℂ).im < π
      simpa using Real.pi_pos
  have hvu : v - u ∈ S := by
    obtain ⟨h1, h2⟩ := abs_lt.1 h
    exact ⟨by show -π < (v-u).im; rwa [sub_im], by show (v-u).im < π; rwa [sub_im]⟩
  have h1 : f (v - u) = f 0 := Items.const_of_turns hSpre hfc hturn hvu h0S
  have h2 : f 0 = 0 := by simp [hf]
  rw [h2, hf] at h1
  simp only [neg_sub, sub_im] at h1
  rw [expTurn_eq, expTurn_eq]
  linarith

/-- The exponential difference quotient, in polar form. -/
theorem argOf_exp_sub {u v : ℂ} (h : u ≠ v) (hn : expQuot (v - u) ≠ 0) :
    ArgOf (expTurn u v) ((Complex.exp v - Complex.exp u) / (v - u)) := by
  have h1 : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  have h2 : (Complex.exp v - Complex.exp u) / (v - u) = Complex.exp u * expQuot (v - u) := by
    rw [div_eq_iff h1]
    have h3 := expQuot_mul (v - u)
    have h4 : Complex.exp u * Complex.exp (v - u) = Complex.exp v := by
      rw [← Complex.exp_add]
      congr 1
      ring
    linear_combination -Complex.exp u * h3 - h4
  refine ⟨by rw [h2]; exact mul_ne_zero (Complex.exp_ne_zero _) hn, ?_⟩
  rw [h2, norm_mul, Complex.norm_exp, Complex.ofReal_mul]
  have h5 := Complex.norm_mul_exp_arg_mul_I (expQuot (v - u))
  have h6 : Complex.exp u = (Real.exp u.re : ℂ) * Complex.exp ((u.im : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  show _ = _ * Complex.exp ((expTurn u v : ℂ) * I)
  rw [expTurn_eq, Complex.ofReal_add, add_mul, Complex.exp_add]
  conv_lhs => rw [h6, ← h5]
  ring

theorem argOf_mul {x y : ℝ} {a c : ℂ} (ha : ArgOf x a) (hc : ArgOf y c) :
    ArgOf (x + y) (a * c) := by
  refine ⟨mul_ne_zero ha.1 hc.1, ?_⟩
  show a * c = (‖a * c‖ : ℂ) * Complex.exp (((x + y : ℝ) : ℂ) * I)
  have h1 : a = (‖a‖ : ℂ) * Complex.exp ((x : ℂ) * I) := ha.2
  have h2 : c = (‖c‖ : ℂ) * Complex.exp ((y : ℂ) * I) := hc.2
  rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  conv_lhs => rw [h1, h2]
  ring

theorem argOf_neg_I : ArgOf (-(π/2)) (-I) := by
  refine ⟨neg_ne_zero.2 I_ne_zero, ?_⟩
  show -I = (‖-I‖ : ℂ) * Complex.exp (((-(π/2) : ℝ) : ℂ) * I)
  rw [norm_neg, Complex.norm_I, Complex.ofReal_one, one_mul, Complex.exp_mul_I]
  simp [Complex.cos_neg, Complex.sin_neg]

end IGBlueprint.Lib.N27_1.Q025
