import IGBlueprint.Geometry

/-!
# Node 72.8, `ChartRay`: the lift of the argument is measurable in the chart

`lift_meas`: for a family of charts of a ball with measurable values, the lift of the argument of the derivative with the principal value at the centre is measurable in the chart.
`argOf_turn`, `argOf_eq`: two arguments of a number differ by a multiple of `2π`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Wry

open IGBlueprint

theorem argOf_turn {x : ℝ} {z : ℂ} (h : ArgOf x z) (n : ℤ) : ArgOf (x + 2 * π * n) z := by
  refine ⟨h.1, h.2.trans (congrArg _ ?_)⟩
  unfold cis
  rw [show ((x + 2 * π * n : ℝ) : ℂ) * Complex.I = x * Complex.I + n * (2 * π * Complex.I) by push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem argOf_arg {z : ℂ} (h : z ≠ 0) : ArgOf z.arg z := ⟨h, (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem argOf_eq {x y : ℝ} {z : ℂ} (h : ArgOf x z) (h' : ArgOf y z) : ∃ n : ℤ, x = y + 2 * π * n := by
  have hz : (‖z‖ : ℂ) ≠ 0 := by simpa using h.1
  have h1 : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := mul_left_cancel₀ hz (h.2.symm.trans h'.2)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have h2 : ((x : ℝ) : ℂ) = ((y + 2 * π * n : ℝ) : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_)
    push_cast; ring
  exact_mod_cast h2

/-- A small difference of arguments is the principal value of the quotient. -/
theorem arg_quot {x y : ℝ} {z w : ℂ} (h : ArgOf x z) (h' : ArgOf y w) (hd : |y - x| < π) : (w / z).arg = y - x := by
  have hz : 0 < ‖z‖ := norm_pos_iff.2 h.1
  have hw : 0 < ‖w‖ := norm_pos_iff.2 h'.1
  have e : w / z = ((‖w‖ / ‖z‖ : ℝ) : ℂ) * Complex.exp (((y - x : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [h.2, h'.2]
    unfold cis
    rw [show (((y - x : ℝ) : ℂ) * Complex.I) = y * Complex.I - x * Complex.I by push_cast; ring, Complex.exp_sub]
    push_cast
    rw [mul_div_mul_comm]
  rw [e, Complex.arg_real_mul _ (div_pos hw hz), Complex.arg_exp_mul_I]
  obtain ⟨h1, h2⟩ := abs_lt.1 hd
  exact (toIocMod_eq_self _).2 ⟨by linarith, by linarith⟩

variable {X : Type} [MeasurableSpace X] {c : ℂ} {r : ℝ} {F : X → ℂ → ℂ} {A : X → ℂ → ℝ}

/-- The derivative of a family of charts is measurable. -/
theorem meas_deriv (hF : ∀ w ∈ ball c r, Measurable fun x => F x w) (hd : ∀ x, DifferentiableOn ℂ (F x) (ball c r)) {w : ℂ} (hw : w ∈ ball c r) :
    Measurable fun x => deriv (F x) w := by
  classical
  let G : X → ℂ → ℂ := fun x v => if v ∈ ball c r then F x v else 0
  have hG : ∀ v, Measurable fun x => G x v := fun v => by
    by_cases hv : v ∈ ball c r
    · simpa only [G, ite_eq_left hv] using hF v hv
    · simpa only [G, ite_eq_right hv] using measurable_const
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun x => (n : ℂ) * (G x (w + (n : ℂ)⁻¹) - G x w))
    (fun n => measurable_const.mul ((hG _).sub (hG _))) (tendsto_pi_nhds.2 fun x => ?_)
  have h1 : HasDerivAt (G x) (deriv (F x) w) w := by
    refine ((hd x).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv using ite_eq_left hv
  have hn : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
    simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [smul_eq_mul] using h1.hasFDerivAt.lim (1 : ℂ) hn

/-- **The lift with the principal value at the centre is measurable in the chart.** -/
theorem lift_meas (hr : 0 < r) (hF : ∀ w ∈ ball c r, Measurable fun x => F x w) (hd : ∀ x, DifferentiableOn ℂ (F x) (ball c r)) (hA : ∀ x, Lift (ball c r) (F x) (A x))
    {w : ℂ} (hw : w ∈ ball c r) : Measurable fun x => A x w - A x c + (deriv (F x) c).arg := by
  have hc : c ∈ ball c r := mem_ball_self hr
  let p : ℝ → ℂ := fun t => c + t * (w - c)
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, p t ∈ ball c r := fun t ht => by
    rw [mem_ball_iff_norm] at hw ⊢
    show ‖c + t * (w - c) - c‖ < r
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hw
  have hpc : Continuous p := by fun_prop
  have hq : ∀ (n i : ℕ), i ≤ n → 0 < n → (i / n : ℝ) ∈ Icc (0 : ℝ) 1 := fun n i h h0 =>
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩
  let S : ℕ → X → ℝ := fun n x => ∑ i ∈ Finset.range (n + 1), (deriv (F x) (p ((i + 1 : ℕ) / (n + 1 : ℕ))) / deriv (F x) (p (i / (n + 1 : ℕ)))).arg
  have hS : ∀ n, Measurable (S n) := fun n => Finset.measurable_fun_sum _ fun i hi => by
    have hi' := Finset.mem_range.1 hi
    exact Complex.measurable_arg.comp ((meas_deriv hF hd (hp _ (hq _ _ hi' n.succ_pos))).div (meas_deriv hF hd (hp _ (hq _ _ hi'.le n.succ_pos))))
  refine Measurable.add ?_ (Complex.measurable_arg.comp (meas_deriv hF hd hc))
  refine measurable_of_tendsto_metrizable (f := S) hS (tendsto_pi_nhds.2 fun x => ?_)
  have hu : UniformContinuousOn (fun t => A x (p t)) (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous ((hA x).1.comp hpc.continuousOn hp)
  obtain ⟨δ, hδ, h1⟩ := Metric.uniformContinuousOn_iff.1 hu π Real.pi_pos
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h2 : S n x = ∑ i ∈ Finset.range (n + 1), (A x (p ((i + 1 : ℕ) / (n + 1 : ℕ))) - A x (p (i / (n + 1 : ℕ)))) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have m1 := hq (n + 1) (i + 1) hi' n.succ_pos
    have m0 := hq (n + 1) i hi'.le n.succ_pos
    refine arg_quot ((hA x).2 _ (hp _ m0)) ((hA x).2 _ (hp _ m1)) ?_
    have := h1 _ m1 _ m0 (by
      rw [Real.dist_eq, ← sub_div, show (((i + 1 : ℕ) : ℝ) - i) = 1 by push_cast; ring, abs_of_pos (by positivity)]
      refine lt_of_le_of_lt ?_ hN
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by have : (N : ℝ) ≤ n := by exact_mod_cast hn
                                                         linarith))
    rwa [Real.dist_eq] at this
  rw [h2, Finset.sum_range_sub (fun i : ℕ => A x (p (i / (n + 1 : ℕ))))]
  have e1 : p (((n + 1 : ℕ) : ℝ) / (n + 1 : ℕ)) = w := by rw [div_self hn0.ne']; simp [p]
  have e0 : p (((0 : ℕ) : ℝ) / (n + 1 : ℕ)) = c := by simp [p]
  rw [e1, e0]

end IGBlueprint.Lib.N72_8Fin.Wry
