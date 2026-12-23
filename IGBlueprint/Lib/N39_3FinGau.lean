import IGBlueprint.Lib.N39_3FinDefs

/-!
# Node 39.3: balls under the standard Gaussian law

`std_shift`: the density of the shifted standard Gaussian law. `ball_upper`, `ball_lower`: the probability of a ball around `v`,
compared with the ball around zero.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real RealInnerProductSpace

namespace IGBlueprint.Lib.N39_3Fin

variable {m : ℕ}

theorem std_int_prod (z : Fin m → ℂ) :
    ∫ y, Complex.exp (∑ i, z i * (y i : ℂ)) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) = Complex.exp (∑ i, z i ^ 2 / 2) := by
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  simp only [Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun (i : Fin m) (y : ℝ) => Complex.exp (z i * (y : ℂ)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := complexMGF_id_gaussianReal (μ := 0) (v := 1) (z i)
  rw [complexMGF] at h
  simpa using h

theorem std_int_exp (v : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun y => Real.exp (⟪v, y⟫ - ‖v‖ ^ 2 / 2)) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  have h : Integrable (fun y => Complex.exp (∑ i, (v i : ℂ) * (y i : ℂ))) (stdGaussian (EuclideanSpace ℝ (Fin m))) := by
    by_contra hc
    have := std_int_prod (fun i => (v i : ℂ))
    rw [integral_undef hc] at this
    exact Complex.exp_ne_zero _ this.symm
  have h2 := (h.norm.mul_const (Real.exp (-(‖v‖ ^ 2 / 2))))
  refine h2.congr (.of_forall fun y => ?_)
  change ‖_‖ * _ = _
  beta_reduce
  rw [Complex.norm_exp, sub_eq_add_neg ⟪v, y⟫, Real.exp_add]
  congr 2
  rw [PiLp.inner_apply]
  simp [mul_comm]

/-- The density of the shifted law. -/
theorem std_shift (v : EuclideanSpace ℝ (Fin m)) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun y => y + v) =
      (stdGaussian (EuclideanSpace ℝ (Fin m))).withDensity fun y => ENNReal.ofReal (Real.exp (⟪v, y⟫ - ‖v‖ ^ 2 / 2)) := by
  have hi := std_int_exp v
  have i1 : IsFiniteMeasure ((stdGaussian (EuclideanSpace ℝ (Fin m))).withDensity
      fun y => ENNReal.ofReal (Real.exp (⟪v, y⟫ - ‖v‖ ^ 2 / 2))) := isFiniteMeasure_withDensity_ofReal hi.2
  have i2 : IsFiniteMeasure ((stdGaussian (EuclideanSpace ℝ (Fin m))).map (fun y => y + v)) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_map_add_const, charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have e : ∀ y : EuclideanSpace ℝ (Fin m), (ENNReal.ofReal (Real.exp (⟪v, y⟫ - ‖v‖ ^ 2 / 2))).toReal • Complex.exp (⟪y, t⟫ * Complex.I) =
      Complex.exp (∑ i, ((v i : ℂ) + t i * Complex.I) * (y i : ℂ)) * Complex.exp (-(‖v‖ ^ 2 / 2 : ℝ)) := by
    intro y
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [PiLp.inner_apply, PiLp.inner_apply]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, RCLike.inner_apply, conj_trivial, Finset.sum_mul, Complex.ofReal_mul]
    have : ∀ i, (t i : ℂ) * y i * Complex.I = t i * Complex.I * y i := fun i => by ring
    have h' : ∀ i, (y i : ℂ) * v i = v i * y i := fun i => by ring
    simp only [this, h']
    ring
  simp only [e]
  rw [integral_mul_const, std_int_prod, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have h3 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ∑ i, (v i : ℂ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; push_cast; rfl
  have h4 : ((‖t‖ ^ 2 : ℝ) : ℂ) = ∑ i, (t i : ℂ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; push_cast; rfl
  have h5 : ∀ i, ((v i : ℂ) + t i * Complex.I) ^ 2 / 2 = (v i : ℂ) ^ 2 / 2 - (t i : ℂ) ^ 2 / 2 + v i * t i * Complex.I := by
    intro i
    linear_combination (t i : ℂ) ^ 2 / 2 * Complex.I_sq
  simp only [h5, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  rw [PiLp.inner_apply]
  push_cast at h3 h4 ⊢
  rw [h3, h4]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  have h' : ∀ i, (t i : ℂ) * v i = v i * t i := fun i => by ring
  simp only [h']
  ring

theorem ball_eq (v : EuclideanSpace ℝ (Fin m)) (r : ℝ) : stdGaussian (EuclideanSpace ℝ (Fin m)) (closedBall v r) =
    ∫⁻ y in closedBall 0 r, ENNReal.ofReal (Real.exp (⟪-v, y⟫ - ‖v‖ ^ 2 / 2)) ∂stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  have h := congrArg (fun μ => μ (closedBall 0 r)) (std_shift (-v))
  simp only [norm_neg] at h
  rw [withDensity_apply _ measurableSet_closedBall, Measure.map_apply (by fun_prop) measurableSet_closedBall] at h
  rw [← h]
  congr 1
  ext y
  simp [dist_eq_norm, sub_eq_add_neg]

theorem ball_upper (v : EuclideanSpace ℝ (Fin m)) {r : ℝ} :
    stdGaussian (EuclideanSpace ℝ (Fin m)) (closedBall v r) ≤ ENNReal.ofReal (Real.exp (‖v‖ * r)) * gb m r := by
  rw [ball_eq, gb, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun y hy => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 := real_inner_le_norm (-v) y
  rw [norm_neg] at h1
  have h2 : ‖y‖ ≤ r := by simpa using hy
  nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_left h2 (norm_nonneg v), sq_nonneg ‖v‖]

theorem std_neg (S : Set (EuclideanSpace ℝ (Fin m))) (hS : MeasurableSet S) :
    stdGaussian (EuclideanSpace ℝ (Fin m)) (Neg.neg ⁻¹' S) = stdGaussian (EuclideanSpace ℝ (Fin m)) S := by
  have h := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin m)))
  conv_rhs => rw [← h]
  rw [Measure.map_apply (by fun_prop) hS]
  rfl

theorem ball_lower (v : EuclideanSpace ℝ (Fin m)) (r : ℝ) :
    ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2 / 2))) * gb m r ≤ stdGaussian (EuclideanSpace ℝ (Fin m)) (closedBall v r) := by
  have h1 : stdGaussian (EuclideanSpace ℝ (Fin m)) (closedBall (-v) r) = stdGaussian (EuclideanSpace ℝ (Fin m)) (closedBall v r) := by
    rw [← std_neg _ measurableSet_closedBall]
    congr 1
    ext y
    simp only [mem_preimage, mem_closedBall, dist_eq_norm]
    rw [← norm_neg]; simp [add_comm, sub_eq_add_neg]
  have h2 : 2 * (ENNReal.ofReal (Real.exp (-(‖v‖ ^ 2 / 2))) * gb m r) ≤
      2 * stdGaussian (EuclideanSpace ℝ (Fin m)) (closedBall v r) := by
    conv_rhs => rw [two_mul]; arg 1; rw [← h1]
    rw [ball_eq, ball_eq, ← lintegral_add_left (by fun_prop), gb, ← mul_assoc, ← setLIntegral_const]
    refine setLIntegral_mono (by fun_prop) fun y _ => ?_
    have e : ∀ a : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal a = ENNReal.ofReal (2 * a) := fun a => by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, e]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [neg_neg, norm_neg, inner_neg_left, sub_eq_add_neg, Real.exp_add]
    have h3 := Real.add_one_le_exp ⟪v, y⟫
    have h4 := Real.add_one_le_exp (-⟪v, y⟫)
    nlinarith [Real.exp_pos (-(‖v‖ ^ 2 / 2))]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h2

theorem gb_le (r : ℝ) : gb m r ≤ 1 := prob_le_one

theorem gb_pos {r : ℝ} (hr : 0 < r) : 0 < gb m r := by
  rw [pos_iff_ne_zero]
  intro h0
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin m))
  have h1 : ∀ v : EuclideanSpace ℝ (Fin m), stdGaussian (EuclideanSpace ℝ (Fin m)) (closedBall v r) = 0 := fun v => by
    have := ball_upper v (r := r)
    rw [h0, mul_zero] at this
    exact le_antisymm this bot_le
  have h2 : (⋃ v ∈ s, closedBall v r) = (univ : Set (EuclideanSpace ℝ (Fin m))) := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨v, hv, hx⟩ := hs.2.exists_dist_lt x hr
    exact mem_biUnion hv (mem_closedBall.2 hx.le)
  have h3 := (measure_biUnion_null_iff hs.1).2 fun v _ => h1 v
  rw [h2, measure_univ] at h3
  exact one_ne_zero h3

end IGBlueprint.Lib.N39_3Fin
