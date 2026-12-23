import IGBlueprint.Couplings
import IGBlueprint.Lib.N4_5M
import InteractingSLE.GFF.LocalSets.PointVariance
import InteractingSLE.GFF.LocalSets.Projection
import IGBlueprint.Lib.N25_2FieldBasics

/-!
# Node 78.1: the conditional characteristic function given a part of the curve determines the mean

Two functions `M`, `M'` of the curve read by `c`, harmonic off its trace, which both give the conditional
characteristic function of the field on every test, agree off the trace almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open InteractingSLE.LocalSets InteractingSLE.GFF
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_1Unique

/-- The scaled bump. -/
def scaledBump (a : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) (hB : closedBall z r ⊆ (hWin : Set ℂ)) : HTest :=
  ⟨fun y => a * bumpFun z r y, contDiff_const.mul (contDiff_bumpFun z r),
    (hasCompactSupport_bumpFun hr).mul_left,
    (closure_mono (Function.support_mul_subset_right _ _)).trans
      ((tsupport_bumpFun_subset hr).trans hB)⟩

theorem scaledBump_apply (a : ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) (hB : closedBall z r ⊆ (hWin : Set ℂ))
    (y : ℂ) : scaledBump a z hr hB y = a * bumpFun z r y := rfl

/-- Two real numbers with the same exponential, before and after scaling by `√2`, are equal. -/
theorem eq_of_cexp {a b : ℝ} (h1 : Complex.exp (Complex.I * a) = Complex.exp (Complex.I * b))
    (h2 : Complex.exp (Complex.I * (Real.sqrt 2 * a : ℝ)) =
      Complex.exp (Complex.I * (Real.sqrt 2 * b : ℝ))) : a = b := by
  have aux : ∀ x y : ℝ, Complex.exp (Complex.I * x) = Complex.exp (Complex.I * y) →
      ∃ n : ℤ, x - y = n * (2 * π) := by
    intro x y h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  obtain ⟨n, hn⟩ := aux _ _ h1
  obtain ⟨m, hm⟩ := aux _ _ h2
  have hπ : (2 * π) ≠ 0 := by positivity
  have key : Real.sqrt 2 * (n : ℝ) = m := by
    have : Real.sqrt 2 * (n * (2 * π)) = m * (2 * π) := by
      rw [← hn, ← hm]; ring
    exact mul_right_cancel₀ hπ (by rw [← this]; ring)
  by_cases h0 : n = 0
  · rw [h0] at hn
    simpa [sub_eq_zero] using hn
  · exact absurd key (((irrational_sqrt_two.mul_intCast h0).ne_int m))

variable (μ : Measure (Curve × HField)) [IsFiniteMeasure μ] (c : Curve × HField → Curve)

/-- For one test the two means have the same exponential. -/
theorem cexp_eq (hc : Measurable c) (M M' : Curve → ℂ → ℝ)
    (hm : Measurable fun B => regular hWin (M B)) (hm' : Measurable fun B => regular hWin (M' B))
    (φ : HTest)
    (h : ∀ F : Set Curve, MeasurableSet F → ∫ x in c ⁻¹' F, cis (x.2 φ) ∂μ =
      ∫ x in c ⁻¹' F, charGaussian (regular hWin (M (c x)) φ)
        (greenCov (points hWin \ pt ⁻¹' (c x).trace) φ φ) ∂μ)
    (h' : ∀ F : Set Curve, MeasurableSet F → ∫ x in c ⁻¹' F, cis (x.2 φ) ∂μ =
      ∫ x in c ⁻¹' F, charGaussian (regular hWin (M' (c x)) φ)
        (greenCov (points hWin \ pt ⁻¹' (c x).trace) φ φ) ∂μ) :
    ∀ᵐ x ∂μ, Complex.exp (Complex.I * (regular hWin (M (c x)) φ : ℝ)) =
      Complex.exp (Complex.I * (regular hWin (M' (c x)) φ : ℝ)) := by
  set v : Curve → ℝ := fun B => greenCov (points hWin \ pt ⁻¹' B.trace) φ φ with hv
  have hvm : Measurable v := Lib.N4_5M.measurable_cov_offTr φ φ
  have hv0 : ∀ B, 0 ≤ v B := fun B =>
    zeroGFFTestCov_self_nonneg (Lib.N4_5K.offTr B).isOpen sdiff_subset φ
  have key : ∀ N : Curve → ℂ → ℝ, (Measurable fun B => regular hWin (N B)) →
      Integrable (fun B => charGaussian (regular hWin (N B) φ) (v B)) (μ.map c) := by
    intro N hN
    have ha : Measurable fun B => regular hWin (N B) φ :=
      (LQGMetric.measurable_distOn_apply φ).comp hN
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun B => ?_)
    · exact Complex.measurable_exp.comp ((measurable_const.mul
        (Complex.measurable_ofReal.comp ha)).sub ((Complex.measurable_ofReal.comp hvm).div_const _))
    · unfold charGaussian
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simpa using by linarith [hv0 B]
  have e : (fun B => charGaussian (regular hWin (M B) φ) (v B)) =ᵐ[μ.map c]
      fun B => charGaussian (regular hWin (M' B) φ) (v B) := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (key M hm) (key M' hm') fun F hF _ => ?_
    rw [setIntegral_map hF (key M hm).aestronglyMeasurable hc.aemeasurable,
      setIntegral_map hF (key M' hm').aestronglyMeasurable hc.aemeasurable]
    exact (h F hF).symm.trans (h' F hF)
  filter_upwards [ae_of_ae_map hc.aemeasurable e] with x hx
  unfold charGaussian at hx
  rw [Complex.exp_sub, Complex.exp_sub] at hx
  exact (div_left_inj' (Complex.exp_ne_zero _)).1 hx

/-- **The stopped mean is unique**: off the trace, almost surely. -/
theorem unique (hc : Measurable c) (M M' : Curve → ℂ → ℝ)
    (hm : Measurable fun B => regular hWin (M B)) (hm' : Measurable fun B => regular hWin (M' B))
    (hM : ∀ᵐ x ∂μ, LocallyIntegrableOn (M (c x)) (points hWin) ∧
      Harmonic (points hWin \ pt ⁻¹' (c x).trace) (M (c x)))
    (hM' : ∀ᵐ x ∂μ, LocallyIntegrableOn (M' (c x)) (points hWin) ∧
      Harmonic (points hWin \ pt ⁻¹' (c x).trace) (M' (c x)))
    (h : ∀ (φ : Test hWin) (F : Set Curve), MeasurableSet F → ∫ x in c ⁻¹' F, cis (x.2 φ) ∂μ =
      ∫ x in c ⁻¹' F, charGaussian (regular hWin (M (c x)) φ)
        (greenCov (points hWin \ pt ⁻¹' (c x).trace) φ φ) ∂μ)
    (h' : ∀ (φ : Test hWin) (F : Set Curve), MeasurableSet F → ∫ x in c ⁻¹' F, cis (x.2 φ) ∂μ =
      ∫ x in c ⁻¹' F, charGaussian (regular hWin (M' (c x)) φ)
        (greenCov (points hWin \ pt ⁻¹' (c x).trace) φ φ) ∂μ) :
    ∀ᵐ x ∂μ, EqOn (M (c x)) (M' (c x)) (points hWin \ pt ⁻¹' (c x).trace) := by
  let Z : ℚ × ℚ → ℂ := fun q => (q.1 : ℝ) + (q.2 : ℝ) * Complex.I
  have hZ : DenseRange Z := by
    have h2 : DenseRange (Prod.map (fun q : ℚ => (q : ℝ)) (fun q : ℚ => (q : ℝ))) :=
      (Rat.denseRange_cast (𝕜 := ℝ)).prodMap Rat.denseRange_cast
    have h3 := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h2
      Complex.equivRealProdCLM.symm.continuous
    refine h3.mono ?_
    rintro _ ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    show Z q = Complex.equivRealProdCLM.symm ((q.1 : ℝ), (q.2 : ℝ))
    have e : Complex.equivRealProdCLM (Z q) = ((q.1 : ℝ), (q.2 : ℝ)) := by
      rw [Complex.equivRealProdCLM_apply]; simp [Z]
    rw [← e, ContinuousLinearEquiv.symm_apply_apply]
  have hbump : ∀ᵐ x ∂μ, ∀ q : (ℚ × ℚ) × ℚ, ∀ (hr : (0 : ℝ) < q.2)
      (hB : closedBall (Z q.1) q.2 ⊆ (hWin : Set ℂ)),
      ∫ y, M (c x) y * bumpFun (Z q.1) q.2 y = ∫ y, M' (c x) y * bumpFun (Z q.1) q.2 y := by
    rw [ae_all_iff]
    intro q
    by_cases hr : (0 : ℝ) < q.2
    swap
    · exact ae_of_all _ fun x h => absurd h hr
    by_cases hB : closedBall (Z q.1) q.2 ⊆ (hWin : Set ℂ)
    swap
    · exact ae_of_all _ fun x _ h => absurd h hB
    have e1 := cexp_eq μ c hc M M' hm hm' (scaledBump 1 _ hr hB) (h _) (h' _)
    have e2 := cexp_eq μ c hc M M' hm hm' (scaledBump (Real.sqrt 2) _ hr hB) (h _) (h' _)
    filter_upwards [e1, e2, hM, hM'] with x h1 h2 i i' _ _
    have val : ∀ (N : Curve → ℂ → ℝ), LocallyIntegrableOn (N (c x)) (points hWin) → ∀ a : ℝ,
        regular hWin (N (c x)) (scaledBump a _ hr hB) = a * ∫ y, N (c x) y * bumpFun (Z q.1) q.2 y := by
      intro N hN a
      rw [Lib.N25_2.regular_apply hN, ← integral_const_mul]
      congr 1
      funext y
      rw [scaledBump_apply]
      ring
    rw [val M i.1, val M' i'.1] at h1 h2
    rw [one_mul, one_mul] at h1
    exact eq_of_cexp h1 h2
  filter_upwards [hbump, hM, hM'] with x hx i i'
  set V : Set ℂ := points hWin \ pt ⁻¹' (c x).trace with hV
  have hVo : IsOpen V := (Lib.N4_5K.offTr (c x)).isOpen
  have hVH : V ⊆ (hWin : Set ℂ) := sdiff_subset
  have hq : EqOn (M (c x)) (M' (c x)) (V ∩ range Z) := by
    rintro _ ⟨hzV, q, rfl⟩
    obtain ⟨ε, hε, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hzV)
    obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
    have hsubr : closedBall (Z q) (r : ℝ) ⊆ V := (closedBall_subset_closedBall hrε.le).trans hsub
    have e := hx (q, r) hr0 (hsubr.trans hVH)
    rw [integral_mul_bumpFun_of_harmonic hVo i.2 hr0 hsubr,
      integral_mul_bumpFun_of_harmonic hVo i'.2 hr0 hsubr] at e
    have hpos : (r : ℝ) ^ 2 * bumpMass ≠ 0 := (mul_pos (pow_pos hr0 2) bumpMass_pos).ne'
    exact mul_right_cancel₀ hpos e
  have cont : ∀ N : ℂ → ℝ, Harmonic V N → ContinuousOn N V := fun N hN z hz =>
    (hN z hz).1.continuousAt.continuousWithinAt
  exact hq.of_subset_closure (cont _ i.2) (cont _ i'.2) inter_subset_left
    (hZ.open_subset_closure_inter hVo)

end IGBlueprint.Lib.N78_1Unique
