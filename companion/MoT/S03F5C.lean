import MoT.S03F5B

/-!
# 3.F5, part C: the series is a distribution

The series `∑ a_n(x) cos (n y)` is `∂_y²` of the continuous function `-∑ n^{-2} a_n(x) cos (n y)`. So it is a
distribution on the half-strip, which depends measurably on the paths (`exists_build`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F5
open Anc6 S03F3 S03F1

/-! ## Integration by parts in `y` -/

/-- `∂_y φ`. -/
def dy {U : Window} (φ : Test U) : Test U := TestFunction.lineDerivCLM ℝ Complex.I φ

theorem dy_has {U : Window} (φ : Test U) (z : ℂ) : HasLineDerivAt ℝ φ (dy φ z) z Complex.I := by
  have h1 : DifferentiableAt ℝ φ z := (φ.contDiff.differentiable (by simp)).differentiableAt
  have h2 : dy φ z = lineDeriv ℝ φ z Complex.I := by
    unfold dy
    rw [TestFunction.lineDerivCLM_apply, ite_eq_left (by simp)]
  rw [h2]
  exact h1.lineDifferentiableAt.hasLineDerivAt

theorem int_mul {U : Window} (φ : Test U) {f : ℂ → ℝ} (hf : Continuous f) : Integrable fun z => f z * φ z :=
  (hf.mul φ.contDiff.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

theorem by_parts_y {U : Window} (φ : Test U) {f f' : ℂ → ℝ} (hf : Continuous f) (hf' : Continuous f')
    (h : ∀ z, HasLineDerivAt ℝ f (f' z) z Complex.I) : ∫ z, f z * dy φ z = -∫ z, f' z * φ z := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure ℂ))
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := f) (f' := f') (g := φ) (g' := dy φ) (v := Complex.I)
    (int_mul φ hf') (int_mul (dy φ) hf) (int_mul φ hf) (fun z _ => h z) fun z _ => dy_has φ z
  simpa using this

theorem dy_dy {U : Window} (φ : Test U) (p : C(ℝ, ℝ)) (m : ℝ) :
    ∫ z, p z.re * Real.cos (m * z.im) * dy (dy φ) z = -(m ^ 2 * ∫ z, p z.re * Real.cos (m * z.im) * φ z) := by
  have cp : Continuous fun z : ℂ => p z.re := p.continuous.comp Complex.continuous_re
  have cc : Continuous fun z : ℂ => Real.cos (m * z.im) :=
    Real.continuous_cos.comp (continuous_const.mul Complex.continuous_im)
  have cs : Continuous fun z : ℂ => Real.sin (m * z.im) :=
    Real.continuous_sin.comp (continuous_const.mul Complex.continuous_im)
  have hl : ∀ z : ℂ, HasDerivAt (fun t : ℝ => m * (z + t • Complex.I).im) m 0 := fun z => by
    have : (fun t : ℝ => m * (z + t • Complex.I).im) = fun t => m * (z.im + t) := by funext t; simp
    rw [this]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add z.im).const_mul m
  have hr : ∀ (z : ℂ) (t : ℝ), (z + t • Complex.I).re = z.re := fun z t => by simp
  have h1 := by_parts_y (dy φ) (f := fun z => p z.re * Real.cos (m * z.im))
    (f' := fun z => p z.re * (-Real.sin (m * z.im) * m)) (cp.mul cc) (cp.mul (cs.neg.mul continuous_const))
    fun z => by
      have := ((hl z).cos).const_mul (p z.re)
      unfold HasLineDerivAt
      simp only [hr]
      simpa using this
  have h2 := by_parts_y φ (f := fun z => p z.re * (-Real.sin (m * z.im) * m))
    (f' := fun z => p z.re * (-(Real.cos (m * z.im) * m) * m)) (cp.mul (cs.neg.mul continuous_const))
    (cp.mul (((cc.mul continuous_const).neg).mul continuous_const))
    fun z => by
      have := (((hl z).sin.neg).mul_const m).const_mul (p z.re)
      unfold HasLineDerivAt
      simp only [hr]
      simpa using this
  rw [h1, h2, neg_neg, ← integral_const_mul, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-! ## The distribution -/

/-- A term of the series, integrated twice in `y`. -/
def term2 (a : ℕ → HalfPath) (n : ℕ) (z : ℂ) : ℝ :=
  -(lift (a n) z.re * Real.cos (((n : ℝ) + 1) * z.im)) / ((n : ℝ) + 1) ^ 2

theorem term2_cont (a : ℕ → HalfPath) (n : ℕ) : Continuous (term2 a n) := by
  unfold term2
  exact (((lift (a n)).continuous.comp Complex.continuous_re).mul
    (Real.continuous_cos.comp (continuous_const.mul Complex.continuous_im))).neg.div_const _

theorem term2_le {a : ℕ → HalfPath} {R : ℝ≥0} {M : ℕ → ℝ} (h : ∀ n, ∀ t ≤ R, |a n t| ≤ M n) (n : ℕ) {z : ℂ}
    (hz : z.re ≤ R) : ‖term2 a n z‖ ≤ M n / ((n : ℝ) + 1) := by
  have h1 : |lift (a n) z.re| ≤ M n := h n _ (Real.toNNReal_le_iff_le_coe.2 hz)
  have h0 : 0 ≤ M n := (abs_nonneg _).trans h1
  unfold term2
  rw [Real.norm_eq_abs, abs_div, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2)]
  have h2 : |lift (a n) z.re| * |Real.cos (((n : ℝ) + 1) * z.im)| ≤ M n * 1 :=
    mul_le_mul h1 (Real.abs_cos_le_one _) (abs_nonneg _) h0
  rw [mul_one] at h2
  have h3 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  gcongr

theorem exists_fld (b : HalfPath) {a : ℕ → HalfPath} (h : TameH a) : ∃ G : Fld rightStrip, ∀ φ : Test rightStrip,
    HasSum (fun n : ℕ => ∫ z, a n z.re.toNNReal * Real.cos (((n : ℝ) + 1) * z.im) * φ z)
      (G φ - ∫ z, b z.re.toNNReal * φ z) := by
  set F : ℂ → ℝ := fun z => ∑' n, term2 a n z with hF
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨M, hM, hs⟩ := h (z.re.toNNReal + 1)
    have hc : ContinuousOn F {w : ℂ | w.re < ((z.re.toNNReal + 1 : ℝ≥0) : ℝ)} :=
      continuousOn_tsum (fun n => (term2_cont a n).continuousOn) hs fun n w hw => term2_le hM n (le_of_lt hw)
    refine hc.continuousAt ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds ?_)
    show z.re < ((z.re.toNNReal + 1 : ℝ≥0) : ℝ)
    push_cast
    linarith [Real.le_coe_toNNReal z.re]
  have hbc : Continuous fun z : ℂ => b z.re.toNNReal := (lift b).continuous.comp Complex.continuous_re
  let D : Fld rightStrip := Distribution.lineDerivCLM Complex.I (Distribution.lineDerivCLM Complex.I
    (Distribution.ofFun rightStrip F volume ⊤ : Fld rightStrip) : Fld rightStrip)
  have hD : ∀ φ : Test rightStrip, D φ = ∫ z, F z * dy (dy φ) z := fun φ => by
    show (Distribution.lineDerivCLM Complex.I (Distribution.lineDerivCLM Complex.I
      (Distribution.ofFun rightStrip F volume ⊤ : Fld rightStrip) : Fld rightStrip)) φ = _
    rw [Distribution.lineDerivCLM_apply, Distribution.lineDerivCLM_apply, neg_neg]
    refine (Distribution.ofFun_apply (hFc.locallyIntegrable.locallyIntegrableOn _)).trans ?_
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  refine ⟨regular rightStrip (fun z => b z.re.toNNReal) + D, fun φ => ?_⟩
  have e : (regular rightStrip (fun z => b z.re.toNNReal) + D) φ - ∫ z, b z.re.toNNReal * φ z = D φ := by
    show (regular rightStrip (fun z => b z.re.toNNReal)) φ + D φ - _ = _
    rw [Lib.N25_2.regular_apply (hbc.locallyIntegrable.locallyIntegrableOn _)]; ring
  rw [e, hD]
  set ψ := dy (dy φ)
  obtain ⟨R, hR0, hR⟩ := exists_ball ψ
  obtain ⟨M, hM, hs⟩ := h ⟨R, hR0⟩
  have hre : ∀ z : ℂ, ψ z ≠ 0 → z.re ≤ ((⟨R, hR0⟩ : ℝ≥0) : ℝ) := fun z hz => by
    by_contra hc
    exact hz (hR z (lt_of_lt_of_le (not_le.1 hc) ((le_abs_self _).trans (Complex.abs_re_le_norm z))))
  have hsum := hasSum_integral_of_dominated_convergence (μ := (volume : Measure ℂ))
    (F := fun n z => term2 a n z * ψ z) (f := fun z => F z * ψ z)
    (fun n z => M n / ((n : ℝ) + 1) * |ψ z|)
    (fun n => ((term2_cont a n).mul ψ.contDiff.continuous).aestronglyMeasurable)
    (fun n => Eventually.of_forall fun z => by
      by_cases hz : ψ z = 0
      · simp [hz]
      · rw [norm_mul, Real.norm_eq_abs (ψ z)]
        exact mul_le_mul_of_nonneg_right (term2_le hM n (hre z hz)) (abs_nonneg _))
    (Eventually.of_forall fun z => hs.mul_right _)
    (by simp only [tsum_mul_right]; exact ((integrable_test ψ).abs).const_mul _)
    (Eventually.of_forall fun z => by
      by_cases hz : ψ z = 0
      · simp only [hz, mul_zero]; exact hasSum_zero
      · exact (hs.of_norm_bounded fun n => term2_le hM n (hre z hz)).hasSum.mul_right _)
  refine hsum.congr_fun fun n => ?_
  have h2 := dy_dy φ (lift (a n)) ((n : ℝ) + 1)
  have h3 : ∀ z, term2 a n z * ψ z = (-1 / ((n : ℝ) + 1) ^ 2) *
      (lift (a n) z.re * Real.cos (((n : ℝ) + 1) * z.im) * ψ z) := fun z => by unfold term2; ring
  simp only [h3]
  rw [integral_const_mul, h2]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  show ∫ z, lift (a n) z.re * Real.cos (((n : ℝ) + 1) * z.im) * φ z = _
  field_simp

/-! ## Measurability -/

/-- The pairings of a path with a test. -/
def cfR (φ : ℂ → ℝ) (p : HalfPath) : ℝ := ∫ z, p z.re.toNNReal * φ z
def cfM (φ : ℂ → ℝ) (n : ℕ) (p : HalfPath) : ℝ :=
  ∫ z, p z.re.toNNReal * Real.cos (((n : ℝ) + 1) * z.im) * φ z

/-- `cos ((n+1) y) φ`. -/
def cosT (φ : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ := Real.cos (((n : ℝ) + 1) * z.im) * φ z

theorem cfR_eq (φ : ℂ → ℝ) (p : HalfPath) : cfR φ p = ∫ z, lift p z.re * φ z := rfl

theorem cfM_eq (φ : ℂ → ℝ) (n : ℕ) (p : HalfPath) : cfM φ n p = ∫ z, lift p z.re * cosT φ n z :=
  integral_congr_ae (Eventually.of_forall fun _ => mul_assoc _ _ _)

theorem cosT_meas {φ : ℂ → ℝ} (h : Measurable φ) (n : ℕ) : Measurable (cosT φ n) :=
  (Real.measurable_cos.comp (Complex.measurable_im.const_mul _)).mul h

theorem test_meas {U : Window} (φ : Test U) : Measurable (φ : ℂ → ℝ) := φ.contDiff.continuous.measurable

theorem measurable_cfR {φ : ℂ → ℝ} (h : Measurable φ) : Measurable (cfR φ) :=
  (GPath.meas_int (ν := (volume : Measure ℂ)) Complex.measurable_re h).comp measurable_lift

theorem measurable_cfM {φ : ℂ → ℝ} (h : Measurable φ) (n : ℕ) : Measurable (cfM φ n) := by
  have := (GPath.meas_int (ν := (volume : Measure ℂ)) Complex.measurable_re (cosT_meas h n)).comp measurable_lift
  have e : cfM φ n = (fun X : C(ℝ, ℝ) => ∫ z : ℂ, X z.re * cosT φ n z) ∘ lift := funext fun p => cfM_eq φ n p
  rw [e]; exact this

/-- **The field built from the paths**, on a Borel set of paths of full measure. -/
theorem exists_build : ∃ (T : Set (HalfPath × (ℕ → HalfPath))) (S : HalfPath × (ℕ → HalfPath) → Fld rightStrip),
    MeasurableSet T ∧ (∀ᵐ x ∂mixPaths, x ∈ T) ∧ Measurable S ∧ ∀ x ∈ T, HalfSeries x.1 x.2 (S x) := by
  have h0 : ∀ᵐ x ∂mixPaths, x.1 0 = 0 ∧ (∀ n, x.2 n 0 = 0) ∧ TameH x.2 := by
    have q1 : Measure.QuasiMeasurePreserving Prod.fst mixPaths mixRad := Measure.quasiMeasurePreserving_fst
    have q2 : Measure.QuasiMeasurePreserving Prod.snd mixPaths modesLaw := Measure.quasiMeasurePreserving_snd
    filter_upwards [q1.ae ae_rad_zero, q2.ae ae_zero, q2.ae ae_tameH] with x h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨T, hT1, hT2, hT3⟩ := h0.exists_measurable_mem
  let S : HalfPath × (ℕ → HalfPath) → Fld rightStrip := fun x =>
    if hx : x ∈ T then (exists_fld x.1 (hT3 x hx).2.2).choose else 0
  have hS : ∀ x (hx : x ∈ T), ∀ φ : Test rightStrip,
      HasSum (fun n : ℕ => cfM φ n (x.2 n)) (S x φ - cfR φ x.1) := fun x hx φ => by
    have := (exists_fld x.1 (hT3 x hx).2.2).choose_spec φ
    simp only [S, dite_eq_left hx]; exact this
  refine ⟨T, S, hT2, hT1, ?_, fun x hx => ⟨(hT3 x hx).1, (hT3 x hx).2.1, hS x hx, (hT3 x hx).2.2⟩⟩
  refine Lib.N25_2.measurable_fld_iff.2 fun φ => ?_
  have mN : ∀ N : ℕ, Measurable fun x : HalfPath × (ℕ → HalfPath) =>
      T.indicator (fun x => cfR φ x.1 + ∑ n ∈ Finset.range N, cfM φ n (x.2 n)) x := fun N =>
    (((measurable_cfR (test_meas φ)).comp measurable_fst).add (Finset.measurable_sum _ fun n _ =>
      (measurable_cfM (test_meas φ) n).comp ((measurable_pi_apply n).comp measurable_snd))).indicator hT2
  refine measurable_of_tendsto_metrizable mN (tendsto_pi_nhds.2 fun x => ?_)
  by_cases hx : x ∈ T
  · simp only [indicator_of_mem hx]
    have := ((hS x hx φ).tendsto_sum_nat).const_add (cfR φ x.1)
    simpa using this
  · simp only [indicator_of_notMem hx]
    have : S x = 0 := dite_eq_right hx
    rw [this]; exact tendsto_const_nhds

end MoT.S03F5
