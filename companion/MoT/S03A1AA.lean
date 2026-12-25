import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-!
# A1a, part A: Gaussian formulas for the argument with thick points

For a centered Gaussian process `X` with covariance `K`: `wick c X P a = exp (c X_a - c² K(a,a)/2)`.
Tilting by one or two of these exponentials shifts the process by its covariance with them
(Cameron-Martin); tails and small windows of a Gaussian variable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.CameronMartin
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A1A

variable {I Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : I → Ω → ℝ}

/-- The Wick exponential `exp (c Z - c² Var(Z)/2)`. -/
def wick (c : ℝ) (P : Measure Ω) (Z : Ω → ℝ) (ω : Ω) : ℝ := Real.exp (c * Z ω - c ^ 2 * cov[Z, Z; P] / 2)

theorem wick_pos (c : ℝ) (Z : Ω → ℝ) (ω : Ω) : 0 < wick c P Z ω := Real.exp_pos _

theorem measurable_wick (c : ℝ) {Z : Ω → ℝ} (hZ : Measurable Z) : Measurable (wick c P Z) := by
  unfold wick; fun_prop

theorem shift_one (a j : I) (c : ℝ) : covShift X P (Finsupp.single a c) j = c * cov[X j, X a; P] := by
  unfold covShift covK
  change Finsupp.sum (Finsupp.single a c) (fun i s => s * cov[X j, X i; P]) = _
  exact Finsupp.sum_single_index (zero_mul _)

theorem shift_two (a b j : I) (c d : ℝ) :
    covShift X P (Finsupp.single a c + Finsupp.single b d) j =
      c * cov[X j, X a; P] + d * cov[X j, X b; P] := by
  unfold covShift covK
  change Finsupp.sum (Finsupp.single a c + Finsupp.single b d) (fun i s => s * cov[X j, X i; P]) = _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]

omit [MeasurableSpace Ω] in
theorem comb_two (a b : I) (c d : ℝ) (ω : Ω) :
    comb X (Finsupp.single a c + Finsupp.single b d) ω = c * X a ω + d * X b ω := by
  unfold comb
  change Finsupp.sum (Finsupp.single a c + Finsupp.single b d) (fun i s => s * X i ω) = _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]

theorem norm_two (a b : I) (c d : ℝ) :
    covNorm X P (Finsupp.single a c + Finsupp.single b d) =
      c * (c * cov[X a, X a; P] + d * cov[X a, X b; P]) +
      d * (c * cov[X b, X a; P] + d * cov[X b, X b; P]) := by
  unfold covNorm
  change Finsupp.sum (Finsupp.single a c + Finsupp.single b d) (fun i s => s * covShift X P _ i) = _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _), shift_two, shift_two]

/-- The product of two Wick exponentials is a constant times a density. -/
theorem wick_mul (a b : I) (c d : ℝ) (ω : Ω) :
    wick c P (X a) ω * wick d P (X b) ω = Real.exp (c * d * cov[X a, X b; P]) *
      tiltDensity X P (Finsupp.single a c + Finsupp.single b d) ω := by
  unfold wick tiltDensity
  rw [comb_two, norm_two, ← Real.exp_add, ← Real.exp_add, covariance_comm (X b) (X a)]
  congr 1; ring

section
variable (hX : IsGaussianProcess X P) (hm : ∀ i, Measurable (X i)) (h0 : ∀ i, ∫ ω, X i ω ∂P = 0)
include hX hm h0

theorem integrable_wick_mul (a b : I) (c d : ℝ) :
    Integrable (fun ω => wick c P (X a) ω * wick d P (X b) ω) P := by
  simp_rw [wick_mul]
  exact (tiltDensity_integral hX hm h0 _).1.const_mul _

theorem integral_wick_mul (a b : I) (c d : ℝ) :
    ∫ ω, wick c P (X a) ω * wick d P (X b) ω ∂P = Real.exp (c * d * cov[X a, X b; P]) := by
  simp_rw [wick_mul]
  rw [integral_const_mul, (tiltDensity_integral hX hm h0 _).2, mul_one]

theorem wick_one (a : I) (c : ℝ) : Integrable (wick c P (X a)) P ∧ ∫ ω, wick c P (X a) ω ∂P = 1 := by
  have e : ∀ ω, wick c P (X a) ω * wick 0 P (X a) ω = wick c P (X a) ω := fun ω => by simp [wick]
  have h1 := integrable_wick_mul hX hm h0 a a c 0
  have h2 := integral_wick_mul hX hm h0 a a c 0
  simp_rw [e] at h1 h2
  exact ⟨h1, by simpa using h2⟩

/-- **Two points.** -/
theorem two_point (a b v w : I) (c τ τ' : ℝ) :
    ∫ ω, {ω | X v ω ≤ τ ∧ X w ω ≤ τ'}.indicator (fun ω => wick c P (X a) ω * wick c P (X b) ω) ω ∂P =
      Real.exp (c ^ 2 * cov[X a, X b; P]) *
        P.real {ω | X v ω ≤ τ - c * (cov[X v, X a; P] + cov[X v, X b; P]) ∧
          X w ω ≤ τ' - c * (cov[X w, X a; P] + cov[X w, X b; P])} := by
  have := hX.isProbabilityMeasure
  let A : Set (I → ℝ) := {x | x v ≤ τ ∧ x w ≤ τ'}
  have hA : MeasurableSet A := (measurableSet_le (measurable_pi_apply v) measurable_const).inter
    (measurableSet_le (measurable_pi_apply w) measurable_const)
  have key := integral_mul_tiltDensity hX hm h0 (Finsupp.single a c + Finsupp.single b c)
    (A.indicator 1) (measurable_const.indicator hA)
  have e1 : ∀ ω, {ω | X v ω ≤ τ ∧ X w ω ≤ τ'}.indicator
      (fun ω => wick c P (X a) ω * wick c P (X b) ω) ω = Real.exp (c ^ 2 * cov[X a, X b; P]) *
        (A.indicator 1 (fun j => X j ω) *
          tiltDensity X P (Finsupp.single a c + Finsupp.single b c) ω) := fun ω => by
    by_cases h : X v ω ≤ τ ∧ X w ω ≤ τ'
    · rw [indicator_of_mem (by exact h), indicator_of_mem (by exact h), wick_mul]
      simp [sq]
    · rw [indicator_of_notMem (by exact h), indicator_of_notMem (by exact h)]; simp
  simp_rw [e1]
  rw [integral_const_mul, key]
  congr 1
  have hS : MeasurableSet {ω | X v ω ≤ τ - c * (cov[X v, X a; P] + cov[X v, X b; P]) ∧
      X w ω ≤ τ' - c * (cov[X w, X a; P] + cov[X w, X b; P])} :=
    (measurableSet_le (hm v) measurable_const).inter (measurableSet_le (hm w) measurable_const)
  rw [← integral_indicator_one hS]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [shift_two]
  refine indicator_eq_indicator ?_ rfl
  constructor
  · intro h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro h; exact ⟨by show _ ≤ _; linarith [h.1], by show _ ≤ _; linarith [h.2]⟩

/-- **One point**, off the good event. -/
theorem one_point (a v : I) (c τ : ℝ) :
    ∫ ω, {ω | τ < X v ω}.indicator (wick c P (X a)) ω ∂P =
      P.real {ω | τ - c * cov[X v, X a; P] < X v ω} := by
  have := hX.isProbabilityMeasure
  let A : Set (I → ℝ) := {x | τ < x v}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_pi_apply v)
  have key := integral_mul_tiltDensity hX hm h0 (Finsupp.single a c + Finsupp.single a 0)
    (A.indicator 1) (measurable_const.indicator hA)
  have e1 : ∀ ω, {ω | τ < X v ω}.indicator (wick c P (X a)) ω = A.indicator 1 (fun j => X j ω) *
      tiltDensity X P (Finsupp.single a c + Finsupp.single a 0) ω := fun ω => by
    have h2 := wick_mul (P := P) (X := X) a a c 0 ω
    by_cases h : τ < X v ω
    · rw [indicator_of_mem (by exact h), indicator_of_mem (by exact h)]
      simp [wick] at h2 ⊢; exact h2
    · rw [indicator_of_notMem (by exact h), indicator_of_notMem (by exact h)]; simp
  simp_rw [e1]
  rw [key]
  have hS : MeasurableSet {ω | τ - c * cov[X v, X a; P] < X v ω} :=
    measurableSet_lt measurable_const (hm v)
  rw [← integral_indicator_one hS]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [shift_two]
  refine indicator_eq_indicator ?_ rfl
  constructor
  · intro h
    have h' : τ < X v ω + (c * cov[X v, X a; P] + 0 * cov[X v, X a; P]) := h
    change τ - c * cov[X v, X a; P] < X v ω; linarith
  · intro h
    have h' : τ - c * cov[X v, X a; P] < X v ω := h
    change τ < X v ω + (c * cov[X v, X a; P] + 0 * cov[X v, X a; P]); linarith

theorem tail_le (v : I) {θ : ℝ} (hθ : 0 ≤ θ) (y : ℝ) :
    P.real {ω | X v ω ≤ y} ≤ Real.exp (θ * y + θ ^ 2 * cov[X v, X v; P] / 2) := by
  have := hX.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := wick_one hX hm h0 v (-θ)
  have hS : MeasurableSet {ω | X v ω ≤ y} := measurableSet_le (hm v) measurable_const
  rw [← integral_indicator_one hS]
  calc ∫ ω, {ω | X v ω ≤ y}.indicator (1 : Ω → ℝ) ω ∂P
      ≤ ∫ ω, Real.exp (θ * y + θ ^ 2 * cov[X v, X v; P] / 2) * wick (-θ) P (X v) ω ∂P := by
        refine integral_mono ((integrable_const 1).indicator hS) (h1.const_mul _) fun ω => ?_
        by_cases h : X v ω ≤ y
        · rw [indicator_of_mem (by exact h)]
          simp only [wick, Pi.one_apply, ← Real.exp_add]
          rw [← Real.exp_zero]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_le_mul_of_nonneg_left h hθ]
        · rw [indicator_of_notMem (by exact h)]
          exact mul_nonneg (Real.exp_pos _).le (wick_pos _ _ _).le
    _ = _ := by rw [integral_const_mul, h2, mul_one]

theorem tail_ge (v : I) {θ : ℝ} (hθ : 0 ≤ θ) (y : ℝ) :
    P.real {ω | y < X v ω} ≤ Real.exp (-θ * y + θ ^ 2 * cov[X v, X v; P] / 2) := by
  have := hX.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := wick_one hX hm h0 v θ
  have hS : MeasurableSet {ω | y < X v ω} := measurableSet_lt measurable_const (hm v)
  rw [← integral_indicator_one hS]
  calc ∫ ω, {ω | y < X v ω}.indicator (1 : Ω → ℝ) ω ∂P
      ≤ ∫ ω, Real.exp (-θ * y + θ ^ 2 * cov[X v, X v; P] / 2) * wick θ P (X v) ω ∂P := by
        refine integral_mono ((integrable_const 1).indicator hS) (h1.const_mul _) fun ω => ?_
        by_cases h : y < X v ω
        · rw [indicator_of_mem (by exact h)]
          simp only [wick, Pi.one_apply, ← Real.exp_add]
          rw [← Real.exp_zero]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_le_mul_of_nonneg_left h.le hθ]
        · rw [indicator_of_notMem (by exact h)]
          exact mul_nonneg (Real.exp_pos _).le (wick_pos _ _ _).le
    _ = _ := by rw [integral_const_mul, h2, mul_one]

/-- A Gaussian variable of variance at least one has a bounded density, with the Gaussian factor. -/
theorem window_le (v : I) (h1 : 1 ≤ cov[X v, X v; P]) {θ : ℝ} (hθ : 0 ≤ θ) {x y : ℝ} (hxy : x ≤ y) :
    P.real {ω | x < X v ω ∧ X v ω ≤ y} ≤
      (y - x) * Real.exp (θ * y + θ ^ 2 * cov[X v, X v; P] / 2) := by
  have := hX.isProbabilityMeasure
  set V := cov[X v, X v; P] with hV
  have hG : HasGaussianLaw (X v) P := hX.hasGaussianLaw_eval v
  have hvar : Var[X v; P] = V := (covariance_self (hm v).aemeasurable).symm
  have hl : P.map (X v) = gaussianReal 0 V.toNNReal := by
    rw [hG.map_eq_gaussianReal, h0 v, hvar]
  have hV0 : V.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; linarith
  have hVc : (V.toNNReal : ℝ) = V := Real.coe_toNNReal _ (by linarith)
  have e : P.real {ω | x < X v ω ∧ X v ω ≤ y} = (gaussianReal 0 V.toNNReal).real (Ioc x y) := by
    rw [← hl, map_measureReal_apply (hm v) measurableSet_Ioc]; rfl
  rw [e, measureReal_def, gaussianReal_apply_eq_integral _ hV0,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ => gaussianPDFReal_nonneg _ _ _)]
  have hb : ∀ z ∈ Ioc x y, gaussianPDFReal 0 V.toNNReal z ≤ Real.exp (θ * y + θ ^ 2 * V / 2) := by
    intro z hz
    unfold gaussianPDFReal
    rw [hVc]
    have h2 : (√(2 * π * V))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      rw [Real.one_le_sqrt]
      nlinarith [Real.pi_gt_three]
    have h3 : Real.exp (-(z - 0) ^ 2 / (2 * V)) ≤ Real.exp (θ * y + θ ^ 2 * V / 2) := by
      refine Real.exp_le_exp.2 ?_
      rw [sub_zero, div_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg (z + θ * V), mul_le_mul_of_nonneg_left hz.2 hθ,
        mul_nonneg (mul_nonneg hθ (sub_nonneg.2 hz.2)) (by linarith : 0 ≤ V)]
    calc _ ≤ 1 * Real.exp (θ * y + θ ^ 2 * V / 2) :=
          mul_le_mul h2 h3 (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _
  calc ∫ z in Ioc x y, gaussianPDFReal 0 V.toNNReal z
      ≤ ∫ _ in Ioc x y, Real.exp (θ * y + θ ^ 2 * V / 2) :=
        setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
          (integrableOn_const (by simp)) measurableSet_Ioc hb
    _ = _ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxy]

end

end MoT.S03A1A
