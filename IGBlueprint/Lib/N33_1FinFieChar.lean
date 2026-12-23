import IGBlueprint.Lib.N25_1FinCom
import LQGMetric.Papers.GM.S2.SpatialIndepZB

/-!
# Node 33.1, the field of a filling chord: a variable without conditional variance

`eq_condExp`: a unit complex variable agrees with its conditional mean where that mean has modulus one. `known_unit`: if almost
surely one of the conditional means given `G n` has modulus one, the variable is known from the `G n`. `known_real`: the same
for a real variable, by its characters. `green_zero`: the Green form of a window vanishes on tests which vanish there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal ComplexConjugate

namespace IGBlueprint.Lib.N33_1FinFie

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N25_1Fin (Com com_le_com known_congr measurable_com_congr)

/-- The Green form of an open set vanishes on tests which vanish there. -/
theorem green_zero {A : Set ℂ} (hA : IsOpen A) {φ : ℂ → ℝ} (h : ∀ z ∈ A, φ z = 0) : greenCov A φ φ = 0 := by
  have a := LQGMetric.GM.testMeasPos_eq_zero_of_eqOn hA.measurableSet h
  have b := LQGMetric.GM.testMeasNeg_eq_zero_of_eqOn hA.measurableSet h
  have key : ∀ {μ ν : Measure ℂ}, μ A = 0 → ν A = 0 → QuantumZipper.dualCov A (QuantumZipper.zeroSpace A) μ ν = 0 := by
    intro μ ν h1 h2
    have h3 : (μ + ν) A = 0 := by rw [Measure.add_apply, h1, h2, add_zero]
    unfold QuantumZipper.dualCov
    rw [LQGMetric.GM.dualNormSq_eq_zero_of_measure_eq_zero h1, LQGMetric.GM.dualNormSq_eq_zero_of_measure_eq_zero h2,
      LQGMetric.GM.dualNormSq_eq_zero_of_measure_eq_zero h3]
    simp
  show QuantumZipper.zeroGFFTestCov A φ φ = 0
  unfold QuantumZipper.zeroGFFTestCov
  rw [key a a, key a b, key b a, key b b]
  simp

variable {Ω : Type} {m L : MeasurableSpace Ω} {G : ℕ → MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- **Where the conditional mean has modulus one, there is nothing random left.** -/
theorem eq_condExp [IsProbabilityMeasure P] (hm : m ≤ mΩ) {Z : Ω → ℂ} (hZ : AEStronglyMeasurable Z P)
    (h1 : ∀ x, ‖Z x‖ = 1) : ∀ᵐ x ∂P, ‖(P[Z | m]) x‖ = 1 → Z x = (P[Z | m]) x := by
  set Y := P[Z | m] with hY
  have hYm : StronglyMeasurable[m] Y := stronglyMeasurable_condExp
  set A : Set Ω := {x | ‖Y x‖ = 1} with hA
  have hAm : MeasurableSet[m] A := hYm.norm.measurable (measurableSet_singleton 1)
  set g : Ω → ℂ := A.indicator fun x => conj (Y x) with hg
  have hgm : StronglyMeasurable[m] g :=
    (Complex.continuous_conj.comp_stronglyMeasurable hYm).indicator hAm
  have hg1 : ∀ x, ‖g x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ A
    · rw [hg, indicator_of_mem hx, RCLike.norm_conj]; exact le_of_eq hx
    · rw [hg, indicator_of_notMem hx, norm_zero]; exact zero_le_one
  have iZ : Integrable Z P := Integrable.of_bound hZ 1 (ae_of_all _ fun x => (h1 x).le)
  have iY : Integrable Y P := integrable_condExp
  have hgs : AEStronglyMeasurable g P := (hgm.mono hm).aestronglyMeasurable
  have igZ : Integrable (fun x => g x * Z x) P := iZ.bdd_mul hgs (ae_of_all _ hg1)
  have igY : Integrable (fun x => g x * Y x) P := iY.bdd_mul hgs (ae_of_all _ hg1)
  have e1 := condExp_bilin_of_stronglyMeasurable_left (μ := P) (ContinuousLinearMap.mul ℝ ℂ) (m := m) hgm
    (g := Z) igZ iZ
  have e2 : ∫ x, g x * Z x ∂P = ∫ x, g x * Y x ∂P := by
    rw [← integral_condExp hm (f := fun x => g x * Z x)]
    exact integral_congr_ae e1
  have e3 : ∫ x, (g x * Y x - g x * Z x).re ∂P = 0 := by
    have := integral_re (igY.sub igZ)
    refine this.trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub igY igZ, e2, sub_self]; rfl
  have hin : ∀ x ∈ A, (g x * Y x - g x * Z x).re = 1 - (conj (Y x) * Z x).re := fun x hx => by
    have h2 : conj (Y x) * Y x = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖Y x‖ = 1 from hx]; simp
    rw [hg, indicator_of_mem hx, h2]; simp
  have hle : ∀ x ∈ A, (conj (Y x) * Z x).re ≤ 1 := fun x hx => by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, h1 x, show ‖Y x‖ = 1 from hx, one_mul]
  have e4 := (integral_eq_zero_iff_of_nonneg (f := fun x => (g x * Y x - g x * Z x).re) (μ := P) (fun x => by
    show 0 ≤ (g x * Y x - g x * Z x).re
    by_cases hx : x ∈ A
    · rw [hin x hx]; linarith [hle x hx]
    · rw [hg, indicator_of_notMem hx]; simp) (igY.sub igZ).re).1 e3
  filter_upwards [e4] with x hx hxA
  have h2 : (conj (Y x) * Z x).re = 1 := by
    have h3 : (g x * Y x - g x * Z x).re = 0 := hx
    rw [hin x hxA] at h3; linarith
  have h4 : (Z x).re * (Z x).re + (Z x).im * (Z x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1 x]; norm_num
  have h5 : (Y x).re * (Y x).re + (Y x).im * (Y x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hxA]; norm_num
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h2
  have h6 : ((Z x).re - (Y x).re) ^ 2 + ((Z x).im - (Y x).im) ^ 2 = 0 := by nlinarith
  refine Complex.ext ?_ ?_ <;> nlinarith [sq_nonneg ((Z x).re - (Y x).re), sq_nonneg ((Z x).im - (Y x).im)]

/-- **A unit variable is known if almost surely one of its conditional means has modulus one.** -/
theorem known_unit [IsProbabilityMeasure P] (hG : ∀ n, G n ≤ mΩ) (hL : ∀ n, G n ≤ Com L P)
    {Z : Ω → ℂ} (hZ : AEStronglyMeasurable Z P) (h1 : ∀ x, ‖Z x‖ = 1) (h : ∀ᵐ x ∂P, ∃ n, ‖(P[Z | G n]) x‖ = 1) :
    Measurable[Com L P] Z := fun B hB => by
  have hm : ∀ n, Measurable[Com L P] (P[Z | G n]) := fun n =>
    (stronglyMeasurable_condExp (m := G n)).measurable.mono (hL n) le_rfl
  refine known_congr (B := ⋃ n, {x | ‖(P[Z | G n]) x‖ = 1} ∩ (P[Z | G n]) ⁻¹' B) ?_
    (@MeasurableSet.iUnion Ω ℕ (Com L P) _ _ fun n => @MeasurableSet.inter Ω (Com L P) _ _
      ((continuous_norm.measurable.comp (hm n)) (measurableSet_singleton 1)) (hm n hB))
  filter_upwards [h, ae_all_iff.2 fun n => eq_condExp (P := P) (hG n) hZ h1] with x h2 h3
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := h2
    exact mem_iUnion.2 ⟨n, hn, by show (P[Z | G n]) x ∈ B; rw [← h3 n hn]; exact hx⟩
  · intro hx
    obtain ⟨n, hn, hn'⟩ := mem_iUnion.1 hx
    show Z x ∈ B
    rw [h3 n hn]; exact hn'

/-- **A real variable is known if its small characters are.** -/
theorem known_real {y : Ω → ℝ}
    (h : ∀ k : ℕ, Measurable[Com L P] fun x => cis (((k : ℝ) + 1)⁻¹ * y x)) : Measurable[Com L P] y := by
  refine @measurable_of_tendsto_metrizable Ω ℝ (Com L P) _ _ _ _ (fun (k : ℕ) x => ((k : ℝ) + 1) *
    (cis (((k : ℝ) + 1)⁻¹ * y x)).im) y (fun k => ?_) ?_
  · exact (measurable_const_mul ((k : ℝ) + 1)).comp (Complex.measurable_im.comp (h k))
  · refine tendsto_pi_nhds.2 fun x => ?_
    have e : ∀ k : ℕ, (cis (((k : ℝ) + 1)⁻¹ * y x)).im = Real.sin (((k : ℝ) + 1)⁻¹ * y x) := fun k => by
      unfold cis; exact Complex.exp_ofReal_mul_I_im _
    simp only [e]
    have h1 : HasDerivAt (fun t : ℝ => Real.sin (t * y x)) (y x) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (y x)).sin
      simpa using this
    have h2 := h1.tendsto_slope_zero_right
    have h3 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
      · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · show (0 : ℝ) < ((k : ℝ) + 1)⁻¹
        positivity
    refine (h2.comp h3).congr fun k => ?_
    simp

end IGBlueprint.Lib.N33_1FinFie
