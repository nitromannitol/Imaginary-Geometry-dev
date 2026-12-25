import MoT.POIAC
import MoT.SrfPoisson

/-!
# 4.J0: the explicit sample is a Poisson process

`poissonSample μ` takes from each finite piece `sfiniteSeq μ i` of `μ` a Poisson number of independent points; `samplePoints` lists the points by
`Nat.unpair`. So the point measure of the list is the sum of the pieces of `POIA.isPoisson_sample`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S04J0

variable {X : Type} [MeasurableSpace X]

/-- The total mass times the normalized measure is the measure. -/
theorem smul_prb [Inhabited X] (m : Measure X) [IsFiniteMeasure m] : (((m univ).toNNReal : ℝ≥0) : ℝ≥0∞) • prb m = m := by
  rw [ENNReal.coe_toNNReal (measure_ne_top _ _), prb]
  split_ifs with h
  · have h0 : m univ = 0 := h.resolve_right (measure_ne_top _ _)
    rw [h0, zero_smul, Measure.measure_univ_eq_zero.1 h0]
  · push Not at h
    rw [smul_smul, ENNReal.mul_inv_cancel h.1 h.2, one_smul]

/-- A function on `Option X` is measurable if it is on `X`. -/
theorem measurable_elim {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] (c : Z) {f : Y → Z} (hf : Measurable f) :
    Measurable fun o : Option Y => o.elim c f := by
  intro B hB
  have h : (fun o : Option Y => o.elim c f) ⁻¹' B = some '' (f ⁻¹' B) ∪ ({none} ∩ {_o | c ∈ B}) := by
    ext o
    cases o <;> simp
  rw [h]
  exact (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hB, rfl⟩)).union
    ((MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).inter (MeasurableSet.const _))

/-- The value of the point measure on a measurable set. -/
theorem pointMeasure_apply (r : ℕ → Option X) {A : Set X} (hA : MeasurableSet A) :
    pointMeasure r A = ∑' n, (r n).elim 0 (A.indicator 1) := by
  rw [pointMeasure, Measure.sum_apply _ hA]
  refine tsum_congr fun n => ?_
  cases r n <;> simp [Measure.dirac_apply' _ hA]

/-- The integral against the point measure is the sum over the listed points. -/
theorem lintegral_pointMeasure (r : ℕ → Option X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂pointMeasure r = ∑' n, (r n).elim 0 f := by
  rw [pointMeasure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  cases r n <;> simp [lintegral_dirac' _ hf]

/-- The point measure is a measurable function of the list. -/
theorem measurable_pointMeasure : Measurable (pointMeasure : (ℕ → Option X) → Measure X) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [pointMeasure_apply _ hA]
  refine Measurable.tsum fun n => ?_
  have h : Measurable fun o : Option X => o.elim (0 : ℝ≥0∞) (A.indicator 1) :=
    measurable_elim 0 (measurable_one.indicator hA)
  exact h.comp (measurable_pi_apply n)

/-- The point measure of the sample is the sum of the pieces of the construction in `POIAC`. -/
theorem pointMeasure_samplePoints (ω : PoissonSample X) :
    pointMeasure (samplePoints ω) = Measure.sum fun i => POIA.piece (ω i) := by
  ext A hA
  rw [pointMeasure_apply _ hA, Measure.sum_apply _ hA]
  simp only [POIA.piece, Measure.sum_apply _ hA]
  rw [← ENNReal.tsum_prod, ← Nat.pairEquiv.symm.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [samplePoints, Nat.pairEquiv_symm_apply]
  split_ifs <;> simp [Measure.dirac_apply' _ hA]

/-- **4.J0.** The point measure of the explicit sample is a Poisson process of intensity `μ`. -/
theorem isPoisson_poissonSeq [Inhabited X] (μ : Measure X) [SigmaFinite μ] : Lev.IsPoisson pointMeasure μ (poissonSeq μ) := by
  have h := POIA.isPoisson_sample (fun i => (sfiniteSeq μ i univ).toNNReal) fun i => prb (sfiniteSeq μ i)
  simp_rw [smul_prb, sum_sfiniteSeq] at h
  refine POIA.of_identDistrib h ⟨POIA.measurable_sample.aemeasurable, measurable_pointMeasure.aemeasurable, ?_⟩
  rw [poissonSeq, Measure.map_map measurable_pointMeasure measurable_samplePoints]
  exact congrArg (fun F => Measure.map F _) (funext fun ω => (pointMeasure_samplePoints ω).symm)

end MoT.S04J0
