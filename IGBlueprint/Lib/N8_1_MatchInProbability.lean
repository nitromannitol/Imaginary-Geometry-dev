import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N8_1_MatchUniform
import IGBlueprint.Lib.N8_1_VanishingSections

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem

/-- Matched sequential convergence with vanishing matching loss gives convergence in probability. -/
theorem MatchInProbability {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Nonempty Z] [StandardBorelSpace Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure Y} {J : ℕ → Measure (X × Y)} (hj : ∀ n, Coupling (J n) μ (ν n))
    {encode : Y → Z} {read : Z → Y} (he : Measurable encode) (hr : Measurable read)
    (hid : ∀ n, ∀ᵐ y ∂ν n, read (encode y) = y)
    {f : X → ℝ} {g : ℕ → Y → ℝ} (hf : Measurable f) (hg : ∀ n, Measurable (g n))
    {R : ℕ → X → Y → Prop}
    (hloss : Tendsto (fun n => J n {p | ¬ R n p.1 p.2}) atTop (𝓝 0))
    (hseq : ∀ᵐ x ∂μ, ∀ (m : ℕ → ℕ), Tendsto m atTop atTop → ∀ y : ℕ → Y,
      (∀ j, R (m j) x (y j)) → Tendsto (fun j => g (m j) (y j)) atTop (𝓝 (f x))) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => J n {p | δ ≤ |g n p.2 - f p.1|}) atTop (𝓝 0) := by
  let D : ℕ → Set (X × Y) := fun n => {p | δ ≤ |g n p.2 - f p.1|}
  have hD : ∀ n, MeasurableSet (D n) := fun n => measurableSet_le measurable_const
    (continuous_abs.measurable.comp (((hg n).comp measurable_snd).sub (hf.comp measurable_fst)))
  let U : ℕ → Set (X × Y) := fun n => toMeasurable (J n) {p | ¬ R n p.1 p.2}
  have hA : Tendsto (fun n => J n (D n \ U n)) atTop (𝓝 0) := by
    refine VanishingSections hj he hr hid (fun n => (hD n).diff (measurableSet_toMeasurable _ _)) ?_
    filter_upwards [hseq] with x hx
    filter_upwards [MatchUniform hx hδ] with n hn y hy
    have hR : R n x y := by
      by_contra h
      exact hy.2 (subset_toMeasurable _ _ h)
    exact absurd hy.1 (not_le.mpr (hn y hR))
  have hs : Tendsto (fun n => J n (D n \ U n) + J n {p | ¬ R n p.1 p.2}) atTop (𝓝 0) := by
    simpa using hA.add hloss
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
    (fun n => ?_)
  calc J n (D n) ≤ J n ((D n \ U n) ∪ U n) :=
        measure_mono (by rw [Set.diff_union_self]; exact Set.subset_union_left)
    _ ≤ J n (D n \ U n) + J n (U n) := measure_union_le _ _
    _ = J n (D n \ U n) + J n {p | ¬ R n p.1 p.2} := by rw [measure_toMeasurable]

end IGBlueprint.Lib.N8_1StageAlign
