import IGBlueprint.Lib.N15_1Repeat
import InteractingSLE.Foundations.Measure.AnalyticUniversal

/-! Project a Borel set of sample/time pairs to detect multiple visits. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N15_1
open IGBlueprint InteractingSLE

variable {Ω : Type} [MeasurableSpace Ω] {ι κ : Type} [Countable ι] [Countable κ]

theorem closed_code_graph {F : Ω → ι → ℂ} (hF : ∀ i, Measurable fun ω => F ω i)
    {C : Ω → Set ℂ} (hC : ∀ ω, C ω = closure (range (F ω))) {Z : Ω → ℂ}
    (hZ : Measurable Z) : MeasurableSet {ω | Z ω ∈ C ω} := by
  simp only [hC, Metric.mem_closure_range_iff_nat, ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i =>
    measurableSet_lt (hZ.dist (hF i)) measurable_const

theorem nullMeasurableSet_repeated [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {F : Ω → ι → ℂ} {G : Ω → κ → ℂ}
    (hF : ∀ i, Measurable fun ω => F ω i) (hG : ∀ i, Measurable fun ω => G ω i)
    {R L : Ω → Set ℂ} (hR : ∀ ω, R ω = closure (range (F ω)))
    (hL : ∀ ω, L ω = closure (range (G ω)))
    {γ : Ω → ℝ≥0 → ℂ} (hc : ∀ ω, Continuous (γ ω)) (hm : ∀ t, Measurable fun ω => γ ω t) :
    NullMeasurableSet {ω | RepeatedCommon (R ω) (L ω) (γ ω)} P := by
  have hu : Measurable (Function.uncurry fun t ω => γ ω t) :=
    measurable_uncurry_of_continuous_of_measurable hc hm
  let S := {p : Ω × (ℝ≥0 × ℝ≥0) | p.2.1 < p.2.2 ∧ γ p.1 p.2.1 ≠ 0 ∧ γ p.1 p.2.2 ≠ 0 ∧
    -(γ p.1 p.2.1)⁻¹ = -(γ p.1 p.2.2)⁻¹ ∧ -(γ p.1 p.2.1)⁻¹ ∈ R p.1 ∧ -(γ p.1 p.2.1)⁻¹ ∈ L p.1}
  refine nullMeasurableSet_setOf_exists (S := S) ?_ P
  have ht : Measurable fun p : Ω × (ℝ≥0 × ℝ≥0) => p.2.1 := measurable_fst.comp measurable_snd
  have hs : Measurable fun p : Ω × (ℝ≥0 × ℝ≥0) => p.2.2 := measurable_snd.comp measurable_snd
  have h₁ : Measurable fun p : Ω × (ℝ≥0 × ℝ≥0) => γ p.1 p.2.1 := hu.comp (ht.prodMk measurable_fst)
  have h₂ : Measurable fun p : Ω × (ℝ≥0 × ℝ≥0) => γ p.1 p.2.2 := hu.comp (hs.prodMk measurable_fst)
  have h₁' := h₁.inv.neg
  have h₂' := h₂.inv.neg
  exact (measurableSet_lt ht hs).inter ((measurableSet_eq_fun h₁ measurable_const).compl.inter
    ((measurableSet_eq_fun h₂ measurable_const).compl.inter ((measurableSet_eq_fun h₁' h₂').inter
      ((closed_code_graph (F := F ∘ Prod.fst) (fun i => (hF i).comp measurable_fst)
        (C := R ∘ Prod.fst) (fun p => hR p.1) h₁').inter
       (closed_code_graph (F := G ∘ Prod.fst) (fun i => (hG i).comp measurable_fst)
        (C := L ∘ Prod.fst) (fun p => hL p.1) h₁')))))

end IGBlueprint.Lib.N15_1
