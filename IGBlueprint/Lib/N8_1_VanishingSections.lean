import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem

/-- Couplings with a fixed first marginal give vanishing mass to sets whose sections are
eventually empty. -/
theorem VanishingSections {X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    [Nonempty Z] [StandardBorelSpace Z] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure Y} {J : ℕ → Measure (X × Y)} (hj : ∀ n, Coupling (J n) μ (ν n))
    {encode : Y → Z} {read : Z → Y} (he : Measurable encode) (hr : Measurable read)
    (hid : ∀ n, ∀ᵐ y ∂ν n, read (encode y) = y)
    {A : ℕ → Set (X × Y)} (ha : ∀ n, MeasurableSet (A n))
    (hs : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, ∀ y, (x,y) ∉ A n) :
    Tendsto (fun n => J n (A n)) atTop (𝓝 0) := by
  have hJ : ∀ n, IsProbabilityMeasure (J n) := fun n => by
    have : IsProbabilityMeasure ((J n).map Prod.fst) := by rw [(hj n).1]; infer_instance
    exact (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mp this
  let K : ℕ → Kernel X Z := fun n => condDistrib (encode ∘ Prod.snd) Prod.fst (J n)
  let B : ℕ → Set (X × Z) := fun n => {p | (p.1, read p.2) ∈ A n}
  have hB : ∀ n, MeasurableSet (B n) := fun n =>
    (ha n).preimage (measurable_fst.prodMk (hr.comp measurable_snd))
  have heq : ∀ n, J n (A n) = ∫⁻ x, K n x (Prod.mk x ⁻¹' B n) ∂μ := by
    intro n
    have hpush : μ ⊗ₘ K n = (J n).map (fun p => (p.1, encode p.2)) := by
      have h := compProd_map_condDistrib (μ := J n) (X := Prod.fst) (Y := encode ∘ Prod.snd)
        measurable_fst.aemeasurable (he.comp measurable_snd).aemeasurable
      rwa [(hj n).1] at h
    have hm : Measurable (fun p : X × Y => (p.1, encode p.2)) :=
      measurable_fst.prodMk (he.comp measurable_snd)
    rw [← Measure.compProd_apply (hB n), hpush, Measure.map_apply hm (hB n)]
    refine measure_congr ?_
    have hid' : ∀ᵐ p ∂J n, read (encode p.2) = p.2 := by
      have h := hid n
      rw [← (hj n).2] at h
      exact ae_of_ae_map measurable_snd.aemeasurable h
    filter_upwards [hid'] with p hp
    refine propext ?_
    show p ∈ A n ↔ (p.1, read (encode p.2)) ∈ A n
    rw [hp]
  rw [funext heq]
  have h0 : Tendsto (fun n => ∫⁻ x, K n x (Prod.mk x ⁻¹' B n) ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun n => Kernel.measurable_kernel_prodMk_left (hB n))
      (fun n => ae_of_all _ fun x => prob_le_one) (by simp) ?_
    filter_upwards [hs] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hx] with n hn
    have h : Prod.mk x ⁻¹' B n = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hn (read z) hz
    rw [h, measure_empty]
  simpa using h0

end IGBlueprint.Lib.N8_1StageAlign
