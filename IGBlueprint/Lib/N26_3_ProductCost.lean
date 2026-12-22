import IGBlueprint.Lib.N26_3_Types

/-! 26.3: the mean error of a product of predicted phases is the sum of the errors. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem product_cost {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} (hz : AEMeasurable Z P)
    {ι : Type} {s : Finset ι} {Y : ι → Ω → ℂ} {g : ι → X → ℂ} {d : ι → ℝ}
    (hm : ∀ i ∈ s, AEMeasurable (Y i) P)
    (hb : ∀ i ∈ s, ∀ᵐ x ∂P, ‖Y i x‖ ≤ 1)
    (hg : ∀ i ∈ s, Measurable (g i)) (hu : ∀ i ∈ s, ∀ z, ‖g i z‖ ≤ 1)
    (he : ∀ i ∈ s, (∫ x, ‖Y i x - g i (Z x)‖ ∂P) ≤ d i) :
    Measurable (fun z => ∏ i ∈ s, g i z) ∧ (∀ z, ‖∏ i ∈ s, g i z‖ ≤ 1) ∧
    (∫ x, ‖(∏ i ∈ s, Y i x) - ∏ i ∈ s, g i (Z x)‖ ∂P) ≤ ∑ i ∈ s, d i := by
  have hprod : ∀ (t : Finset ι) (a : ι → ℂ), (∀ i ∈ t, ‖a i‖ ≤ 1) → ‖∏ i ∈ t, a i‖ ≤ 1 :=
    fun t a ha => by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) ha
  have key : ∀ (t : Finset ι) (a b : ι → ℂ), (∀ i ∈ t, ‖a i‖ ≤ 1) → (∀ i ∈ t, ‖b i‖ ≤ 1) →
      ‖(∏ i ∈ t, a i) - ∏ i ∈ t, b i‖ ≤ ∑ i ∈ t, ‖a i - b i‖ := by
    intro t a b
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      intro ha hb'
      have ha' : ∀ j ∈ t, ‖a j‖ ≤ 1 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
      have hb'' : ∀ j ∈ t, ‖b j‖ ≤ 1 := fun j hj => hb' j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      have e : a i * ∏ j ∈ t, a j - b i * ∏ j ∈ t, b j =
          (a i - b i) * ∏ j ∈ t, a j + b i * ((∏ j ∈ t, a j) - ∏ j ∈ t, b j) := by ring
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hprod t a ha')
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hb' i (Finset.mem_insert_self i t))).trans
          (ih ha' hb'')
  refine ⟨Finset.measurable_prod s hg, fun z => hprod s _ (fun i hi => hu i hi z), ?_⟩
  have hae : ∀ᵐ x ∂P, ∀ i ∈ s, ‖Y i x‖ ≤ 1 := s.eventually_all.2 hb
  have hei : ∀ i ∈ s, Integrable (fun x => ‖Y i x - g i (Z x)‖) P := fun i hi => by
    refine Integrable.of_bound
      ((hm i hi).sub ((hg i hi).comp_aemeasurable hz)).norm.aestronglyMeasurable 2 ?_
    filter_upwards [hb i hi] with x hx
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by linarith [hu i hi (Z x)])
  have hYm : AEMeasurable (fun x => ∏ i ∈ s, Y i x) P :=
    (Finset.aemeasurable_prod s hm).congr (ae_of_all _ fun x => Finset.prod_apply x s Y)
  have hGm : AEMeasurable (fun x => ∏ i ∈ s, g i (Z x)) P :=
    (Finset.measurable_prod s hg).comp_aemeasurable hz
  have hti : Integrable (fun x => ‖(∏ i ∈ s, Y i x) - ∏ i ∈ s, g i (Z x)‖) P := by
    refine Integrable.of_bound (hYm.sub hGm).norm.aestronglyMeasurable 2 ?_
    filter_upwards [hae] with x hx
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [hprod s (fun i => Y i x) hx, hprod s (fun i => g i (Z x)) (fun i hi => hu i hi _)])
  calc ∫ x, ‖(∏ i ∈ s, Y i x) - ∏ i ∈ s, g i (Z x)‖ ∂P
      ≤ ∫ x, ∑ i ∈ s, ‖Y i x - g i (Z x)‖ ∂P :=
        integral_mono_ae hti (integrable_finsetSum s hei)
          (hae.mono fun x hx => key s _ _ hx (fun i hi => hu i hi _))
    _ = ∑ i ∈ s, ∫ x, ‖Y i x - g i (Z x)‖ ∂P := integral_finsetSum s hei
    _ ≤ ∑ i ∈ s, d i := Finset.sum_le_sum he

end IGBlueprint.Lib.N26_3
