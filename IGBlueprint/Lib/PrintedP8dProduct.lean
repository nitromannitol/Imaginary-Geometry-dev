import IGBlueprint.Lib.N28_2FinNoise

/-!
# Countably many conditionally independent samples on one space
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.PrintedP8d

/-- Kernels indexed by a countable set are sampled independently over a common variable. -/
theorem exists_product_ext {W : Type} [MeasurableSpace W] {ι : Type} [Countable ι]
    {X : ι → Type} [∀ i, MeasurableSpace (X i)] (J₀ : Measure W) [IsProbabilityMeasure J₀]
    (κ : ∀ i, Kernel W (X i)) [∀ i, IsMarkovKernel (κ i)] :
    ∃ J : Measure (W × ∀ i, X i), IsProbabilityMeasure J ∧ J.map Prod.fst = J₀ ∧
      (∀ i, J.map (fun e => (e.1, e.2 i)) = J₀ ⊗ₘ κ i) ∧
      ∀ q : W × (∀ i, X i) → Prop, (∀ᵐ e ∂J, q e) → ∀ᵐ x ∂J₀, ∃ y, q (x, y) := by
  have hm : Measurable fun x => Measure.infinitePi fun i => κ i x := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (generateFrom_squareCylinders (α := X)).symm
      (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
        fun _ => MeasurableSet.univ) ?_
    rintro S ⟨s, t, ht, rfl⟩
    have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (mem_univ i)
    have e : (fun x => Measure.infinitePi (fun i => κ i x) ((s : Set ι).pi t))
        = fun x => ∏ i ∈ s, κ i x (t i) :=
      funext fun x => Measure.infinitePi_pi _ fun i _ => ht' i
    rw [e]
    exact Finset.measurable_prod s fun i _ => (κ i).measurable_coe (ht' i)
  set K : Kernel W (∀ i, X i) := ⟨fun x => Measure.infinitePi fun i => κ i x, hm⟩ with hK
  have : IsMarkovKernel K := ⟨fun x => by
    show IsProbabilityMeasure (Measure.infinitePi fun i => κ i x)
    infer_instance⟩
  have h1 : (J₀ ⊗ₘ K).map Prod.fst = J₀ := Measure.fst_compProd J₀ K
  refine ⟨J₀ ⊗ₘ K, inferInstance, h1, fun i => ?_, fun q hq => ?_⟩
  · have hf : Measurable fun e : W × (∀ i, X i) => (e.1, e.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hf hA, Measure.compProd_apply (hf hA), Measure.compProd_apply hA]
    refine lintegral_congr fun x => ?_
    have e : K x = Measure.infinitePi fun i => κ i x := rfl
    have h2 := Measure.infinitePi_map_eval (μ := fun i => κ i x) i
    rw [e, ← h2, Measure.map_apply (measurable_pi_apply i) (measurable_prodMk_left hA)]
    rfl
  · filter_upwards [Measure.ae_ae_of_ae_compProd hq] with x hx
    have : IsProbabilityMeasure (K x) := IsMarkovKernel.isProbabilityMeasure x
    exact hx.exists

end IGBlueprint.PrintedP8d
