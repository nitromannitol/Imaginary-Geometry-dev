import IGBlueprint.Lib.N24_3FinPath
import IGBlueprint.Lib.N9_4FinJnt

/-!
# Node 17.1: conditional laws on products

`given_of_joint`: conditional laws depend on the joint law only. `given_prod`, `given_fine`: conditional laws of a
function of independent and of conditionally sampled data. `pair_comm`: two independent disintegrated pairs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint

variable {Ω Ω' X X' Y Y' Z : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
  [MeasurableSpace X'] [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace Z]

theorem given_int {P : Measure Ω} {F : Ω → X} (hF : AEMeasurable F P) {κ : X → Measure Y}
    (hκ : AEMeasurable κ (P.map F)) {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ ω in F ⁻¹' A, κ (F ω) B ∂P = ∫⁻ x in A, κ x B ∂P.map F := by
  have h1 : AEMeasurable (fun x => κ x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable hκ
  have h2 := h1.restrict (s := A)
  rw [Measure.restrict_map_of_aemeasurable hF hA] at h2 ⊢
  exact (lintegral_map' h2 hF.restrict).symm

/-- **Conditional laws depend on the joint law only.** -/
theorem given_of_joint {P : Measure Ω} {P' : Measure Ω'} {F : Ω → X} {G : Ω → Y} {F' : Ω' → X} {G' : Ω' → Y}
    {κ : X → Measure Y} (h : Given P' F' G' κ) (hF : AEMeasurable F P) (hG : AEMeasurable G P)
    (hj : P.map (fun ω => (F ω, G ω)) = P'.map fun ω => (F' ω, G' ω)) : Given P F G κ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hm : P.map F = P'.map F' := by
    have := congrArg (fun μ => μ.map Prod.fst) hj
    rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hF.prodMk hG),
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (h1.prodMk h2)] at this
    exact this
  refine ⟨hF, hG, hm ▸ h3, hm ▸ h4, fun A B hA hB => ?_⟩
  have e : P {ω | F ω ∈ A ∧ G ω ∈ B} = P' {ω | F' ω ∈ A ∧ G' ω ∈ B} := by
    have := congrArg (fun μ => μ (A ×ˢ B)) hj
    rw [Measure.map_apply_of_aemeasurable (hF.prodMk hG) (hA.prod hB),
      Measure.map_apply_of_aemeasurable (h1.prodMk h2) (hA.prod hB)] at this
    exact this
  rw [e, h5 A B hA hB, given_int hF (hm ▸ h3) hA hB, given_int h1 h3 hA hB, hm]

/-- **A function of an independent sample.** -/
theorem given_prod {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {H : X × Y → Z} (hH : Measurable H) :
    Given (μ.prod ν) Prod.fst H fun x => ν.map fun y => H (x, y) := by
  have hHx : ∀ x, Measurable fun y => H (x, y) := fun x => hH.comp measurable_prodMk_left
  refine ⟨measurable_fst.aemeasurable, hH.aemeasurable, ?_, Eventually.of_forall fun x =>
    (Measure.isProbabilityMeasure_map_iff (hHx x).aemeasurable).2 inferInstance, fun A B hA hB => ?_⟩
  · refine Measurable.aemeasurable (Measure.measurable_of_measurable_coe _ fun s hs => ?_)
    have e : (fun x => (ν.map fun y => H (x, y)) s) = fun x => ν (Prod.mk x ⁻¹' (H ⁻¹' s)) :=
      funext fun x => Measure.map_apply (hHx x) hs
    rw [e]
    exact measurable_measure_prodMk_left (hH hs)
  · have hm : MeasurableSet {z : X × Y | z.1 ∈ A ∧ H z ∈ B} := (measurable_fst hA).inter (hH hB)
    have hΦ : Measurable fun x => ν (Prod.mk x ⁻¹' (H ⁻¹' B)) := measurable_measure_prodMk_left (hH hB)
    rw [Measure.prod_apply hm]
    have e1 : ∀ x, ν (Prod.mk x ⁻¹' {z : X × Y | z.1 ∈ A ∧ H z ∈ B}) =
        A.indicator (fun x => ν (Prod.mk x ⁻¹' (H ⁻¹' B))) x := by
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        congr 1; ext y; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      · rw [indicator_of_notMem hx, ← measure_empty (μ := ν)]
        congr 1; ext y; exact ⟨fun h => hx h.1, fun h => h.elim⟩
    simp_rw [e1]
    rw [lintegral_indicator hA]
    have e2 : (μ.prod ν).map Prod.fst = μ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h3 := setLIntegral_map (μ := μ.prod ν) hA hΦ measurable_fst
    rw [e2] at h3
    rw [h3]
    refine lintegral_congr fun z => ?_
    exact (Measure.map_apply (hHx z.1) hB).symm

/-- The kernel of a pair of independent samples. -/
def both (θ : Kernel X Y) (η : Kernel X' Y') : Kernel (X × X') (Y × Y') :=
  (θ.comap Prod.fst measurable_fst) ×ₖ (η.comap Prod.snd measurable_snd)

theorem both_apply (θ : Kernel X Y) [IsMarkovKernel θ] (η : Kernel X' Y') [IsMarkovKernel η] (x : X × X') :
    both θ η x = (θ x.1).prod (η x.2) := by
  rw [both, Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]

instance (θ : Kernel X Y) [IsMarkovKernel θ] (η : Kernel X' Y') [IsMarkovKernel η] :
    IsMarkovKernel (both θ η) := by unfold both; infer_instance

/-- **Two independent disintegrated pairs.** -/
theorem pair_comm (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure X') [IsProbabilityMeasure ν]
    (θ : Kernel X Y) [IsMarkovKernel θ] (η : Kernel X' Y') [IsMarkovKernel η] :
    (μ ⊗ₘ θ).prod (ν ⊗ₘ η) = ((μ.prod ν) ⊗ₘ both θ η).map
      fun w => ((w.1.1, w.2.1), (w.1.2, w.2.2)) := by
  have he : Measurable fun w : (X × X') × (Y × Y') => ((w.1.1, w.2.1), (w.1.2, w.2.2)) := by fun_prop
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply he (hs.prod ht), Measure.compProd_apply (he (hs.prod ht)), Measure.compProd_apply hs,
    Measure.compProd_apply ht, ← lintegral_prod_mul (Kernel.measurable_kernel_prodMk_left hs).aemeasurable
      (Kernel.measurable_kernel_prodMk_left ht).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [both_apply, ← Measure.prod_prod]
  rfl

/-- **A function of a conditional sample, given a faithful function of the condition.** -/
theorem given_fine {m : Measure X} [IsProbabilityMeasure m] (κ₁ : Kernel X Y) [IsMarkovKernel κ₁] {G : X × Y → Z}
    (hG : Measurable G) {Q : X → X'} (hQ : Measurable Q) {r : X' → X} (hr : Measurable r)
    (h : ∀ᵐ x ∂m, r (Q x) = x) :
    Given (m ⊗ₘ κ₁) (fun w => Q w.1) G fun a => (κ₁ (r a)).map fun y => G (r a, y) := by
  let κ : Kernel X' Z := ((Kernel.id ×ₖ κ₁).map G).comap r hr
  have hκ : ∀ a, κ a = (κ₁ (r a)).map fun y => G (r a, y) := by
    intro a
    show (((Kernel.id ×ₖ κ₁).map G).comap r hr) a = _
    rw [Kernel.comap_apply, Kernel.map_apply _ hG, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
      Measure.map_map hG measurable_prodMk_left]
    rfl
  have hk : IsMarkovKernel κ := by
    have : IsMarkovKernel ((Kernel.id ×ₖ κ₁).map G) := Kernel.IsMarkovKernel.map _ hG
    exact Kernel.IsMarkovKernel.comap _ hr
  have hQ1 : Measurable fun w : X × Y => Q w.1 := hQ.comp measurable_fst
  have h1 : Given (m ⊗ₘ κ₁) (fun w => Q w.1) G κ := by
    refine N24_3Fin.given_of_law hQ1.aemeasurable hG.aemeasurable κ ?_
    have e : (m ⊗ₘ κ₁).map (fun w => Q w.1) = m.map Q := by
      rw [← Function.comp_def Q Prod.fst, ← Measure.map_map hQ measurable_fst]
      congr 1
      exact Measure.fst_compProd m κ₁
    rw [e]
    have : IsProbabilityMeasure (m.map Q) := (Measure.isProbabilityMeasure_map_iff hQ.aemeasurable).2 inferInstance
    ext S hS
    rw [Measure.map_apply (hQ1.prodMk hG) hS, Measure.compProd_apply ((hQ1.prodMk hG) hS),
      Measure.compProd_apply hS, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) hQ]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with x hx
    have hGx : Measurable fun y => G (x, y) := hG.comp measurable_prodMk_left
    rw [hκ, hx, Measure.map_apply hGx (measurable_prodMk_left hS)]
    rfl
  have e : (fun a => (κ₁ (r a)).map fun y => G (r a, y)) = κ := funext fun a => (hκ a).symm
  rw [e]; exact h1

end IGBlueprint.Lib.N17_1Fin
