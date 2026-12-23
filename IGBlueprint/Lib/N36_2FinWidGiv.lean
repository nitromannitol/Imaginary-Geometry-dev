import IGBlueprint.Lib.N17_1FinJoint
import IGBlueprint.Lib.N24_3FinPath
import IGBlueprint.Lib.N73_1FinTwo
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.RMkGiven
import IGBlueprint.Lib.N14_1Given
import IGBlueprint.Lib.N37_3Resid

/-!
# Node 36.2, step `WideStep`: conditional laws

`given_pair`: the conditional product law of two variables. `given_push'`: a function of the condition and an independent variable.
`given_turn`: the condition may be replaced by a variable which determines it and is determined by it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint

variable {Ω X X' Y Y' : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y] [MeasurableSpace Y']
  {P : Measure Ω}

/-- An independent variable is independent of each function of the condition. -/
theorem given_less {μ : Measure Y} [IsProbabilityMeasure μ] {A : Ω → X} {G : Ω → Y} (h : Given P A G fun _ => μ) {g : X → X'}
    (hg : Measurable g) : Given P (fun x => g (A x)) G fun _ => μ :=
  ⟨hg.comp_aemeasurable h.1, h.2.1, aemeasurable_const, Eventually.of_forall fun _ => inferInstance,
    fun S B hS hB => h.2.2.2.2 (g ⁻¹' S) B (hg hS) hB⟩

theorem law_const {μ : Measure Y} [IsProbabilityMeasure μ] [IsFiniteMeasure P] {A : Ω → X} {G : Ω → Y}
    (h : Given P A G fun _ => μ) : P.map (fun x => (A x, G x)) = (P.map A).prod μ := by
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.map_apply_of_aemeasurable (h.1.prodMk h.2.1) (hs.prod ht), Measure.map_apply_of_aemeasurable h.1 hs]
  have h1 := h.2.2.2.2 s t hs ht
  rw [lintegral_const, Measure.restrict_apply_univ] at h1
  rw [mul_comm]; exact h1

/-- **A function of the condition and an independent variable.** -/
theorem given_push' {μ : Measure Y} [IsProbabilityMeasure μ] [IsFiniteMeasure P] {A : Ω → X} {G : Ω → Y}
    (h : Given P A G fun _ => μ) {H : X → Y → Y'} (hH : AEMeasurable (Function.uncurry H) ((P.map A).prod μ)) :
    Given P A (fun x => H (A x) (G x)) fun a => μ.map (H a) := by
  have hl := law_const h
  obtain ⟨H₀, hm, h3⟩ := hH
  have hm1 : ∀ a, Measurable fun y => H₀ (a, y) := fun a => hm.comp measurable_prodMk_left
  have h4 : ∀ᵐ x ∂P, Function.uncurry H (A x, G x) = H₀ (A x, G x) :=
    ae_of_ae_map (h.1.prodMk h.2.1) (by rw [hl]; exact h3)
  have hK : Measurable fun a => μ.map fun y => H₀ (a, y) := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    rw [show (fun a => (μ.map fun y => H₀ (a, y)) s) = fun a => μ (Prod.mk a ⁻¹' (H₀ ⁻¹' s)) from
      funext fun a => Measure.map_apply (hm1 a) hs]
    exact measurable_measure_prodMk_left (hm hs)
  have key : Given P A (fun x => H₀ (A x, G x)) fun a => μ.map fun y => H₀ (a, y) := by
    refine ⟨h.1, hm.comp_aemeasurable (h.1.prodMk h.2.1), hK.aemeasurable, Eventually.of_forall fun a =>
      (Measure.isProbabilityMeasure_map_iff (hm1 a).aemeasurable).2 inferInstance, fun S B hS hB => ?_⟩
    have hT : MeasurableSet {q : X × Y | q.1 ∈ S ∧ H₀ q ∈ B} := (measurable_fst hS).inter (hm hB)
    have e1 : P {x | A x ∈ S ∧ H₀ (A x, G x) ∈ B} = (P.map A).prod μ {q : X × Y | q.1 ∈ S ∧ H₀ q ∈ B} := by
      rw [← hl, Measure.map_apply_of_aemeasurable (h.1.prodMk h.2.1) hT]; rfl
    have e2 : ∀ a, μ (Prod.mk a ⁻¹' {q : X × Y | q.1 ∈ S ∧ H₀ q ∈ B}) = S.indicator (fun a => (μ.map fun y => H₀ (a, y)) B) a := by
      intro a
      by_cases ha : a ∈ S
      · rw [indicator_of_mem ha, Measure.map_apply (hm1 a) hB]
        congr 1; ext y; exact ⟨fun h => h.2, fun h => ⟨ha, h⟩⟩
      · rw [indicator_of_notMem ha, ← measure_empty (μ := μ)]
        congr 1; ext y; exact ⟨fun h => ha h.1, fun h => h.elim⟩
    rw [e1, Measure.prod_apply hT, lintegral_congr e2, lintegral_indicator hS, Measure.restrict_map_of_aemeasurable h.1 hS]
    exact lintegral_map' ((Measure.measurable_coe hB).comp hK).aemeasurable (h.1.mono_measure Measure.restrict_le_self)
  refine N14_1.given_kernel_congr (RMk.given_congr key (Eventually.of_forall fun _ => rfl) (h4.mono fun _ h => h.symm)) ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h3] with a ha
  exact Measure.map_congr (ha.mono fun y h => h.symm)

/-- **A disintegration on each piece of a cover.** The pieces are events of the condition. -/
theorem given_cover [Nonempty Y] [IsFiniteMeasure P] {Z : Ω → X} {G : Ω → Y} {K : X → Measure Y} {E : ℕ → Set Ω} {A : ℕ → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (hE : ∀ j, NullMeasurableSet (E j) P) (hEA : ∀ j, ∀ᵐ x ∂P, x ∈ E j ↔ Z x ∈ A j)
    (hcov : ∀ᵐ x ∂P, ∃ j, x ∈ E j) (h : ∀ j, Given (P.restrict (E j)) Z G K) : Given P Z G K := by
  classical
  choose κ hκ hκe _ using fun j => N1_1.map_pair_eq_compProd (h j)
  have y₀ : Y := Classical.arbitrary Y
  let D := disjointed A
  let M : X → Measure Y := fun x => if hx : ∃ j, x ∈ D j then κ hx.choose x else Measure.dirac y₀
  have hM : ∀ j x, x ∈ D j → κ j x = M x := fun j x hx => by
    have he : ∃ j, x ∈ D j := ⟨j, hx⟩
    have e : he.choose = j := by
      by_contra hc
      exact Set.disjoint_left.1 (disjoint_disjointed A hc) he.choose_spec hx
    show _ = if hx : ∃ j, x ∈ D j then κ hx.choose x else Measure.dirac y₀
    rw [dite_eq_left he, e]
  have hMp : ∀ x, IsProbabilityMeasure (M x) := fun x => by
    show IsProbabilityMeasure (if hx : ∃ j, x ∈ D j then κ hx.choose x else Measure.dirac y₀)
    split_ifs <;> infer_instance
  have h1 : Given P Z G M := N37_3Rs.given_of_cover_indexed (Kj := fun j x => κ j x) hMp hA hE hEA hcov (fun j x hx => hM j x hx)
    fun j => N14_1.given_kernel_congr (h j) ((hκe j).mono fun _ h => h.symm)
  refine N14_1.given_kernel_congr h1 ?_
  have hZ := h1.1
  have hc : ∀ᵐ x ∂P.map Z, x ∈ ⋃ j, D j := by
    have hm : MeasurableSet (⋃ j, D j) := MeasurableSet.iUnion fun j => MeasurableSet.disjointed hA j
    refine (ae_map_iff hZ hm).2 ?_
    filter_upwards [hcov, ae_all_iff.2 hEA] with x ⟨j, hj⟩ e
    show Z x ∈ ⋃ j, disjointed A j
    rw [iUnion_disjointed]
    exact mem_iUnion.2 ⟨j, (e j).1 hj⟩
  have hr : ∀ j, ∀ᵐ x ∂P.map Z, x ∈ A j → κ j x = K x := fun j => by
    have e1 : (P.restrict (E j)).map Z = (P.map Z).restrict (A j) := by
      rw [Measure.restrict_map_of_aemeasurable hZ (hA j)]
      exact congrArg (fun m => Measure.map Z m) (Measure.restrict_congr_set ((hEA j).mono fun x hx => propext hx))
    have e2 := hκe j
    rw [e1] at e2
    exact (ae_restrict_iff' (hA j)).1 e2
  filter_upwards [hc, ae_all_iff.2 hr] with x hx hy
  obtain ⟨j, hj⟩ := mem_iUnion.1 hx
  rw [← hM j x hj]
  exact hy j (disjointed_subset A j hj)

/-- **The conditional product law.** -/
theorem given_pair [Nonempty Y] [Nonempty Y'] [IsProbabilityMeasure P] {Z : Ω → X} {A : Ω → Y} {B : Ω → Y'} {K : X → Measure Y}
    {K' : X → Measure Y'} (h1 : Given P Z B K') (h2 : Given P (fun x => (Z x, B x)) A fun p => K p.1) (h3 : Given P Z A K) :
    Given P Z (fun x => (A x, B x)) fun z => (K z).prod (K' z) := by
  obtain ⟨κ', hκ', e1, l1⟩ := N1_1.map_pair_eq_compProd h1
  obtain ⟨κ, hκ, e3, -⟩ := N1_1.map_pair_eq_compProd h3
  obtain ⟨κ₂, hκ₂, e2, l2⟩ := N1_1.map_pair_eq_compProd h2
  have hZ := h1.1
  have hB := h1.2.1
  have hA := h3.2.1
  have hZp : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ).2 inferInstance
  have hf : P.map Z = (P.map fun x => (Z x, B x)).map Prod.fst :=
    (AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hZ.prodMk hB)).symm
  let η : Kernel (X × Y') Y := κ.comap Prod.fst measurable_fst
  have e4 : κ₂ =ᵐ[P.map fun x => (Z x, B x)] η := by
    rw [hf] at e3
    filter_upwards [e2, ae_of_ae_map measurable_fst.aemeasurable e3] with p a b
    rw [a, ← b, Kernel.comap_apply]
  rw [Measure.compProd_congr e4, l1] at l2
  have hg : Measurable fun q : (X × Y') × Y => (q.1.1, (q.2, q.1.2)) := by fun_prop
  have key : P.map (fun x => (Z x, (A x, B x))) = (P.map Z) ⊗ₘ (κ ×ₖ κ') := by
    have l3 := congrArg (fun m => m.map fun q : (X × Y') × Y => (q.1.1, (q.2, q.1.2))) l2
    rw [AEMeasurable.map_map_of_aemeasurable hg.aemeasurable ((hZ.prodMk hB).prodMk hA)] at l3
    refine Eq.trans l3 (Measure.ext fun S hS => ?_)
    have hS' := hg hS
    rw [Measure.map_apply hg hS, Measure.compProd_apply hS', Measure.compProd_apply hS,
      Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left hS')]
    refine lintegral_congr fun z => ?_
    rw [Kernel.prod_apply, Measure.prod_apply_symm (measurable_prodMk_left hS)]
    exact lintegral_congr fun b => by rw [Kernel.comap_apply]; rfl
  refine N14_1.given_kernel_congr (N24_3Fin.given_of_law hZ (hA.prodMk hB) (κ ×ₖ κ') key) ?_
  filter_upwards [e1, e3] with z a b
  rw [Kernel.prod_apply, a, b]

/-- **Another variable with the same information as the condition.** -/
theorem given_turn [Nonempty Y] [IsFiniteMeasure P] {Z : Ω → X} {Z' : Ω → X'} {G : Ω → Y} {K : X → Measure Y} {K' : X' → Measure Y}
    (h : Given P Z' G K') (h1 : Recovers P Z Z') (h2 : Recovers P Z' Z)
    (hu : ∀ p : X → Prop, (∀ᵐ x ∂P, p (Z x)) → ∀ᵐ z ∂P.map Z, p z) (hK : ∀ᵐ x ∂P, K (Z x) = K' (Z' x)) : Given P Z G K := by
  obtain ⟨κ, hκ, e, -⟩ := N1_1.map_pair_eq_compProd h
  obtain ⟨hZ, φ, hφ, hφe⟩ := h1
  obtain ⟨hZ', ψ, hψ, hψe⟩ := h2
  have h3 : Given P Z' G κ := N14_1.given_kernel_congr h (e.mono fun _ h => h.symm)
  have h4 : Given P Z G fun z => κ (φ z) := by
    refine ⟨hZ, h.2.1, (κ.measurable.comp hφ).aemeasurable, Eventually.of_forall fun _ => inferInstance, fun A B hA hB => ?_⟩
    have e1 : P {x | Z x ∈ A ∧ G x ∈ B} = P {x | Z' x ∈ ψ ⁻¹' A ∧ G x ∈ B} := by
      refine measure_congr ?_
      filter_upwards [hψe] with x hx
      show (Z x ∈ A ∧ G x ∈ B) = (ψ (Z' x) ∈ A ∧ G x ∈ B)
      rw [hx]
    have e2 : (Z ⁻¹' A : Set Ω) =ᵐ[P] Z' ⁻¹' (ψ ⁻¹' A) := by
      filter_upwards [hψe] with x hx
      show (Z x ∈ A) = (ψ (Z' x) ∈ A)
      rw [hx]
    rw [e1, h3.2.2.2.2 _ B (hψ hA) hB, Measure.restrict_congr_set e2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hφe] with x hx
    rw [hx]
  refine N14_1.given_kernel_congr h4 (hu _ ?_)
  filter_upwards [hK, hφe, ae_of_ae_map h.1 e] with x a b c
  rw [a, b, c]

end IGBlueprint.Lib.N36_2Fin
