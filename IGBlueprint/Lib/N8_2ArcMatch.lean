import IGBlueprint.Lib.N8_2ArcDefs

/-! Coupling two laws through their nearly equal states (node 8.2). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode CursorGeom)
open IGBlueprint.Lib.N8_2PassPrem (codedArc PassCont)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N8_2Prox (Near)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

theorem exists_match {Ω Ω' Z Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Z]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {S : Ω → Z} {S' : Ω' → Z} {Y' : Ω' → Y}
    {A : Z → Y} (hS : Measurable S) (hS' : Measurable S') (hY' : Measurable Y') (hA : Measurable A)
    {δ : ℝ≥0∞} (h1 : TVLe (P'.map S') (P.map S) δ) (h2 : TVLe (P.map S) (P'.map S') δ)
    {B : Set (Y × Y)} (hB : MeasurableSet B) :
    ∃ J : Measure (Y × Y), IsProbabilityMeasure J ∧ TVLe (P'.map Y') (J.map Prod.fst) δ ∧
      J.map Prod.snd = P.map (fun ω => A (S ω)) ∧
      J Bᶜ ≤ P' {ω | (Y' ω, A (S' ω)) ∉ B} + δ := by
  set κ := condDistrib Y' S' P' with hκ
  set μ := P.map S with hμ
  set μ' := P'.map S' with hμ'
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure μ' := (Measure.isProbabilityMeasure_map_iff hS'.aemeasurable).2 inferInstance
  have hg : Measurable fun p : Z × Y => (p.2, A p.1) := measurable_snd.prodMk (hA.comp measurable_fst)
  set J := (μ ⊗ₘ κ).map (fun p => (p.2, A p.1)) with hJ
  have hjoint : μ' ⊗ₘ κ = P'.map fun ω => (S' ω, Y' ω) :=
    compProd_map_condDistrib hS'.aemeasurable hY'.aemeasurable
  refine ⟨J, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · have hfst : J.map Prod.fst = (μ ⊗ₘ κ).snd := by
      rw [hJ, Measure.map_map measurable_fst hg]; rfl
    have hY : P'.map Y' = (μ' ⊗ₘ κ).snd := by
      rw [hjoint, Measure.snd, Measure.map_map measurable_snd (hS'.prodMk hY')]; rfl
    intro f hf hf1
    rw [hfst, hY]
    have hint : ∀ ν : Measure Z, SFinite ν →
        ∫⁻ y, f y ∂(ν ⊗ₘ κ).snd = ∫⁻ z, ∫⁻ y, f y ∂κ z ∂ν := by
      intro ν hν
      rw [Measure.snd, lintegral_map hf measurable_snd]
      exact Measure.lintegral_compProd (hf.comp measurable_snd)
    rw [hint μ' inferInstance, hint μ inferInstance]
    refine h1 _ (hf.lintegral_kernel) fun z => ?_
    exact (lintegral_mono hf1).trans_eq (by simp)
  · have : J.map Prod.snd = (μ ⊗ₘ κ).map (A ∘ Prod.fst) := by
      rw [hJ, Measure.map_map measurable_snd hg]; rfl
    rw [this, ← Measure.map_map hA measurable_fst, ← Measure.fst, Measure.fst_compProd,
      hμ, Measure.map_map hA hS]
    rfl
  · have hpre : MeasurableSet ((fun p : Z × Y => (p.2, A p.1)) ⁻¹' Bᶜ) := hg hB.compl
    have hev : ∀ ν : Measure Z, SFinite ν → (ν ⊗ₘ κ) ((fun p : Z × Y => (p.2, A p.1)) ⁻¹' Bᶜ) =
        ∫⁻ z, κ z (Prod.mk z ⁻¹' ((fun p : Z × Y => (p.2, A p.1)) ⁻¹' Bᶜ)) ∂ν := fun ν hν =>
      Measure.compProd_apply hpre
    have hm : Measurable fun z => κ z (Prod.mk z ⁻¹' ((fun p : Z × Y => (p.2, A p.1)) ⁻¹' Bᶜ)) :=
      Kernel.measurable_kernel_prodMk_left hpre
    have h3 := h2 _ hm fun z => prob_le_one
    rw [hJ, Measure.map_apply hg hB.compl, hev μ inferInstance]
    refine h3.trans (le_of_eq ?_)
    congr 1
    rw [← hev μ' inferInstance, hjoint, Measure.map_apply (hS'.prodMk hY') hpre]
    rfl

end IGBlueprint.Lib.N8_2Arc
