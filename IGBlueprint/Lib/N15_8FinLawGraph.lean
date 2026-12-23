import IGBlueprint.Laws
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N5_2FinS

/-!
# Node 15.8: the joint law of the given coordinate and a second reading

`law_graph`: if, given `x`, the second reading `Y` is `G (x, e)` for a variable `e` (which may depend on `x`) whose
conditional law `O` does not depend on `x`, then `(x, Y)` has the law of `(x, G (x, v))` for independent
`x` and `v`. No joint measurability of `e` is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace IGBlueprint.Lib.N15_8Fin

open IGBlueprint

variable {X Ω V Z : Type} [MeasurableSpace X] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  [MeasurableSpace V] [MeasurableSpace Z]

theorem ae_cond {P : Measure (X × Ω)} [IsFiniteMeasure P] {Q : X × Ω → Prop} (h : ∀ᵐ ω ∂P, Q ω) :
    ∀ᵐ x ∂P.map Prod.fst, ∀ᵐ g ∂P.condKernel x, Q (x, g) := by
  have h1 : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
  rw [← h1] at h
  exact Measure.ae_ae_of_ae_compProd h

theorem law_graph {P : Measure (X × Ω)} [IsProbabilityMeasure P] {O : Measure V}
    [IsProbabilityMeasure O] {Y : Ω → Z} (hY : AEMeasurable Y (P.map Prod.snd)) {G : X × V → Z}
    (hG : Measurable G)
    (h : ∀ᵐ x ∂P.map Prod.fst, ∃ e : Ω → V, HasLawOn (P.condKernel x) e O ∧
      ∀ᵐ ω ∂P.condKernel x, Y ω = G (x, e ω)) :
    P.map (fun z => (z.1, Y z.2)) = ((P.map Prod.fst).prod O).map (fun z => (z.1, G z)) := by
  have hfst : IsProbabilityMeasure (P.map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  obtain ⟨Y', hY', hYY⟩ := hY
  have h2 : ∀ᵐ z ∂P, Y z.2 = Y' z.2 := ae_of_ae_map measurable_snd.aemeasurable hYY
  have e1 : P.map (fun z => (z.1, Y z.2)) = P.map (fun z => (z.1, Y' z.2)) :=
    Measure.map_congr (h2.mono fun z hz => by
      show (z.1, Y z.2) = (z.1, Y' z.2)
      rw [hz])
  have hm1 : Measurable fun z : X × Ω => (z.1, Y' z.2) :=
    measurable_fst.prodMk (hY'.comp measurable_snd)
  have hm2 : Measurable fun z : X × V => (z.1, G z) := measurable_fst.prodMk hG
  have p1 : IsProbabilityMeasure (P.map fun z : X × Ω => (z.1, Y' z.2)) :=
    (Measure.isProbabilityMeasure_map_iff hm1.aemeasurable).2 inferInstance
  have h1 : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
  rw [e1]
  refine Measure.ext_prod fun {s t} hs ht => ?_
  rw [Measure.map_apply hm1 (hs.prod ht), Measure.map_apply hm2 (hs.prod ht),
    Measure.prod_apply (hm2 (hs.prod ht))]
  conv_lhs => rw [← h1]
  rw [Measure.compProd_apply (hm1 (hs.prod ht))]
  show ∫⁻ x, _ ∂P.map Prod.fst = _
  refine lintegral_congr_ae ?_
  filter_upwards [h, ae_cond h2] with x ⟨e, h3, h4⟩ h5
  have hsec : Measurable fun v : V => G (x, v) := hG.comp measurable_prodMk_left
  by_cases hx : x ∈ s
  · have a1 : (Prod.mk x ⁻¹' ((fun z : X × Ω => (z.1, Y' z.2)) ⁻¹' s ×ˢ t)) = Y' ⁻¹' t := by
      ext ω; simp [hx]
    have a2 : (Prod.mk x ⁻¹' ((fun z : X × V => (z.1, G z)) ⁻¹' s ×ˢ t)) = (fun v => G (x, v)) ⁻¹' t := by
      ext ω; simp [hx]
    rw [a1, a2, ← h3.2, Measure.map_apply_of_aemeasurable h3.1 (hsec ht)]
    refine measure_congr ?_
    filter_upwards [h4, h5] with ω h6 h7
    have h7' : Y ω = Y' ω := h7
    refine propext ?_
    show Y' ω ∈ t ↔ G (x, e ω) ∈ t
    rw [← h6, h7']
  · have a1 : (Prod.mk x ⁻¹' ((fun z : X × Ω => (z.1, Y' z.2)) ⁻¹' s ×ˢ t)) = ∅ := by
      ext ω; simp [hx]
    have a2 : (Prod.mk x ⁻¹' ((fun z : X × V => (z.1, G z)) ⁻¹' s ×ˢ t)) = ∅ := by
      ext ω; simp [hx]
    rw [a1, a2, measure_empty, measure_empty]

end IGBlueprint.Lib.N15_8Fin
