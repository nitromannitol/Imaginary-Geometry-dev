import IGBlueprint.Lib.N8_2Iter
import IGBlueprint.Lib.N8_2ReadMeas
import IGBlueprint.Lib.N1_1Cond

/-!
# 8.2: one fresh step as a kernel step (row 12, Markov representation, generic part)

Each active step and each connector of a pass is a deterministic function of the current state
and the current field, and by 7.3 the field is fresh given the state. So the law of the next state
is the law of the current state, composed with a Markov kernel (`map_step_of_given`). Iterating
this (with the identity on finished states) makes the pass law a `N8_2Iter.chainLaw`, which
`N8_2Iter.tvLe_chain` compares.

The open part of row 12 is the measurable coding of the cursor state (N1's `CodedCursor`,
`stepCode`, `measurable_stepCode`, `stepCode_matches_cursor`) and the stopped iteration on it.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N8_2Markov
open IGBlueprint IGBlueprint.Lib

variable {Ω S Y : Type} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace Y]

/-- **A composition-product pushed forward** is a bind against the pushed kernels. -/
theorem compProd_map_eq_bind (μ : Measure S) [SFinite μ] (κ : Kernel S Y) [IsMarkovKernel κ]
    {Z : Type} [MeasurableSpace Z] {T : S × Y → Z} (hT : Measurable T) :
    (μ.compProd κ).map T = μ.bind fun x => (κ x).map fun y => T (x, y) := by
  have hm : Measurable fun x => (κ x).map fun y => T (x, y) :=
    N8_2ReadMeas.measurable_map_section κ.measurable (fun _ => inferInstance) hT
  ext s hs
  rw [Measure.map_apply hT hs, Measure.compProd_apply (hT hs),
    Measure.bind_apply hs hm.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [Measure.map_apply (f := fun y => T (x, y)) (hT.comp measurable_prodMk_left) hs] <;> rfl

/-- **One fresh step.** If `G` is fresh given `F` with kernel `K`, then the law of `T (F, G)` is the
law of `F` composed with a Markov version of `K` pushed by `T (x, ·)`. -/
theorem map_step_of_given [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → S}
    {G : Ω → Y} {K : S → Measure Y} (hg : Given P F G K) {Z : Type} [MeasurableSpace Z]
    {T : S × Y → Z} (hT : Measurable T) :
    ∃ κ : Kernel S Y, IsMarkovKernel κ ∧ (∀ᵐ x ∂P.map F, κ x = K x) ∧
      P.map (fun ω => T (F ω, G ω)) = (P.map F).bind fun x => (κ x).map fun y => T (x, y) := by
  obtain ⟨κ, hκ, hκK, hpair⟩ := N1_1.map_pair_eq_compProd hg
  haveI := hκ
  refine ⟨κ, hκ, hκK, ?_⟩
  have hFG : AEMeasurable (fun ω => (F ω, G ω)) P := hg.1.prodMk hg.2.1
  rw [← compProd_map_eq_bind (P.map F) κ hT]
  show P.map (fun ω => T (F ω, G ω)) = (Measure.compProd (P.map F) κ).map T
  rw [← hpair, AEMeasurable.map_map_of_aemeasurable hT.aemeasurable hFG] <;> rfl

end IGBlueprint.Lib.N8_2Markov
