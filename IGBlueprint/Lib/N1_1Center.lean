import IGBlueprint.Lib.N1_1RestartJoin
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Transfer conditional centering from the good sections of a restart to a prefix event. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
namespace IGBlueprint.Lib.N1_1.GapCutoff
open IGBlueprint

theorem centered_of_conditional {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → X} {G : Ω → Y} {R : X → Measure Y → Prop}
    (hC : Conditional P F G R) {S : Set (X × Y)} (hS : MeasurableSet S)
    (ha : ∀ᵐ ω ∂P, (F ω,G ω) ∈ S) {f : X × Y → ℝ} (hf : Measurable f)
    (hi : Integrable (fun ω => f (F ω,G ω)) P)
    (hc : ∀ x ν, R x ν → (∀ᵐ y ∂ν, (x,y) ∈ S) → (∫ y, f (x,y) ∂ν) = 0)
    {D : Set X} (hD : MeasurableSet D) (hF : Measurable F) :
    (∫ ω in F ⁻¹' D, f (F ω,G ω) ∂P) = 0 := by
  classical
  obtain ⟨K,hgiven,hR⟩ := hC
  obtain ⟨κ,hκ,hκK,hlaw⟩ := map_pair_eq_compProd hgiven
  have hm : AEMeasurable (fun ω => (F ω,G ω)) P := hgiven.1.prodMk hgiven.2.1
  have hgood : ∀ᵐ q ∂P.map (fun ω => (F ω,G ω)), q ∈ S := (ae_map_iff hm hS).2 ha
  rw [hlaw, Measure.ae_compProd_iff (p := fun q => q ∈ S) hS] at hgood
  have hi' : Integrable f ((P.map F) ⊗ₘ κ) := by
    rw [← hlaw]
    exact (integrable_map_measure hf.aestronglyMeasurable hm).mpr hi
  let g := (Prod.fst ⁻¹' D).indicator f
  have hgi : Integrable g ((P.map F) ⊗ₘ κ) := hi'.indicator (measurable_fst hD)
  have he : (F ⁻¹' D).indicator (fun ω => f (F ω,G ω)) =
      fun ω => g (F ω,G ω) := by
    funext ω
    simp [g,Set.indicator]
  rw [← integral_indicator (hF hD),he,
    ← integral_map hm (hf.indicator (measurable_fst hD)).aestronglyMeasurable, hlaw,
    Measure.integral_compProd hgi]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hgood,hκK,hR] with x hg hk hr
  by_cases hx : x ∈ D
  · have he : (fun y => g (x,y)) = fun y => f (x,y) := by
      funext y
      exact indicator_of_mem (show (x,y) ∈ Prod.fst ⁻¹' D from hx) _
    rw [he]
    exact hc _ _ (hk.symm ▸ hr) hg
  · simp [g,hx]

end IGBlueprint.Lib.N1_1.GapCutoff
