import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Basic

/-!
# Node 72.8, `ChartRay`: a random parameter independent of the first of two variables

`ae_random`: what holds for each fixed parameter `x`, for almost every `g` and ALL `h` at once, holds for a random parameter which is independent of `g`. Nothing is asked of the joint law with `h`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace IGBlueprint.Lib.N72_8Fin.Wry

theorem ae_random {Ω X S T : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S] [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Ω → X} {g : Ω → S} {h : Ω → T} (hρ : AEMeasurable ρ P) (hg : AEMeasurable g P) (hh : AEMeasurable h P) (hi : IndepFun ρ g P)
    {Q : Set (X × S × T)} (hQ : MeasurableSet Q) (hx : ∀ x, ∀ᵐ s ∂P.map g, ∀ t, (x, s, t) ∈ Q) : ∀ᵐ ω ∂P, (ρ ω, g ω, h ω) ∈ Q := by
  have hgh : AEMeasurable (fun ω => (g ω, h ω)) P := hg.prodMk hh
  have : IsProbabilityMeasure (P.map g) := (Measure.isProbabilityMeasure_map_iff hg).2 inferInstance
  have : IsProbabilityMeasure (P.map ρ) := (Measure.isProbabilityMeasure_map_iff hρ).2 inferInstance
  have e0 := compProd_map_condDistrib (μ := P) hρ hgh
  have e1 := condDistrib_comp (μ := P) hρ hgh (measurable_fst : Measurable (Prod.fst : S × T → S))
  have e2 : condDistrib g ρ P =ᵐ[P.map ρ] Kernel.const X (P.map g) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hρ hg ?_
    rw [Measure.compProd_const]
    exact (indepFun_iff_map_prod_eq_prod_map_map hρ hg).1 hi
  refine ae_of_ae_map (f := fun ω => (ρ ω, g ω, h ω)) (hρ.prodMk hgh) (p := fun q => q ∈ Q) ?_
  rw [← e0]
  refine (Measure.ae_compProd_iff (p := fun q => q ∈ Q) hQ).2 ?_
  filter_upwards [e1, e2] with x h1 h2
  have h3 : (condDistrib (fun ω => (g ω, h ω)) ρ P x).map Prod.fst = P.map g := by
    rw [← Kernel.map_apply _ measurable_fst, ← h1]; exact h2
  have h4 := hx x
  rw [← h3] at h4
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h4] with p hp using hp p.2

end IGBlueprint.Lib.N72_8Fin.Wry
