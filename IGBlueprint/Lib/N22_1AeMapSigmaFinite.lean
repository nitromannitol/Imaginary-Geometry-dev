import IGBlueprint.Lib.N22_1SigmaDisintegrate
import IGBlueprint.Lib.N22_1GivenIntensity

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Arbitrary almost-everywhere assertions descend through a measurable
standard-Borel source with sigma-finite observation law. -/
theorem ae_map_pred_sigmaFinite {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace X] [MeasurableEq X] {P : Measure Ω}
    {f : Ω→X} (hf : Measurable f) [SigmaFinite (P.map f)]
    {p : X→Prop} (h : ∀ᵐ ω∂P,p (f ω)) : ∀ᵐ x∂P.map f,p x := by
  let E := (toMeasurable P {ω | ¬p (f ω)})ᶜ
  have hE : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hfull : ∀ᵐ ω∂P,ω∈E := by
    rw [ae_iff,show {ω | ω∉E}=toMeasurable P {ω | ¬p (f ω)} by ext; simp [E],measure_toMeasurable]
    exact ae_iff.1 h
  obtain ⟨κ,hκ,hG⟩ := exists_sigmaFinite_given (P:=P) hf measurable_id
  letI := hκ
  let R : Set (X×Ω) := {z | z.2∈E ∧ f z.2=z.1}
  have hR : MeasurableSet R := (measurable_snd hE).inter (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)
  have hAE : ∀ᵐ z∂P.map f ⊗ₘ κ,z∈R := by
    rw [←given_sigmaFinite_pair hf measurable_id hG]
    exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable hR).2 (hfull.mono fun ω hw=>⟨hw,rfl⟩)
  filter_upwards [(Measure.ae_compProd_iff hR).1 hAE] with x hx
  obtain ⟨ω,hω,hfω⟩ := hx.exists
  rw [←hfω]
  by_contra hn
  exact hω (subset_toMeasurable P _ hn)

end IGBlueprint.Lib.N22_1
