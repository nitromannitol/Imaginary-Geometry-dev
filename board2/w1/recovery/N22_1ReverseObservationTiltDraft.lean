import IGBlueprint.Lib.N22_1TiltMarginal
import IGBlueprint.Lib.N22_1SeamConditional

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- Reverse the Radon--Nikodym tilt on an arbitrary actual proper
sample. Its retained observation now has the original plane
intensity, and the resulting joint measure is equivalent to the
proper probability law. -/
theorem reverse_observation_tilt {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω→X} (hH : Measurable H)
    {μ : Measure X} [SigmaFinite μ] (hEq : Equivalent (P.map H) μ) :
    let d := (P.map H).rnDeriv μ
    let Q := P.withDensity ((fun x=>(d x)⁻¹)∘H)
    SigmaFinite Q ∧ Equivalent Q P ∧ Q.map H=μ := by
  intro d Q
  have hμ : μ.withDensity d=P.map H := Measure.withDensity_rnDeriv_eq _ _ hEq.1
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hd0 : ∀ᵐ x∂μ,d x≠0 := (hEq.2.ae_le (Measure.rnDeriv_pos hEq.1)).mono fun _ hx=>hx.ne'
  have hdt : ∀ᵐ x∂μ,d x≠∞ := (Measure.rnDeriv_lt_top _ _).mono fun _ hx=>hx.ne
  have hQ : Q.map H=μ := by
    rw [show Q=P.withDensity ((fun x=>(d x)⁻¹)∘H) from rfl,
      map_withDensity_read hH hd.inv,←hμ]
    exact withDensity_inv_same hd hd0 hdt
  have hdP : ∀ᵐ x∂P,(d (H x))⁻¹≠0 := by
    exact ae_of_ae_map hH.aemeasurable (hEq.1.ae_le (hdt.mono fun _ hx=>ENNReal.inv_ne_zero.2 hx))
  have hEqQ : Equivalent Q P :=
    ⟨withDensity_absolutelyContinuous _ _,withDensity_absolutelyContinuous' (hd.inv.comp hH).aemeasurable hdP⟩
  have hQfin : SigmaFinite Q := by
    apply SigmaFinite.of_map _ hH.aemeasurable
    rw [hQ]
    infer_instance
  exact ⟨hQfin,hEqQ,hQ⟩

end IGBlueprint.Lib.N22_1
