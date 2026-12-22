import IGBlueprint.Lib.N21_2GivenRecode

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib

/-- Replacing a record by a measurably equivalent record preserves
the exact conditional kernel. The two inverses need hold only
almost surely on the underlying experiment. This avoids any
measurable equality requirement on the full record space. -/
theorem given_relabel {Ω X Y Z : Type}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} {H : Ω→X} {G : Ω→Y} {M : Ω→Z}
    (K : Kernel X Y) [IsMarkovKernel K]
    (h : Given P H G K) {r : X→Z} {q : Z→X}
    (hr : Measurable r) (hq : Measurable q)
    (hM : r∘H=ᵐ[P]M) (hH : q∘M=ᵐ[P]H) :
    Given P M G (K.comap q hq) := by
  have hm : AEMeasurable M P := (hr.comp_aemeasurable h.1).congr hM
  refine ⟨hm,h.2.1,(K.comap q hq).measurable.aemeasurable,
    ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  have hSet : {x|M x∈A ∧ G x∈B}=ᵐ[P] {x|H x∈r ⁻¹' A ∧ G x∈B} := by
    filter_upwards [hM] with x hx
    change (M x∈A ∧ G x∈B)=(r (H x)∈A ∧ G x∈B)
    rw [show r (H x)=M x from hx]
  rw [measure_congr hSet,h.2.2.2.2 _ _ (hr hA) hB]
  have hAeq : H ⁻¹' (r ⁻¹' A)=ᵐ[P]M ⁻¹' A := by
    filter_upwards [hM] with x hx
    change (r (H x)∈A)=(M x∈A)
    rw [show r (H x)=M x from hx]
  rw [Measure.restrict_congr_set hAeq]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hH] with x hx
  rw [Kernel.comap_apply,show q (M x)=H x from hx]

end IGBlueprint.Lib.N25_6
