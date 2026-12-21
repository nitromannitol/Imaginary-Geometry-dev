import IGBlueprint.Lib.N22_1SeamResample

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2

/-- Extend the actual experiment by a full reference sample, conditioned
on the retained physical field. Absolute continuity of the retained
field transfers to the full helper law. This preserves the original
experiment exactly. -/
theorem reference_kernel_ac {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableEq Y] [StandardBorelSpace Z] [Nonempty Z]
    {P : Measure X} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : X → Y} {G : Z → Y} (hH : Measurable H) (hG : Measurable G)
    (hLaw : P.map H ≪ μ.map G) :
    let κ := condDistrib id G μ
    let η := κ.comap H hH
    let Q := P ⊗ₘ η
    IsProbabilityMeasure Q ∧ Q.map Prod.fst = P ∧
      Q.map Prod.snd ≪ μ ∧ ∀ᵐ z ∂Q, G z.2 = H z.1 := by
  intro κ η Q
  have hκ : μ.map G ⊗ₘ κ = μ.map (fun z => (G z,z)) :=
    compProd_map_condDistrib hG.aemeasurable measurable_id.aemeasurable
  have hS : ∀ᵐ z ∂μ.map G, ∀ᵐ w ∂κ z, G w = z := by
    let S : Set (Y×Z) := {z | G z.2 = z.1}
    have hSm : MeasurableSet S := measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst
    apply (Measure.ae_compProd_iff hSm).1
    rw [hκ]
    exact (ae_map_iff (hG.prodMk measurable_id).aemeasurable hSm).2 (ae_of_all _ fun _ => rfl)
  have hmatch : ∀ᵐ z ∂Q, G z.2 = H z.1 := by
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun (hG.comp measurable_snd) (hH.comp measurable_fst))
    have hAE := ae_of_ae_map hH.aemeasurable (hLaw.ae_le hS)
    filter_upwards [hAE] with z hz
    exact hz
  have hMarg : Q.map Prod.snd = ((P.map H) ⊗ₘ κ).map Prod.snd := by
    ext B hB
    rw [Measure.map_apply measurable_snd hB,Measure.compProd_apply (measurable_snd hB),
      Measure.map_apply measurable_snd hB,Measure.compProd_apply (measurable_snd hB)]
    have he (z : X) : η z (Prod.mk z ⁻¹' (Prod.snd ⁻¹' B)) = κ (H z) B := by
      rw [Kernel.comap_apply]; rfl
    simp_rw [he]
    exact (lintegral_map (κ.measurable_coe hB) hH).symm
  have hdom := hLaw.compProd_left κ
  have hSnd : ((μ.map G) ⊗ₘ κ).map Prod.snd = μ := by
    rw [hκ,Measure.map_map measurable_snd (hG.prodMk measurable_id)]
    exact Measure.map_id
  have hAC : Q.map Prod.snd ≪ μ := by
    rw [hMarg,← hSnd]
    refine Measure.AbsolutelyContinuous.mk fun S hS hzero => ?_
    rw [Measure.map_apply measurable_snd hS] at hzero ⊢
    exact hdom hzero
  exact ⟨inferInstance,Measure.fst_compProd P η,hAC,hmatch⟩

/-- The existential extension interface retained for the earlier
field-matching and full-sample typicality arguments. -/
theorem lift_reference_ac {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableEq Y] [StandardBorelSpace Z] [Nonempty Z]
    {P : Measure X} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]
    {H : X→Y} {G : Z→Y} (hH : Measurable H) (hG : Measurable G)
    (hLaw : P.map H≪μ.map G) :
    ∃ Q : Measure (X×Z),IsProbabilityMeasure Q ∧ Q.map Prod.fst=P ∧
      Q.map Prod.snd≪μ ∧ ∀ᵐ z∂Q,G z.2=H z.1 :=
  ⟨_,reference_kernel_ac hH hG hLaw⟩

end IGBlueprint.Lib.N28_2
