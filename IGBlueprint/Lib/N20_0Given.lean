import IGBlueprint.Lib.RMkGiven

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N20_0

/-- Conditioning the output of a measurable solver with an independent input
produces the law kernel obtained by integrating out that input. -/
theorem given_independent_solver {Ω A B C : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Ω → A} {H : Ω → B} {G : Ω → C} {Ψ : A × B → C}
    (hF : Measurable F) (hH : Measurable H) (hi : IndepFun F H P) (hΨ : Measurable Ψ)
    (he : G =ᵐ[P] fun ω => Ψ (F ω, H ω)) :
    Given P F G (fun z => (P.map H).map (fun b => Ψ (z,b))) := by
  letI : IsProbabilityMeasure (P.map H) := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  let K (z : A) := (P.map H).map (fun b => Ψ (z,b))
  have hK : Measurable K := by
    apply Measure.measurable_of_measurable_coe
    intro C' hC
    have hE : MeasurableSet (Ψ ⁻¹' C') := hΨ hC
    have heq : (fun z => K z C') = fun z => (P.map H) (Prod.mk z ⁻¹' (Ψ ⁻¹' C')) := by
      funext z
      dsimp [K]
      exact Measure.map_apply (show Measurable (fun b => Ψ (z,b)) from hΨ.comp measurable_prodMk_left) hC
    rw [heq]
    exact measurable_measure_prodMk_left hE
  have hKp (z : A) : IsProbabilityMeasure (K z) :=
    (Measure.isProbabilityMeasure_map_iff (hΨ.comp measurable_prodMk_left).aemeasurable).2 inferInstance
  have hI := hi.map_prod_eq_prod_map_map hF.aemeasurable hH.aemeasurable
  have hGiven : Given P F (fun ω => Ψ (F ω, H ω)) K := by
    refine ⟨hF.aemeasurable, (hΨ.comp (hF.prodMk hH)).aemeasurable,
      hK.aemeasurable, ae_of_all _ hKp, fun S C' hS hC => ?_⟩
    let E := Prod.fst ⁻¹' S ∩ Ψ ⁻¹' C'
    have hE : MeasurableSet E := (measurable_fst hS).inter (hΨ hC)
    change P ((fun ω => (F ω, H ω)) ⁻¹' E) = _
    change P ((fun ω => (F ω, H ω)) ⁻¹' E) = ∫⁻ ω in F ⁻¹' S, K (F ω) C' ∂P
    have hkm : Measurable (fun z => K z C') := (Measure.measurable_coe hC).comp hK
    have hmap : (∫⁻ z in S, K z C' ∂P.map F) = ∫⁻ ω in F ⁻¹' S, K (F ω) C' ∂P :=
      setLIntegral_map hS hkm hF
    rw [← Measure.map_apply (hF.prodMk hH) hE, hI, Measure.prod_apply hE, ← hmap, ← lintegral_indicator hS]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      change (P.map H) (Prod.mk z ⁻¹' E) = (P.map H).map (fun b => Ψ (z,b)) C'
      rw [Measure.map_apply (show Measurable (fun b => Ψ (z,b)) from hΨ.comp measurable_prodMk_left) hC]
      congr 1
      ext b
      simp [E,hz]
    · rw [indicator_of_notMem hz, show Prod.mk z ⁻¹' E = ∅ by ext b; simp [E, hz], measure_empty]
  exact RMk.given_congr hGiven (EventuallyEq.rfl) he.symm

/-- Changing a law kernel on a null set of conditioning observations leaves
the conditional law of the measured variables unchanged. -/
theorem given_kernel_congr {Ω A C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace C]
    {P : Measure Ω} {F : Ω → A} {G : Ω → C} {K K' : A → Measure C}
    (h : Given P F G K) (he : K =ᵐ[P.map F] K') : Given P F G K' := by
  refine ⟨h.1, h.2.1, h.2.2.1.congr he, ?_, fun A' C' hA hC => ?_⟩
  · filter_upwards [h.2.2.2.1, he] with z hp hz
    exact hz ▸ hp
  · rw [h.2.2.2.2 A' C' hA hC]
    apply lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map h.1 he] with ω hω
    rw [hω]

/-- A conditional law proved on a parameterizing probability space passes to
its measurable image when both measured variables have measurable versions. -/
theorem given_map_of_comp {Ω X A C : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSpace C] {P : Measure Ω} {R : Ω → X} {F : X → A} {G : X → C}
    {K : A → Measure C} (hR : Measurable R) (hF : AEMeasurable F (P.map R))
    (hG : AEMeasurable G (P.map R)) (hK : Measurable K) (h : Given P (F ∘ R) (G ∘ R) K) :
    Given (P.map R) F G K := by
  let Fm := hF.mk F
  let Gm := hG.mk G
  have hFm := hF.measurable_mk
  have hGm := hG.measurable_mk
  have heF : F ∘ R =ᵐ[P] Fm ∘ R := ae_of_ae_map hR.aemeasurable hF.ae_eq_mk
  have heG : G ∘ R =ᵐ[P] Gm ∘ R := ae_of_ae_map hR.aemeasurable hG.ae_eq_mk
  have hc := RMk.given_congr h heF heG
  have hm : (P.map R).map Fm = P.map (Fm ∘ R) := Measure.map_map hFm hR
  have h' : Given (P.map R) Fm Gm K := by
    refine ⟨hFm.aemeasurable, hGm.aemeasurable, hK.aemeasurable, hm.symm ▸ hc.2.2.2.1,
      fun S T hS hT => ?_⟩
    change (P.map R) (Fm ⁻¹' S ∩ Gm ⁻¹' T) = _
    rw [Measure.map_apply hR ((hFm hS).inter (hGm hT))]
    change P {ω | (Fm ∘ R) ω ∈ S ∧ (Gm ∘ R) ω ∈ T} = _
    have hkm : Measurable (fun z => K z T) := (Measure.measurable_coe hT).comp hK
    rw [hc.2.2.2.2 S T hS hT, ← setLIntegral_map hS hkm (hFm.comp hR),
      ← hm, setLIntegral_map hS hkm hFm]
  exact RMk.given_congr h' hF.ae_eq_mk.symm hG.ae_eq_mk.symm

end IGBlueprint.Lib.N20_0
