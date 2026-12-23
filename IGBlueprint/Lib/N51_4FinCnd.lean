import IGBlueprint.Lib.N51_4FinDefs
import IGBlueprint.Lib.N57_2FinTwr

/-!
# Node 51.4, `CondStep`: given the past and a function of the later field

If the later field `G` has the law `ν` given the past `F`, and `κ` is the law under `ν` given `Z`, then the conditional law given `(F, Z ∘ G)` has the
image `κ (Z ∘ G)` under `G`. All statements are at the level of the law of `(F, Z ∘ G)`, since `R` need not be measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N51_4Fin

open IGBlueprint IGBlueprint.Lib

theorem isProbabilityMeasure_map_of {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {P : Measure A} [IsProbabilityMeasure P] {f : A → B}
    (hf : Measurable f) : IsProbabilityMeasure (P.map f) := ⟨by rw [Measure.map_apply hf MeasurableSet.univ]; exact measure_univ⟩

/-- **The step `CondStep`.** -/
theorem condStep : CondStep := by
  intro X Y _ _ P ν _ _ F G Z R hFG hZ
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : Nonempty HField := ⟨0⟩
  obtain ⟨κ, hκ, hR⟩ := hZ
  obtain ⟨L, hL, hLκ, hLlaw⟩ := N1_1.map_pair_eq_compProd hκ
  obtain ⟨a1, a2, -, -, a5⟩ := hFG
  -- measurable versions
  set F' := a1.mk F with hF'
  set G' := a2.mk G with hG'
  set Z' := hκ.1.mk Z with hZ'
  have mF : Measurable F' := a1.measurable_mk
  have mG : Measurable G' := a2.measurable_mk
  have mZ : Measurable Z' := hκ.1.measurable_mk
  have eF : F =ᵐ[P] F' := a1.ae_eq_mk
  have eG : G =ᵐ[P] G' := a2.ae_eq_mk
  have eZ : Z =ᵐ[ν] Z' := hκ.1.ae_eq_mk
  -- the joint law
  have hprod : P.map (fun ω => (F' ω, G' ω)) = (P.map F').prod ν := by
    have : IsProbabilityMeasure (P.map F') := isProbabilityMeasure_map_of mF
    refine (Measure.prod_eq fun A B hA hB => ?_).symm
    rw [Measure.map_apply (mF.prodMk mG) (hA.prod hB), Measure.map_apply mF hA]
    have h1 := a5 A B hA hB
    rw [setLIntegral_const] at h1
    rw [mul_comm, ← measure_congr (show (F ⁻¹' A : Set HField) =ᵐ[P] F' ⁻¹' A from eF.mono fun ω h => propext (by
      show F ω ∈ A ↔ F' ω ∈ A; rw [h])), ← h1]
    refine measure_congr ?_
    filter_upwards [eF, eG] with ω h2 h3
    refine propext ?_
    show F' ω ∈ A ∧ G' ω ∈ B ↔ F ω ∈ A ∧ G ω ∈ B
    rw [h2, h3]
  have hGν : P.map G' = ν := by
    have h1 := congrArg (Measure.map Prod.snd) hprod
    have : IsProbabilityMeasure (P.map F') := isProbabilityMeasure_map_of mF
    rw [Measure.map_map measurable_snd (mF.prodMk mG), Measure.map_snd_prod, measure_univ, one_smul] at h1
    exact h1
  let V : HField → X × Y := fun ω => (F' ω, Z' (G' ω))
  have mV : Measurable V := mF.prodMk (mZ.comp mG)
  have eV : (fun g => (F g, Z (G g))) =ᵐ[P] V := by
    have h1 : ∀ᵐ ω ∂P, Z (G' ω) = Z' (G' ω) := ae_of_ae_map mG.aemeasurable (by rw [hGν]; exact eZ)
    filter_upwards [eF, eG, h1] with ω h2 h3 h4
    show (F ω, Z (G ω)) = (F' ω, Z' (G' ω))
    rw [h2, h3, h4]
  let ρ : Kernel (X × Y) HField := L.comap Prod.snd measurable_snd
  -- the law of the later field given `V`
  have hνL : ν.map (fun y => (Z' y, y)) = (ν.map Z') ⊗ₘ L := by
    rw [← Measure.map_congr eZ, ← hLlaw]
    exact Measure.map_congr (eZ.mono fun y h => by show (Z' y, y) = (Z y, y); rw [h])
  have key : P.map (fun ω => (V ω, G' ω)) = P.map V ⊗ₘ ρ := by
    refine Measure.ext_prod fun {A B} hA hB => ?_
    have mL : Measurable fun y => L (Z' y) B := (L.measurable_coe hB).comp mZ
    rw [Measure.compProd_apply_prod hA hB, Measure.map_apply (mV.prodMk mG) (hA.prod hB), setLIntegral_map hA (ρ.measurable_coe hB) mV]
    have mT : MeasurableSet {q : X × HField | (q.1, Z' q.2) ∈ A} := (measurable_fst.prodMk (mZ.comp measurable_snd)) hA
    have e1 : (fun ω => (V ω, G' ω)) ⁻¹' (A ×ˢ B) = (fun ω => (F' ω, G' ω)) ⁻¹' ({q | (q.1, Z' q.2) ∈ A} ∩ Prod.snd ⁻¹' B) := rfl
    have e2 : ∫⁻ ω in V ⁻¹' A, ρ (V ω) B ∂P = ∫⁻ q in {q : X × HField | (q.1, Z' q.2) ∈ A}, L (Z' q.2) B ∂P.map (fun ω => (F' ω, G' ω)) :=
      (setLIntegral_map mT (mL.comp measurable_snd) (mF.prodMk mG)).symm
    have hind : Measurable ({q : X × HField | (q.1, Z' q.2) ∈ A}.indicator fun q => L (Z' q.2) B) := (mL.comp measurable_snd).indicator mT
    rw [e1, e2, ← Measure.map_apply (mF.prodMk mG) (mT.inter (measurable_snd hB)), hprod, Measure.prod_apply (mT.inter (measurable_snd hB)),
      ← lintegral_indicator mT, lintegral_prod _ (hind.aemeasurable)]
    refine lintegral_congr fun x => ?_
    have mA : MeasurableSet {z : Y | (x, z) ∈ A} := measurable_prodMk_left hA
    have h1 := congrArg (fun μ => μ ({z : Y | (x, z) ∈ A} ×ˢ B)) hνL
    rw [Measure.compProd_apply_prod mA hB, Measure.map_apply (mZ.prodMk measurable_id') (mA.prod hB), setLIntegral_map mA (L.measurable_coe hB) mZ,
      ← lintegral_indicator (mZ mA)] at h1
    exact h1
  have k1 := condDistrib_ae_eq_of_measure_eq_compProd mV.aemeasurable mG.aemeasurable key
  have k2 := condDistrib_comp (μ := P) mV.aemeasurable aemeasurable_id mG
  have k3 : ∀ᵐ x ∂P.map V, ∀ᵐ ω' ∂condDistrib (id : HField → HField) V P x, G ω' = G' ω' := by
    have h1 : condDistrib (id : HField → HField) V P ∘ₘ (P.map V) = P := by rw [condDistrib_comp_map mV.aemeasurable aemeasurable_id, Measure.map_id]
    have h2 := eG
    rw [← h1] at h2
    exact Measure.ae_ae_of_ae_comp h2
  have hsnd : (P.map V).map Prod.snd = ν.map Z := by
    rw [Measure.map_map measurable_snd mV, Measure.map_congr eZ, ← hGν, Measure.map_map mZ mG]; rfl
  have k4 : ∀ᵐ x ∂P.map V, R x.2 (κ x.2) ∧ L x.2 = κ x.2 := by
    refine ae_of_ae_map (f := Prod.snd) (p := fun z => R z (κ z) ∧ L z = κ z) measurable_snd.aemeasurable ?_
    rw [hsnd]; exact hR.and hLκ
  refine ⟨fun x => condDistrib (id : HField → HField) V P x, N27_1Fin.given_congr (F := V) ⟨mV.aemeasurable, aemeasurable_id,
    (condDistrib (id : HField → HField) V P).measurable.aemeasurable, ae_of_all _ fun x => inferInstance, fun A B hA hB => ?_⟩
    (eV.mono fun _ h => h.symm), ?_⟩
  · exact (setLIntegral_preimage_condDistrib mV aemeasurable_id hB hA).symm
  · rw [Measure.map_congr eV]
    filter_upwards [k1, k2, k3, k4] with x h1 h2 h3 h4
    have e1 : (condDistrib (id : HField → HField) V P x).map G = κ x.2 := by
      rw [Measure.map_congr h3, ← h4.2]
      have h2' : condDistrib G' V P x = ((condDistrib (id : HField → HField) V P).map G') x := h2
      rw [Kernel.map_apply _ mG] at h2'
      exact h2'.symm.trans h1
    show R x.2 _
    rw [e1]; exact h4.1

end IGBlueprint.Lib.N51_4Fin
