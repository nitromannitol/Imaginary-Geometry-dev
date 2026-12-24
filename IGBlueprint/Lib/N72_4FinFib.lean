import IGBlueprint.Lib.N72_4FinDefs
import IGBlueprint.Lib.N24_2FinRestB
import IGBlueprint.Lib.N7_3FinGiven
import IGBlueprint.Lib.N8_1FinSb
import IGBlueprint.Lib.N35_2FinLast

/-!
# Node 72.4: conditional laws in the fibres

* `fibre_out`: a sure property of the output holds in almost every fibre of the kernel.
* `fibre_code`: in almost every fibre a coded observation is constant.
* `fibre_ac`: two conditional laws of one output have the same null properties in almost every fibre.
* `encR`, `decR`: the code of a record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit Rec)
open IGBlueprint.Lib.N21_1Pair

variable {Ω X Y S : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]

/-- A sure property of the output is sure in almost every fibre. -/
theorem fibre_out {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hK : Given P F G K)
    {A : Y → Prop} (hA : ∀ᵐ y ∂P.map G, A y) : ∀ᵐ ρ ∂P.map F, ∀ᵐ y ∂K ρ, A y := by
  set N := toMeasurable (P.map G) {x | ¬ A x}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : P (G ⁻¹' N) = 0 := by rw [← Measure.map_apply_of_aemeasurable hK.2.1 hN, measure_toMeasurable]; exact ae_iff.1 hA
  have h1 := hK.2.2.2.2 univ N MeasurableSet.univ hN
  have h2 : {ω | F ω ∈ univ ∧ G ω ∈ N} = G ⁻¹' N := by ext; simp
  rw [h2, h0, preimage_univ, Measure.restrict_univ] at h1
  have h3 : AEMeasurable (fun ρ => K ρ N) (P.map F) := (Measure.measurable_coe hN).comp_aemeasurable hK.2.2.1
  have h4 : ∫⁻ ρ, K ρ N ∂P.map F = 0 := by rw [lintegral_map' h3 hK.1]; exact h1.symm
  filter_upwards [(lintegral_eq_zero_iff' h3).1 h4] with ρ h5
  exact ae_iff.2 (measure_mono_null (subset_toMeasurable _ _) h5)

theorem fibre_id {P : Measure Ω} {F : Ω → X} {J : X → Measure Ω} (hJ : Given P F id J)
    {A : Ω → Prop} (hA : ∀ᵐ x ∂P, A x) : ∀ᵐ ρ ∂P.map F, ∀ᵐ x ∂J ρ, A x := fibre_out hJ (by rwa [Measure.map_id])

/-- **A coded observation is constant in the fibres.** -/
theorem fibre_code [Nonempty Ω] [StandardBorelSpace S] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {J : X → Measure Ω} (hJ : Given P F id J)
    {e : X → S} (he : Measurable e) : ∀ᵐ ρ ∂P.map F, ∀ᵐ x ∂J ρ, e (F x) = e ρ := by
  obtain ⟨L, hL, hJL⟩ := N7_3Fin.exists_kernel_of_given hJ
  have hF' := hJ.1.measurable_mk
  have hb := fibre_id hJ hJ.1.ae_eq_mk
  let D : Set (X × Ω) := {q | e (hJ.1.mk F q.2) ≠ e q.1}
  have hD : MeasurableSet D := (measurableSet_eq_fun (he.comp (hF'.comp measurable_snd)) (he.comp measurable_fst)).compl
  have hc := (N7_3Fin.cl_of_given hJ (ae_of_ae_map hJ.1 hJL)).test (D.indicator 1) (measurable_one.indicator hD)
  have h0 : ∫⁻ ω, D.indicator (1 : X × Ω → ℝ≥0∞) (F ω, id ω) ∂P = 0 := by
    refine (lintegral_congr_ae (hJ.1.ae_eq_mk.mono fun ω hω => ?_)).trans lintegral_zero
    exact indicator_of_notMem (fun h : e (hJ.1.mk F ω) ≠ e (F ω) => h (congrArg e hω.symm)) _
  rw [h0] at hc
  have hm : Measurable fun ρ => L ρ (Prod.mk ρ ⁻¹' D) := Kernel.measurable_kernel_prodMk_left hD
  have h1 : ∀ᵐ ρ ∂P.map F, L ρ (Prod.mk ρ ⁻¹' D) = 0 := by
    refine (lintegral_eq_zero_iff hm).1 ?_
    rw [lintegral_map' hm.aemeasurable hJ.1]
    refine Eq.trans (lintegral_congr fun ω => ?_) hc.symm
    exact (lintegral_indicator_one (measurable_prodMk_left hD)).symm
  filter_upwards [h1, hJL, hb] with ρ h2 h3 h4
  rw [← h3] at h2
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, h4] with x h5 h6
  rw [h6]; exact not_not.1 h5

theorem cl_map_eq {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {K : Kernel X Y} [IsMarkovKernel K]
    (h : N7_3Fin.CL P F G K) : P.map (fun ω => (F ω, G ω)) = (P.map F) ⊗ₘ K := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map' hf.aemeasurable (h.mF.prodMk h.mG), h.test f hf, Measure.lintegral_compProd hf]
  exact (lintegral_map' hf.lintegral_kernel_prod_right'.aemeasurable h.mF).symm

/-- **Two conditional laws of one output.** -/
theorem fibre_ac [Nonempty Ω] [Nonempty Y] {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → X} {G : Ω → Y} {J : X → Measure Ω} {K : X → Measure Y}
    (hJ : Given P F id J) (hK : Given P F G K) (hs : N22_1Fin.StdAe (P.map G)) :
    ∀ᵐ ρ ∂P.map F, ∀ A : Y → Prop, (∀ᵐ y ∂K ρ, A y) → ∀ᵐ x ∂J ρ, A (G x) := by
  obtain ⟨S, _, _, c, d, hc, hd, hdc⟩ := hs
  obtain ⟨L, hL, hJL⟩ := N7_3Fin.exists_kernel_of_given hJ
  obtain ⟨M, hM, hKM⟩ := N7_3Fin.exists_kernel_of_given hK
  have hG := hK.2.1
  have hGm := hG.measurable_mk
  have e1 := cl_map_eq (N7_3Fin.cl_of_given hJ (ae_of_ae_map hJ.1 hJL))
  have e2 := cl_map_eq (N7_3Fin.cl_of_given hK (ae_of_ae_map hJ.1 hKM))
  have hcG : Measurable (c ∘ hG.mk G) := hc.comp hGm
  have hML := Kernel.IsMarkovKernel.map L hcG
  have hMM := Kernel.IsMarkovKernel.map M hc
  have h1 : ∀ᵐ ρ ∂P.map F, (L.map (c ∘ hG.mk G)) ρ = (M.map c) ρ := by
    refine Kernel.ae_eq_of_compProd_eq ?_
    have key : ∀ {Z : Type} [MeasurableSpace Z] (N : Kernel X Z) [IsMarkovKernel N] (f : Z → S), Measurable f → [IsMarkovKernel (N.map f)] →
        (P.map F) ⊗ₘ (N.map f) = ((P.map F) ⊗ₘ N).map fun q => (q.1, f q.2) := by
      intro Z _ N _ f hf _
      refine Measure.ext_of_lintegral _ fun g hg => ?_
      have hfm : Measurable fun q : X × Z => (q.1, f q.2) := measurable_fst.prodMk (hf.comp measurable_snd)
      rw [lintegral_map hg hfm, Measure.lintegral_compProd hg, Measure.lintegral_compProd (f := fun q : X × Z => g (q.1, f q.2)) (hg.comp hfm)]
      refine lintegral_congr fun ρ => ?_
      rw [Kernel.map_apply _ hf, lintegral_map (f := fun b => g (ρ, b)) (hg.comp measurable_prodMk_left) hf]
    rw [key L _ hcG, key M _ hc, ← e1, ← e2]
    have m1 : Measurable fun q : X × Ω => (q.1, (c ∘ hG.mk G) q.2) := measurable_fst.prodMk (hcG.comp measurable_snd)
    have m2 : Measurable fun q : X × Y => (q.1, c q.2) := measurable_fst.prodMk (hc.comp measurable_snd)
    refine (AEMeasurable.map_map_of_aemeasurable m1.aemeasurable (hJ.1.prodMk hJ.2.1)).trans
      (Eq.trans ?_ (AEMeasurable.map_map_of_aemeasurable m2.aemeasurable (hJ.1.prodMk hG)).symm)
    refine Measure.map_congr (hG.ae_eq_mk.mono fun ω hω => ?_)
    show (F ω, c (hG.mk G ω)) = (F ω, c (G ω))
    rw [hω]
  filter_upwards [h1, hJL, hKM, fibre_id hJ hG.ae_eq_mk, fibre_out hK hdc, fibre_id hJ (ae_of_ae_map hG hdc)] with ρ a1 a2 a3 a4 a5 a6 A hA
  rw [Kernel.map_apply _ hcG, Kernel.map_apply _ hc, ← a2, ← a3] at a1
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 hA)
  have b1 : (K ρ).map c (d ⁻¹' N) = 0 := by
    rw [Measure.map_apply hc (hd hN2)]
    refine measure_mono_null (t := N ∪ {y | ¬ d (c y) = y}) (fun y hy => ?_) (measure_union_null hN3 (ae_iff.1 a5))
    by_cases h : d (c y) = y
    · left; have : d (c y) ∈ N := hy; rwa [h] at this
    · exact Or.inr h
  rw [← a1, Measure.map_apply hcG (hd hN2)] at b1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 b1, a4, a6] with x c1 c2 c3
  by_contra h
  refine c1 (hN1 ?_)
  show ¬ A (d (c (hG.mk G x)))
  rw [← c2, c3]; exact h

end IGBlueprint.Lib.N72_4Fin
