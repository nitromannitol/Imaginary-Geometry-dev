import IGBlueprint.S24WindowData
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N37_3Uniq
import IGBlueprint.Lib.N22_1FiberUniqueRead
import Mathlib.Analysis.Complex.Schwarz
import IGBlueprint.Lib.N21_1PairCodeAtom
import Mathlib.Probability.Kernel.CompProdEqIff

import IGBlueprint.Lib.N24_2_Run

/-! # 24.2: restrict the two conditional kernels to the tie event -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem tied_kernel {P Q : Measure Run} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {L : Measure (Run × Run)} [IsProbabilityMeasure L]
    (hP : L.map Prod.fst = P) (hQ : L.map Prod.snd = Q)
    {f : Run → RadialCode} (hf : Measurable f) (he : P.map f = Q.map f)
    (D : Set (Run × Run)) (hD : MeasurableSet D)
    (h : ∀ᵐ c ∂P.map f, ∃ E F : Set Run,
      (∀ᵐ x ∂condDistrib id f P c, x ∈ E) ∧ (∀ᵐ y ∂condDistrib id f Q c, y ∈ F) ∧
      ∀ x ∈ E, ∀ y ∈ F, (x,y) ∈ D) :
    ∀ᵐ z ∂L, f z.1 = f z.2 → z ∈ D := by
  subst hP hQ
  set A : Set (Run × Run) := {z | f z.1 = f z.2} with hAdef
  have hf1 : Measurable (fun z : Run × Run => f z.1) := hf.comp measurable_fst
  have hf2 : Measurable (fun z : Run × Run => f z.2) := hf.comp measurable_snd
  have hA : MeasurableSet A := measurableSet_eq_fun hf1 hf2
  have hμ1 : L.map (fun z => f z.1) = (L.map Prod.fst).map f :=
    (Measure.map_map hf measurable_fst).symm
  have hμ2 : L.map (fun z => f z.2) = (L.map Prod.fst).map f :=
    (Measure.map_map hf measurable_snd).symm.trans he.symm
  let κ₁ := condDistrib id (fun z : Run × Run => f z.1) L
  let κ₂ := condDistrib id (fun z : Run × Run => f z.2) L
  have h1 : (L.map Prod.fst).map f ⊗ₘ κ₁ = L.map (fun z => (f z.1, z)) := by
    rw [← hμ1]
    exact compProd_map_condDistrib hf1.aemeasurable aemeasurable_id
  have h2 : (L.map Prod.fst).map f ⊗ₘ κ₂ = L.map (fun z => (f z.2, z)) := by
    rw [← hμ2]
    exact compProd_map_condDistrib hf2.aemeasurable aemeasurable_id
  have hres : ∀ (g : Run × Run → RadialCode), Measurable g →
      ∀ (κ : Kernel RadialCode (Run × Run)) [IsFiniteKernel κ],
      (L.map Prod.fst).map f ⊗ₘ κ = L.map (fun z => (g z, z)) →
      (L.map Prod.fst).map f ⊗ₘ κ.restrict hA = (L.restrict A).map (fun z => (g z, z)) := by
    intro g hg κ _ hk
    have hg' : Measurable (fun z => (g z, z)) := hg.prodMk measurable_id
    ext s hs
    have e : ((L.map Prod.fst).map f ⊗ₘ κ.restrict hA) s =
        ((L.map Prod.fst).map f ⊗ₘ κ) (s ∩ Prod.snd ⁻¹' A) := by
      rw [Measure.compProd_apply hs, Measure.compProd_apply (hs.inter (measurable_snd hA))]
      refine lintegral_congr fun c => ?_
      rw [Kernel.restrict_apply' _ _ _ (measurable_prodMk_left hs)]
      rfl
    rw [e, hk, Measure.map_apply hg' (hs.inter (measurable_snd hA)), Measure.map_apply hg' hs,
      Measure.restrict_apply (hg' hs)]
    rfl
  have heq : κ₁.restrict hA =ᵐ[(L.map Prod.fst).map f] κ₂.restrict hA := by
    refine Kernel.ae_eq_of_compProd_eq ?_
    rw [hres _ hf1 κ₁ h1, hres _ hf2 κ₂ h2]
    refine Measure.map_congr ?_
    filter_upwards [ae_restrict_mem hA] with z hz
    exact Prod.ext hz rfl
  have m1 : ∀ᵐ c ∂(L.map Prod.fst).map f,
      (κ₁ c).map Prod.fst = condDistrib id f (L.map Prod.fst) c := by
    have hc := condDistrib_comp (μ := L) (X := fun z : Run × Run => f z.1) (Y := id)
      hf1.aemeasurable aemeasurable_id (f := Prod.fst) measurable_fst
    have hm := condDistrib_map (ν := L) (f := Prod.fst) (X := f) (Y := id)
      hf.aemeasurable aemeasurable_id measurable_fst.aemeasurable
    rw [hμ1] at hc
    have hm' : condDistrib id f (L.map Prod.fst) =ᵐ[(L.map Prod.fst).map f]
        condDistrib (id ∘ Prod.fst) (f ∘ Prod.fst) L := by
      rw [← hμ1]; exact hm
    filter_upwards [hc, hm'] with c a b
    rw [← Kernel.map_apply _ measurable_fst, b]
    exact a.symm
  have m2 : ∀ᵐ c ∂(L.map Prod.fst).map f,
      (κ₂ c).map Prod.snd = condDistrib id f (L.map Prod.snd) c := by
    have hc := condDistrib_comp (μ := L) (X := fun z : Run × Run => f z.2) (Y := id)
      hf2.aemeasurable aemeasurable_id (f := Prod.snd) measurable_snd
    have hm := condDistrib_map (ν := L) (f := Prod.snd) (X := f) (Y := id)
      hf.aemeasurable aemeasurable_id measurable_snd.aemeasurable
    rw [hμ2] at hc
    have hm' : condDistrib id f (L.map Prod.snd) =ᵐ[(L.map Prod.fst).map f]
        condDistrib (id ∘ Prod.snd) (f ∘ Prod.snd) L := by
      rw [← hμ2]; exact hm
    filter_upwards [hc, hm'] with c a b
    rw [← Kernel.map_apply _ measurable_snd, b]
    exact a.symm
  have key : ∀ᵐ c ∂(L.map Prod.fst).map f, κ₁ c (A ∩ Dᶜ) = 0 := by
    filter_upwards [h, m1, m2, heq] with c hc a1 a2 a3
    obtain ⟨E, F, hE, hF, hEF⟩ := hc
    rw [← a1] at hE
    rw [← a2] at hF
    have hE' : ∀ᵐ z ∂κ₁ c, z.1 ∈ E := ae_of_ae_map measurable_fst.aemeasurable hE
    have hF' : ∀ᵐ z ∂κ₂ c, z.2 ∈ F := ae_of_ae_map measurable_snd.aemeasurable hF
    have h3 : (κ₁ c).restrict A = (κ₂ c).restrict A := by
      simpa only [Kernel.restrict_apply] using a3
    have hD1 : ∀ᵐ z ∂(κ₁ c).restrict A, z ∈ D := by
      have b1 : ∀ᵐ z ∂(κ₁ c).restrict A, z.1 ∈ E := ae_restrict_of_ae hE'
      have b2 : ∀ᵐ z ∂(κ₁ c).restrict A, z.2 ∈ F := by
        rw [h3]; exact ae_restrict_of_ae hF'
      filter_upwards [b1, b2] with z hz1 hz2
      exact hEF z.1 hz1 z.2 hz2
    have h4 := ae_iff.1 hD1
    rw [Measure.restrict_apply' hA] at h4
    rw [inter_comm]
    exact h4
  have hm : MeasurableSet (A ∩ Dᶜ) := hA.inter hD.compl
  have hzero : ((L.map Prod.fst).map f ⊗ₘ κ₁) (Prod.snd ⁻¹' (A ∩ Dᶜ)) = 0 := by
    rw [Measure.compProd_apply (measurable_snd hm)]
    exact (lintegral_congr_ae (g := fun _ => 0) key).trans lintegral_zero
  rw [h1, Measure.map_apply (show Measurable (fun z : Run × Run => (f z.1, z)) from hf1.prodMk measurable_id)
    (measurable_snd hm)] at hzero
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) hzero
  have hz' := Classical.not_imp.1 hz
  exact ⟨hz'.1, hz'.2⟩

end IGBlueprint.Lib.N24_2
