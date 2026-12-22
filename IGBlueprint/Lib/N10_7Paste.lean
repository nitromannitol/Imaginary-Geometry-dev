import IGBlueprint.Lib.N10_7Defs
import IGBlueprint.Lib.CurveBorel

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! Node 10.7: one sample carrying every comparison pair, glued over the
common field. -/

namespace IGBlueprint.Lib.N10_7

private theorem given_of_map {Ω Ω' X Y : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Ω} {φ : Ω → Ω'} (hφ : Measurable φ)
    {F : Ω' → X} {G : Ω' → Y} {K : X → Measure Y} (h : Given (μ.map φ) F G K) :
    Given μ (F ∘ φ) (G ∘ φ) K := by
  obtain ⟨hF,hG,hK,hp,hj⟩ := h
  have hmap : μ.map (F ∘ φ) = (μ.map φ).map F :=
    (AEMeasurable.map_map_of_aemeasurable hF hφ.aemeasurable).symm
  refine ⟨hF.comp_measurable hφ, hG.comp_measurable hφ, by rwa [hmap], by rwa [hmap], ?_⟩
  intro A B hA hB
  have hs : NullMeasurableSet (F ⁻¹' A) (μ.map φ) := hF.nullMeasurable hA
  have ht : NullMeasurableSet {ω | F ω ∈ A ∧ G ω ∈ B} (μ.map φ) :=
    hs.inter (hG.nullMeasurable hB)
  have hf : AEMeasurable (fun ω => K (F ω) B) (μ.map φ) :=
    (Measure.measurable_coe hB).comp_aemeasurable (hK.comp_aemeasurable hF)
  have h₁ := hj A B hA hB
  rw [Measure.map_apply₀ hφ.aemeasurable ht, ← lintegral_indicator₀ hs,
    lintegral_map' (hf.indicator₀ hs) hφ.aemeasurable] at h₁
  have h₂ : NullMeasurableSet (φ ⁻¹' (F ⁻¹' A)) μ := hs.preimage
    ⟨hφ, Measure.AbsolutelyContinuous.rfl⟩
  change μ (φ ⁻¹' {ω | F ω ∈ A ∧ G ω ∈ B})
    = ∫⁻ ω in φ ⁻¹' (F ⁻¹' A), K (F (φ ω)) B ∂μ
  rw [h₁, ← lintegral_indicator₀ h₂]
  rfl

private theorem glue_legs {X C ι : Type} [MeasurableSpace X] [MeasurableSpace C]
    [StandardBorelSpace C] [Nonempty C] [DecidableEq ι] [MeasurableSpace ι]
    (μ : Measure X) [IsProbabilityMeasure μ] (J : ι → Measure (X × C)) (s : Finset ι)
    (hJ : ∀ i ∈ s, IsProbabilityMeasure (J i)) (hf : ∀ i ∈ s, (J i).map Prod.fst = μ) :
    ∃ P : Measure (X × (ι → C)), IsProbabilityMeasure P ∧ P.map Prod.fst = μ ∧
      ∀ i ∈ s, P.map (fun p => (p.1,p.2 i)) = J i := by
  induction s using Finset.induction_on with
  | empty =>
    have hg : Measurable (fun x : X => (x, fun _ : ι => Classical.arbitrary C)) :=
      measurable_id.prodMk measurable_const
    refine ⟨μ.map (fun x => (x, fun _ => Classical.arbitrary C)),
      (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance, ?_, by simp⟩
    rw [Measure.map_map measurable_fst hg]
    exact Measure.map_id
  | @insert a s ha ih =>
    obtain ⟨P,hP,hfst,hs⟩ := ih (fun i hi => hJ i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    letI : IsProbabilityMeasure P := hP
    letI : IsProbabilityMeasure (J a) := hJ a (Finset.mem_insert_self _ _)
    set κ : Kernel X C := (J a).condKernel with hκ
    set η : Kernel (X × (ι → C)) C := κ.comap Prod.fst measurable_fst with hη
    set u : (X × (ι → C)) × C → X × (ι → C) :=
      fun q => (q.1.1, Function.update q.1.2 a q.2) with hu
    have hum : Measurable u := by
      refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i => ?_)
      by_cases hi : i = a
      · subst hi
        simpa only [Function.update_self] using measurable_snd
      · simp only [Function.update_of_ne hi]
        exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have hQ : (P ⊗ₘ η).map Prod.fst = P := Measure.fst_compProd P η
    have hpr : ∀ i : ι, Measurable (fun p : X × (ι → C) => (p.1,p.2 i)) := fun i =>
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    refine ⟨(P ⊗ₘ η).map u, (Measure.isProbabilityMeasure_map_iff hum.aemeasurable).2 inferInstance, ?_, ?_⟩
    · rw [Measure.map_map measurable_fst hum]
      have h : (Prod.fst ∘ u) = Prod.fst ∘ Prod.fst := rfl
      rw [h, ← Measure.map_map measurable_fst measurable_fst, hQ, hfst]
    intro i hi
    rw [Measure.map_map (hpr i) hum]
    by_cases hia : i = a
    swap
    · have h : (fun p : X × (ι → C) => (p.1,p.2 i)) ∘ u
          = (fun p : X × (ι → C) => (p.1,p.2 i)) ∘ Prod.fst := by
        funext q
        simp only [Function.comp_apply, hu, Function.update_of_ne hia]
      rw [h, ← Measure.map_map (hpr i) measurable_fst, hQ]
      exact hs i ((Finset.mem_insert.1 hi).resolve_left hia)
    subst hia
    have h : (fun p : X × (ι → C) => (p.1,p.2 i)) ∘ u = fun q => (q.1.1,q.2) := by
      funext q
      simp only [Function.comp_apply, hu, Function.update_self]
    rw [h]
    have hdis : μ ⊗ₘ κ = J i := by
      rw [← hf i (Finset.mem_insert_self _ _)]
      exact (J i).disintegrate κ
    rw [← hdis]
    have hm : Measurable (fun q : (X × (ι → C)) × C => (q.1.1,q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    ext S hS
    rw [Measure.map_apply hm hS, Measure.compProd_apply (hm hS), Measure.compProd_apply hS,
      ← hfst, lintegral_map (Kernel.measurable_kernel_prodMk_left hS) measurable_fst]
    rfl

theorem paste107Core (ok : Leg → HField × Curve → Prop) {T : TailPlan} {r : SideRun} {e : End} {m : ℕ} {d : ℝ}
    (B : Leg → ℝ) (hμ : IsProbabilityMeasure r.law)
    (hp : ∀ i : Leg, i.2 < m → ∃ J, Pair107Core T r e i d (ok i) (B i) J) :
    ∃ P, T.samples r e m P ∧ ∀ i : Leg, i.2 < m →
      Pair107Core T r e i d (ok i) (B i) (P.map (project107 i)) := by
  letI : IsProbabilityMeasure r.law := hμ
  choose! J hJ using hp
  set L : Finset Leg := (Finset.univ : Finset Bool) ×ˢ Finset.range m with hL
  have hmem : ∀ i : Leg, i ∈ L ↔ i.2 < m := fun i => by
    rw [hL, Finset.mem_product, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _,h⟩⟩
  obtain ⟨P,hP,hfst,hpr⟩ := glue_legs r.law J L
    (fun i hi => (hJ i ((hmem i).1 hi)).2.1) (fun i hi => (hJ i ((hmem i).1 hi)).2.2.1)
  have hproj : ∀ i : Leg, i.2 < m → P.map (project107 i) = J i := fun i hi =>
    hpr i ((hmem i).2 hi)
  refine ⟨P, ⟨hP,hfst,?_⟩, fun i hi => by rw [hproj i hi]; exact hJ i hi⟩
  intro i hi
  obtain ⟨hA,_,_,hg,_⟩ := hJ i hi
  set A : Set HField := {h | T.available r e i h} with hAdef
  obtain ⟨A', _, hA'm, hae⟩ := hA.exists_measurable_superset_ae_eq
  have hf : Measurable (project107 i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hPfst : Measure.QuasiMeasurePreserving (Prod.fst : HField × (Leg → Curve) → HField)
      P r.law := ⟨measurable_fst, by rw [hfst]⟩
  have hJfst : Measure.QuasiMeasurePreserving (Prod.fst : HField × Curve → HField)
      (J i) r.law := ⟨measurable_fst, by rw [(hJ i hi).2.2.1]⟩
  have h₁ : (J i).restrict {p | T.available r e i p.1}
      = (J i).restrict (Prod.fst ⁻¹' A') :=
    Measure.restrict_congr_set (hJfst.preimage_ae_eq hae.symm)
  have h₂ : P.restrict {p | T.available r e i p.1} = P.restrict (Prod.fst ⁻¹' A') :=
    Measure.restrict_congr_set (hPfst.preimage_ae_eq hae.symm)
  have h₃ : (J i).restrict (Prod.fst ⁻¹' A')
      = (P.restrict (Prod.fst ⁻¹' A')).map (project107 i) := by
    rw [← hproj i hi, Measure.restrict_map hf (measurable_fst hA'm)]
    rfl
  rw [h₁, h₃] at hg
  rw [h₂]
  exact given_of_map hf hg

end IGBlueprint.Lib.N10_7
