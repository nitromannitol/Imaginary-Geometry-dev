import IGBlueprint.Lib.N34_4FibreRead
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! A value which is a function of a record `d` and a field `F`, and whose joint law with `F`, given `d`, depends
on the code `B` only, is a function of the code and the field (node 34.4). Measure theory only. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N34_4

private theorem set_lmap {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {g : α → β} (hg : AEMeasurable g μ) {s : Set β} (hs : MeasurableSet s) {f : β → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ y in s, f y ∂μ.map g = ∫⁻ x in g ⁻¹' s, f (g x) ∂μ := by
  rw [Measure.restrict_map_of_aemeasurable hg hs, lintegral_map' hf.aemeasurable hg.restrict]

theorem fun_of_code {X D Bc Fc : Type} [MeasurableSpace X] [MeasurableSpace D] [MeasurableSpace Bc]
    [MeasurableSpace Fc] (J : Measure X) [IsFiniteMeasure J] (d : X → D) (B : X → Bc) (F : X → Fc)
    (E : X → Bool) (μ : Bc → Measure (Fc × Bool)) (hμm : AEMeasurable μ (J.map B))
    (hE : Recovers J (fun x => (d x, F x)) E)
    (hμ : Given J (fun x => (d x, B x)) (fun x => (F x, E x)) (fun p => μ p.2)) :
    Recovers J (fun x => (B x, F x)) E := by
  obtain ⟨hdF, φ, hφ, hφe⟩ := hE
  obtain ⟨hG, hY, -, hprob, hrect⟩ := hμ
  set G : X → D × Bc := fun x => (d x, B x) with hGdef
  have hBm : AEMeasurable B J := measurable_snd.comp_aemeasurable hG
  have hFm : AEMeasurable F J := measurable_snd.comp_aemeasurable hdF
  have hEm : AEMeasurable E J := measurable_snd.comp_aemeasurable hY
  have hBF : AEMeasurable (fun x => (B x, F x)) J := hBm.prodMk hFm
  have hGF : AEMeasurable (fun x => (G x, F x)) J := hG.prodMk hFm
  -- a finite kernel for the law given the code
  have hGB : (J.map G).map Prod.snd = J.map B :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hG
  have hpB : ∀ᵐ b ∂J.map B, IsProbabilityMeasure (μ b) := by
    have h1 : ∀ᵐ x ∂J, IsProbabilityMeasure (μ (B x)) := by
      filter_upwards [ae_of_ae_map hG hprob] with x hx using hx
    have hmk : ∀ᵐ b ∂J.map B, hμm.mk μ b = μ b := by
      filter_upwards [hμm.ae_eq_mk] with b hb using hb.symm
    have h2 : ∀ᵐ b ∂J.map B, hμm.mk μ b univ = 1 := by
      refine (ae_map_iff hBm ?_).2 ?_
      · exact ((Measure.measurable_coe MeasurableSet.univ).comp hμm.measurable_mk)
          (measurableSet_singleton 1)
      · filter_upwards [h1, ae_of_ae_map hBm hmk] with x hx hx'
        rw [hx']
        exact hx.measure_univ
    filter_upwards [h2, hmk] with b hb hb'
    rw [hb'] at hb
    exact ⟨hb⟩
  obtain ⟨K, hKfin, hKe⟩ := exists_finite_version hμm hpB
  have hKx : ∀ᵐ x ∂J, K (B x) = μ (B x) := ae_of_ae_map hBm hKe
  have hrect' : ∀ (A : Set (D × Bc)) (S : Set (Fc × Bool)), MeasurableSet A → MeasurableSet S →
      J {x | G x ∈ A ∧ (F x, E x) ∈ S} = ∫⁻ x in G ⁻¹' A, K (B x) S ∂J := by
    intro A S hA hS
    rw [hrect A S hA hS]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hKx] with x hx
    rw [hx]
  have hbase : ∀ (A : Set (D × Bc)) (u : Set Fc), MeasurableSet A → MeasurableSet u →
      J {x | G x ∈ A ∧ F x ∈ u} = ∫⁻ x in G ⁻¹' A, K.fst (B x) u ∂J := by
    intro A u hA hu
    have h := hrect' A (u ×ˢ univ) hA (hu.prod MeasurableSet.univ)
    simp only [mem_prod, mem_univ, and_true] at h
    rw [h]
    refine lintegral_congr fun x => ?_
    rw [Kernel.fst_apply' _ _ hu]
    exact congrArg _ (by ext y; simp)
  -- the joint laws
  have hlawG : J.map (fun x => (G x, F x)) = (J.map G) ⊗ₘ (K.fst.comap Prod.snd measurable_snd) := by
    refine Measure.ext_prod fun {s u} hs hu => ?_
    rw [Measure.map_apply_of_aemeasurable hGF (hs.prod hu), Measure.compProd_apply_prod hs hu,
      set_lmap J hG hs (Kernel.measurable_coe _ hu)]
    exact hbase s u hs hu
  have hlaw : J.map (fun x => (B x, F x)) = (J.map B) ⊗ₘ K.fst := by
    refine Measure.ext_prod fun {t u} ht hu => ?_
    rw [Measure.map_apply_of_aemeasurable hBF (ht.prod hu), Measure.compProd_apply_prod ht hu,
      set_lmap J hBm ht (Kernel.measurable_coe _ hu)]
    have h := hbase (univ ×ˢ t) u (MeasurableSet.univ.prod ht) hu
    have h1 : {x | G x ∈ univ ×ˢ t ∧ F x ∈ u} = (fun x => (B x, F x)) ⁻¹' (t ×ˢ u) := by
      ext x; simp [G]
    have h2 : G ⁻¹' (univ ×ˢ t) = B ⁻¹' t := by
      ext x; simp [G]
    rwa [h1, h2] at h
  -- the density of the event `E`
  set ν0 := J.map (fun x => (B x, F x)) with hν0
  set ν1 := (J.restrict {x | E x = true}).map (fun x => (B x, F x)) with hν1
  have hle : ν1 ≤ ν0 := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [hν1, hν0, Measure.map_apply_of_aemeasurable hBF.restrict hs,
      Measure.map_apply_of_aemeasurable hBF hs]
    exact Measure.restrict_apply_le _ _
  have : IsFiniteMeasure ν0 := by rw [hν0]; infer_instance
  have : IsFiniteMeasure ν1 := by rw [hν1]; infer_instance
  set ρ := ν1.rnDeriv ν0 with hρdef
  have hρ : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hρν : ν0.withDensity ρ = ν1 :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle)
  set Q : Set Fc → Bc → ℝ≥0∞ := fun u b => ∫⁻ f in u, ρ (b, f) ∂(K.fst b) with hQdef
  have hQm : ∀ u, MeasurableSet u → Measurable (Q u) := fun u hu =>
    Measurable.setLIntegral_kernel_prod_right (f := fun b f => ρ (b, f)) hρ hu
  have hQP : ∀ u : Set Fc, MeasurableSet u → ∀ᵐ b ∂J.map B, K b (u ×ˢ {true}) = Q u b := by
    intro u hu
    have hS : MeasurableSet (u ×ˢ ({true} : Set Bool)) := hu.prod (measurableSet_singleton _)
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Kernel.measurable_coe K hS) (hQm u hu)
      fun t ht _ => ?_
    have h1 : ∫⁻ b in t, Q u b ∂J.map B = ν1 (t ×ˢ u) := by
      rw [← hρν, withDensity_apply _ (ht.prod hu), hlaw, Measure.setLIntegral_compProd hρ ht hu]
    have h2 : ∫⁻ b in t, K b (u ×ˢ {true}) ∂J.map B
        = J {x | G x ∈ univ ×ˢ t ∧ (F x, E x) ∈ u ×ˢ {true}} := by
      rw [set_lmap J hBm ht (Kernel.measurable_coe K hS),
        hrect' _ _ (MeasurableSet.univ.prod ht) hS]
      have : G ⁻¹' (univ ×ˢ t) = B ⁻¹' t := by
        ext x; simp [G]
      rw [this]
    rw [h1, h2, hν1, Measure.map_apply_of_aemeasurable hBF.restrict (ht.prod hu),
      Measure.restrict_apply₀ (hBF.restrict.nullMeasurableSet_preimage (ht.prod hu))]
    congr 1
    ext x
    simp only [G, mem_setOf_eq, mem_prod, mem_univ, true_and, mem_singleton_iff, mem_inter_iff,
      mem_preimage]
    tauto
  -- the density is the indicator of `E`
  set S : Set ((D × Bc) × Fc) := {t | φ (t.1.1, t.2) = true} with hSdef
  have hSm : MeasurableSet S :=
    (hφ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (measurableSet_singleton true)
  set ν := J.map (fun x => (G x, F x)) with hν
  have : IsFiniteMeasure ν := by rw [hν]; infer_instance
  have hρ' : Measurable fun t : (D × Bc) × Fc => ρ (t.1.2, t.2) :=
    hρ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hmeas : ν.withDensity (fun t => ρ (t.1.2, t.2)) = ν.withDensity (S.indicator 1) := by
    rw [withDensity_indicator_one hSm]
    have : IsFiniteMeasure (ν.withDensity fun t => ρ (t.1.2, t.2)) := by
      refine isFiniteMeasure_withDensity ?_
      have h1 : ∫⁻ t, ρ (t.1.2, t.2) ∂ν = ∫⁻ p, ρ p ∂ν0 := by
        rw [hν, hν0, lintegral_map' hρ'.aemeasurable hGF, lintegral_map' hρ.aemeasurable hBF]
      rw [h1, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hρν]
      exact measure_ne_top _ _
    refine Measure.ext_prod fun {s u} hs hu => ?_
    have hS1 : MeasurableSet (u ×ˢ ({true} : Set Bool)) := hu.prod (measurableSet_singleton _)
    have h1 : (ν.withDensity fun t => ρ (t.1.2, t.2)) (s ×ˢ u) = ∫⁻ x in G ⁻¹' s, Q u (B x) ∂J := by
      have hQm' : Measurable (fun p : D × Bc => Q u p.2) := (hQm u hu).comp measurable_snd
      rw [withDensity_apply _ (hs.prod hu), hlawG, Measure.setLIntegral_compProd hρ' hs hu]
      exact set_lmap J hG hs hQm'
    have h2 : (ν.restrict S) (s ×ˢ u) = J {x | G x ∈ s ∧ (F x, E x) ∈ u ×ˢ {true}} := by
      rw [Measure.restrict_apply (hs.prod hu), hν,
        Measure.map_apply_of_aemeasurable hGF ((hs.prod hu).inter hSm)]
      refine measure_congr (Filter.eventuallyEq_set.2 ?_)
      filter_upwards [hφe] with x hx
      simp only [S, mem_preimage, mem_inter_iff, mem_prod, mem_setOf_eq, mem_singleton_iff, G]
      rw [hx]
      tauto
    rw [h1, h2, hrect' s _ hs hS1]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_of_ae_map hBm (hQP u hu)] with x hx using hx.symm
  have hae := (withDensity_eq_iff_of_sigmaFinite hρ'.aemeasurable
    ((measurable_one.indicator hSm).aemeasurable)).1 hmeas
  refine ⟨hBF, fun p => decide (ρ p = 1), ?_, ?_⟩
  · refine measurable_to_bool ?_
    have : (fun p => decide (ρ p = 1)) ⁻¹' {true} = ρ ⁻¹' {1} := by
      ext p; simp
    rw [this]
    exact hρ (measurableSet_singleton 1)
  · filter_upwards [ae_of_ae_map hGF hae, hφe] with x hx hx'
    have hx2 : ρ (B x, F x) = S.indicator 1 (G x, F x) := hx
    by_cases hc : E x = true
    · have : (G x, F x) ∈ S := by
        show φ (d x, F x) = true
        rw [hx', hc]
      rw [indicator_of_mem this] at hx2
      simp [hx2, hc]
    · have : (G x, F x) ∉ S := by
        intro h
        exact hc (by rw [← hx']; exact h)
      rw [indicator_of_notMem this] at hx2
      simp only [Bool.not_eq_true] at hc
      simp [hx2, hc]

end IGBlueprint.Lib.N34_4
