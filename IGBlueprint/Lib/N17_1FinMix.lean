import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N6_5FinHold
import IGBlueprint.CounterBands

/-!
# Node 17.1: conditional laws from finer conditional laws

`kernel_fine`: a property of the finer conditional laws which passes to mixtures holds for the coarser ones.
`mix_pieces`: independence of pieces with prescribed laws passes to mixtures.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N17_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **Conditional laws from finer ones.** -/
theorem kernel_fine {Ω X Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X}
    (hF : Measurable F) {G : Ω → Y} (hG : Measurable G) (η : Kernel Ω Ω) [IsMarkovKernel η]
    (hη : η ∘ₘ P = P) (hc : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂η ω₀, F ω = F ω₀) {R : X → Measure Y → Prop}
    (hmix : ∀ x, ∀ ρ : Measure Ω, IsProbabilityMeasure ρ → (∀ᵐ ω ∂ρ, R x (η.map G ω)) →
      R x (η.map G ∘ₘ ρ)) (hR : ∀ᵐ ω ∂P, R (F ω) (η.map G ω)) :
    ∃ θ : Kernel X Y, IsMarkovKernel θ ∧ P.map (fun ω => (F ω, G ω)) = P.map F ⊗ₘ θ ∧
      ∀ᵐ x ∂P.map F, R x (θ x) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  set κ : Kernel X Ω := condDistrib id F P with hκ
  have hj : (P.map F) ⊗ₘ κ = P.map fun ω => (F ω, ω) := compProd_map_condDistrib hF.aemeasurable aemeasurable_id
  have hm : Measurable fun ω => (F ω, ω) := hF.prodMk measurable_id
  have hGm : IsMarkovKernel (η.map G) := Kernel.IsMarkovKernel.map _ hG
  have : IsProbabilityMeasure (P.map F) := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω => (F ω, G ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hF.prodMk hG).aemeasurable).2 inferInstance
  refine ⟨η.map G ∘ₖ κ, inferInstance, ?_, ?_⟩
  · refine Measure.ext_prod fun {A B} hA hB => ?_
    rw [Measure.map_apply (hF.prodMk hG) (hA.prod hB), Measure.compProd_apply_prod hA hB]
    set g : Ω → ℝ≥0∞ := fun ω => η ω (G ⁻¹' B) with hg
    have hgm : Measurable g := Kernel.measurable_coe _ (hG hB)
    have h1 : ∀ x, (η.map G ∘ₖ κ) x B = ∫⁻ ω, g ω ∂κ x := fun x => by
      rw [Kernel.comp_apply' _ _ _ hB]
      exact lintegral_congr fun ω => Kernel.map_apply' _ hG _ hB
    have h2 : ∫⁻ x in A, (η.map G ∘ₖ κ) x B ∂(P.map F) = ∫⁻ ω in F ⁻¹' A, g ω ∂P := by
      simp_rw [h1]
      have hg2 : Measurable fun z : X × Ω => g z.2 := hgm.comp measurable_snd
      have h4 := Measure.setLIntegral_compProd (μ := P.map F) (κ := κ) (f := fun z : X × Ω => g z.2)
        hg2 hA MeasurableSet.univ
      simp only [Measure.restrict_univ] at h4
      rw [← h4, hj, setLIntegral_map (hA.prod MeasurableSet.univ) hg2 hm]
      congr 2
      ext ω; simp
    have hS : MeasurableSet (F ⁻¹' A ∩ G ⁻¹' B) := (hF hA).inter (hG hB)
    have h3 : P (F ⁻¹' A ∩ G ⁻¹' B) = ∫⁻ ω, η ω (F ⁻¹' A ∩ G ⁻¹' B) ∂P := by
      conv_lhs => rw [← hη]
      exact Measure.bind_apply hS (Kernel.measurable _).aemeasurable
    show P (F ⁻¹' A ∩ G ⁻¹' B) = _
    rw [h2, h3, ← lintegral_indicator (hF hA)]
    refine lintegral_congr_ae ?_
    filter_upwards [hc] with ω h
    by_cases hω : ω ∈ F ⁻¹' A
    · rw [indicator_of_mem hω]
      refine measure_congr ?_
      filter_upwards [h] with ω' h'
      refine propext ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      show F ω' ∈ A
      rw [h']; exact hω
    · rw [indicator_of_notMem hω]
      refine measure_mono_null (inter_subset_left) (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [h] with ω' h' hn
      exact hω (show F ω ∈ A from h' ▸ hn)
  · have hdiag : MeasurableSet {z : X × Ω | F z.2 = z.1} :=
      measurableSet_eq_fun (hF.comp measurable_snd) measurable_fst
    have h2 : ∀ᵐ z ∂(P.map F) ⊗ₘ κ, F z.2 = z.1 := by
      rw [hj]; exact (ae_map_iff hm.aemeasurable hdiag).2 (.of_forall fun ω => rfl)
    set N := toMeasurable P {ω | ¬ R (F ω) (η.map G ω)} with hN
    have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hR
    have h3 : ∀ᵐ z ∂(P.map F) ⊗ₘ κ, z.2 ∉ N := by
      rw [hj]
      refine (ae_map_iff hm.aemeasurable ((measurableSet_toMeasurable _ _).compl.preimage measurable_snd)).2 ?_
      exact measure_eq_zero_iff_ae_notMem.1 hN0
    filter_upwards [Measure.ae_ae_of_ae_compProd (h2.and h3)] with x hx
    rw [Kernel.comp_apply]
    refine hmix x (κ x) inferInstance ?_
    filter_upwards [hx] with ω h
    by_contra hn
    exact h.2 (subset_toMeasurable _ _ (show ¬ R (F ω) (η.map G ω) by rw [h.1]; exact hn))

theorem measurable_piece (C : Chamber) : Measurable C.piece := by
  have h1 : ∀ x : Sph, Measurable fun c : Curve => c.firstTime {x} := fun x =>
    N2_9.measurable_firstTime isClosed_singleton
  exact CurveMeas.measurable_part.comp (measurable_id.prodMk ((h1 _).prodMk (h1 _)))

/-- **Independent pieces with given laws pass to mixtures.** -/
theorem mix_pieces {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ] (θ : Kernel Ω Curve)
    [IsMarkovKernel θ] {D : Set Chamber} {K : Chamber → Measure Curve}
    (h : ∀ᵐ ω ∂ρ, (∀ C ∈ D, HasLawOn (θ ω) C.piece (K C)) ∧
      ∀ n : ℕ, ∀ f : Fin n → Chamber, Function.Injective f → (∀ i, f i ∈ D) →
        iIndepFun (fun i => (f i).piece) (θ ω)) :
    (∀ C ∈ D, HasLawOn (θ ∘ₘ ρ) C.piece (K C)) ∧
      ∀ n : ℕ, ∀ f : Fin n → Chamber, Function.Injective f → (∀ i, f i ∈ D) →
        iIndepFun (fun i => (f i).piece) (θ ∘ₘ ρ) := by
  have hb : ∀ S : Set Curve, MeasurableSet S → (θ ∘ₘ ρ) S = ∫⁻ ω, θ ω S ∂ρ := fun S hS =>
    Measure.bind_apply hS (Kernel.measurable _).aemeasurable
  have h1 : ∀ C ∈ D, ∀ B : Set Curve, MeasurableSet B → (θ ∘ₘ ρ) (C.piece ⁻¹' B) = K C B := by
    intro C hC B hB
    rw [hb _ (measurable_piece C hB), show K C B = ∫⁻ _, K C B ∂ρ by simp]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with ω hω
    rw [← (hω.1 C hC).2, Measure.map_apply (measurable_piece C) hB]
  refine ⟨fun C hC => ⟨(measurable_piece C).aemeasurable, ?_⟩, fun n f hf hD => ?_⟩
  · ext B hB
    rw [Measure.map_apply (measurable_piece C) hB, h1 C hC B hB]
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    rw [hb _ (Finset.measurableSet_biInter _ fun i hi => measurable_piece _ (hsets i hi)),
      Finset.prod_congr rfl fun i hi => h1 (f i) (hD i) (sets i) (hsets i hi),
      show ∏ i ∈ S, K (f i) (sets i) = ∫⁻ _, ∏ i ∈ S, K (f i) (sets i) ∂ρ by simp]
    refine lintegral_congr_ae ?_
    filter_upwards [h] with ω hω
    rw [(iIndepFun_iff_measure_inter_preimage_eq_mul.1 (hω.2 n f hf hD)) S hsets]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← (hω.1 _ (hD i)).2, Measure.map_apply (measurable_piece _) (hsets i hi)]

end IGBlueprint.Lib.N17_1Fin
