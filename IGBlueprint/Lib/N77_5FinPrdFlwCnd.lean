import IGBlueprint.Lib.N77_5FinPrdMix
import IGBlueprint.Lib.N77_5Second

/-!
# 77.5, the law given the first path: conditional laws under the law given the retained data

`cond_data`: what holds of the conditional law of the second path given the first one, holds also under almost every conditional law of
the pair given data of the first path (`N77_5Second.conditional_of_data` without measurability of the data).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N77_5FinPrd.Flw

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N77_5FinPrd IGBlueprint.Lib.N77_5Second

theorem cond_data (P : Measure DirectedPair) [IsProbabilityMeasure P] {R₁ : Curve → Measure Curve → Prop}
    (h : Conditional P Prod.fst Prod.snd R₁) {D : Type} [MeasurableSpace D] [StandardBorelSpace D] [Nonempty D]
    (R : Curve → D) (T : Set Curve) (hR : AEMeasurable (fun x : DirectedPair => R x.1) P)
    (hT : NullMeasurableSet {x : DirectedPair | x.1 ∈ T} P) (K : Kernel D DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | x.1 ∈ T}).map fun x => R x.1) ⊗ₘ K) =
      (P.restrict {x | x.1 ∈ T}).map fun x => (R x.1, x)) :
    ∀ᵐ w ∂((P.restrict {x | x.1 ∈ T}).map fun x => R x.1), Conditional (K w) Prod.fst Prod.snd R₁ := by
  obtain ⟨R', hR', hRe⟩ := aemeasurable_fst P R hR
  have hTa : AEMeasurable (fun x : DirectedPair => decide (x.1 ∈ T)) P := by
    have h1 : NullMeasurable (fun x : DirectedPair => decide (x.1 ∈ T)) P := by
      intro s _
      have e : (fun x : DirectedPair => decide (x.1 ∈ T)) ⁻¹' s =
          (if true ∈ s then {x | x.1 ∈ T} else ∅) ∪ (if false ∈ s then {x | x.1 ∈ T}ᶜ else ∅) := by
        ext x
        by_cases hx : x.1 ∈ T <;> by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s <;> simp [hx, h1, h2]
      rw [e]
      refine NullMeasurableSet.union ?_ ?_
      · split_ifs; exacts [hT, nullMeasurableSet_empty]
      · split_ifs; exacts [hT.compl, nullMeasurableSet_empty]
    exact h1.aemeasurable
  obtain ⟨t, ht, hte⟩ := aemeasurable_fst P (fun c => decide (c ∈ T)) hTa
  have hTe : ∀ᵐ x ∂P, x.1 ∈ T ↔ t x.1 = true := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hte] with x hx
    rw [← hx, decide_eq_true_iff]
  have hT'm : MeasurableSet {c | t c = true} := ht (measurableSet_singleton true)
  have hQ : P.restrict {x | x.1 ∈ T} = P.restrict {x | x.1 ∈ {c | t c = true}} :=
    Measure.restrict_congr_set (hTe.mono fun x h => propext h)
  have hRQ : ∀ᵐ x ∂P.restrict {x | x.1 ∈ {c | t c = true}}, R x.1 = R' x.1 :=
    ae_restrict_of_ae (ae_of_ae_map measurable_fst.aemeasurable hRe)
  have h1 : (P.restrict {x | x.1 ∈ T}).map (fun x => R x.1) =
      (P.restrict {x | x.1 ∈ {c | t c = true}}).map fun x => R' x.1 := by
    rw [hQ]; exact Measure.map_congr hRQ
  have h2 : (P.restrict {x | x.1 ∈ T}).map (fun x => (R x.1, x)) =
      (P.restrict {x | x.1 ∈ {c | t c = true}}).map fun x => (R' x.1, x) := by
    rw [hQ]; exact Measure.map_congr (hRQ.mono fun x h => by simp only [h])
  rw [h1, h2] at hK
  rw [h1]
  exact conditional_of_data P _ h R' hR' _ hT'm K hK

/-- An almost sure property of the pair holds under almost every conditional law of the second path. -/
theorem ae_given {μ : Measure DirectedPair} [IsProbabilityMeasure μ] {κ : Curve → Measure Curve} (h : Given μ Prod.fst Prod.snd κ)
    {Q : Curve → Curve → Prop} (hQ : ∀ᵐ x ∂μ, Q x.1 x.2) : ∀ᵐ X ∂μ.map Prod.fst, ∀ᵐ Y ∂κ X, Q X Y := by
  obtain ⟨L, hL, hLK, hPG⟩ := N1_1.map_pair_eq_compProd h
  set N := toMeasurable μ {x : DirectedPair | ¬ Q x.1 x.2} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ∀ᵐ x ∂μ, x ∉ N := measure_eq_zero_iff_ae_notMem.1 (by rw [hN, measure_toMeasurable]; exact ae_iff.1 hQ)
  have h3 : ∀ᵐ x ∂(μ.map Prod.fst) ⊗ₘ L, x ∉ N := by
    rw [← hPG]
    exact (ae_map_iff (measurable_fst.prodMk measurable_snd).aemeasurable hNm.compl).2 hN0
  filter_upwards [Measure.ae_ae_of_ae_compProd h3, hLK] with X a1 a2
  rw [← a2]
  filter_upwards [a1] with Y hY
  by_contra hn
  exact hY (subset_toMeasurable μ _ hn)

end IGBlueprint.Lib.N77_5FinPrd.Flw
