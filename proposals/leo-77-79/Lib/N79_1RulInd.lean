import IGBlueprint.Lib.AeFactor

/-!
# Node 79.1, step 1b: transport of independence

`indep_map`, `indep_map_two`: independence under an image law. `indep_split`: one variable of an independent family is independent of
the others. `given_const`: independence as a conditional law which does not depend on the condition.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N79_1Rul

variable {Ω Ω' S α β : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β] {Q : Measure Ω}

theorem indep_map {B : Ω → Ω'} (hB : AEMeasurable B Q) {f : S → Ω' → α} (hf : ∀ i, Measurable (f i))
    (h : iIndepFun (fun i ω => f i (B ω)) Q) : iIndepFun f (Q.map B) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s a ha
  have h1 := h s ha
  have h2 : MeasurableSet (⋂ i ∈ s, f i ⁻¹' a i) := .biInter s.countable_toSet fun i hi => hf i (ha i hi)
  rw [Measure.map_apply_of_aemeasurable hB h2, Finset.prod_congr rfl fun i hi =>
    Measure.map_apply_of_aemeasurable hB (hf i (ha i hi)), preimage_iInter₂]
  exact h1

theorem indep_map_two {B : Ω → Ω'} (hB : AEMeasurable B Q) {f : Ω' → α} {g : Ω' → β} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun (fun ω => f (B ω)) (fun ω => g (B ω)) Q) : IndepFun f g (Q.map B) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  rw [Measure.map_apply_of_aemeasurable hB ((hf hs).inter (hg ht)), Measure.map_apply_of_aemeasurable hB (hf hs),
    Measure.map_apply_of_aemeasurable hB (hg ht)]
  exact h s t hs ht

theorem indep_split_meas {X : S → Ω → α} (hX : ∀ i, Measurable (X i)) (h : iIndepFun X Q) (T : Set S) {j : S} (hj : j ∉ T) :
    IndepFun (fun ω (i : T) => X i ω) (X j) Q := by
  have h1 := indep_iSup_of_disjoint (fun i => (hX i).comap_le) h (S := T) (T := {j}) (disjoint_singleton_right.2 hj)
  rw [iSup_singleton] at h1
  refine indep_of_indep_of_le_left h1 ?_
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup₂_of_le i.1 i.2 le_rfl

theorem indep_split [Countable S] {X : S → Ω → α} (hX : ∀ i, AEMeasurable (X i) Q) (h : iIndepFun X Q) (T : Set S) {j : S}
    (hj : j ∉ T) : IndepFun (fun ω (i : T) => X i ω) (X j) Q := by
  have h1 := indep_split_meas (fun i => (hX i).measurable_mk) (h.congr fun i => (hX i).ae_eq_mk) T hj
  refine h1.congr ?_ (hX j).ae_eq_mk.symm
  filter_upwards [ae_all_iff.2 fun i => (hX i).ae_eq_mk] with ω h2
  funext i
  exact (h2 i).symm

theorem given_const [IsProbabilityMeasure Q] {f : Ω → α} {g : Ω → β} (hf : AEMeasurable f Q) (hg : AEMeasurable g Q)
    (h : IndepFun f g Q) : Given Q f g fun _ => Q.map g := by
  refine ⟨hf, hg, aemeasurable_const, .of_forall fun _ => (Measure.isProbabilityMeasure_map_iff hg).2 inferInstance, fun A B hA hB => ?_⟩
  have h1 := h.measure_inter_preimage_eq_mul A B hA hB
  rw [setLIntegral_const, Measure.map_apply_of_aemeasurable hg hB, mul_comm]
  exact h1

end IGBlueprint.Lib.N79_1Rul
