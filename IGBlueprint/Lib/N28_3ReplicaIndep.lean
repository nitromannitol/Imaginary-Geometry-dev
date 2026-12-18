import IGBlueprint.Lib.N28_3ReplicaLaw
import IGBlueprint.Lib.N29_2AlignedSequence

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_3
open IGBlueprint

/-- Two sequences are read from the actual conditional ray and the same
regular field, with the same Borel sequence selector for both replicas. -/
def replicaSequences {p : Seed} (S : PlanePair p → Ray) (z : ReplicaSpace p) : Fin 2 → Ray :=
  MeasurableEquiv.finTwoArrow.symm (S (z.2.1,z.1), S (z.2.2,z.1))

theorem measurable_replicaSequences {p : Seed} {S : PlanePair p → Ray} (hS : Measurable S) :
    Measurable (replicaSequences S) :=
  MeasurableEquiv.finTwoArrow.symm.measurable.comp
    ((hS.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (hS.comp ((measurable_snd.comp measurable_snd).prodMk measurable_fst)))

/-- The two-coordinate law induced by a measurable reading of independent
replicas has independent coordinate evaluations. -/
theorem iIndepFun_replica_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) [IsProbabilityMeasure ν] {f : X → Y} (hf : Measurable f) :
    iIndepFun (fun i (z : Fin 2 → Y) => z i)
      ((ν.prod ν).map (fun z => MeasurableEquiv.finTwoArrow.symm (f z.1,f z.2))) := by
  let M := ν.map f
  let E : (Fin 2 → Y) ≃ᵐ Y × Y := MeasurableEquiv.finTwoArrow
  haveI : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hmap : (ν.prod ν).map (fun z => E.symm (f z.1,f z.2)) = Measure.pi (fun _ : Fin 2 => M) := by
    apply E.measurableEmbedding.map_injective
    change ((ν.prod ν).map (E.symm ∘ Prod.map f f)).map E = _
    rw [Measure.map_map E.measurable (E.symm.measurable.comp (hf.prodMap hf))]
    have he : E ∘ (fun z : X × X => E.symm (f z.1,f z.2)) = Prod.map f f := by
      funext z
      simp [Prod.map]
    rw [show E ∘ (E.symm ∘ Prod.map f f) = Prod.map f f from he,← Measure.map_prod_map ν ν hf hf]
    exact (measurePreserving_finTwoArrow M).map_eq.symm
  rw [hmap]
  exact iIndepFun_pi (X := fun _ : Fin 2 => id) (fun _ => measurable_id.aemeasurable)

/-- Reading a Borel ray sequence from each actual ray is conditionally
independent over the real canonical representative, with the specified
conditional probability kernel on its original regular-field coordinate. -/
theorem independentOver_replicaSequences {p : Seed} (hp : p.good)
    (Q : Kernel (WPField p.r) PlaneRay) [IsMarkovKernel Q]
    (S : PlanePair p → Ray) (hS : Measurable S) :
    IndependentOver (replicaLaw p Q) (fun z => z.1.rep) (replicaSequences S) := by
  haveI := N24_5.isProb_entrance hp
  haveI : IsProbabilityMeasure (wpField p.r) := by rw [← N24_5.map_snd_entrance hp]; infer_instance
  haveI : IsProbabilityMeasure (replicaLaw p Q) := inferInstanceAs (IsProbabilityMeasure (wpField p.r ⊗ₘ (Q ×ₖ Q)))
  let Γ := replicaSequences S
  let W := Q ×ₖ Q
  let P := replicaLaw p Q
  let F := fun z : ReplicaSpace p => z.1.rep
  have hΓ : Measurable Γ := measurable_replicaSequences hS
  have hrep := N21_2.measurable_rep (N21_2.seed_r_pos hp)
  have hF : Measurable F := hrep.comp measurable_fst
  let κ := (Kernel.id ×ₖ W).map Γ
  haveI : IsMarkovKernel κ := Kernel.IsMarkovKernel.map _ hΓ
  let K := fun H : PlaneField => κ (reduceField p.r H)
  have hK : Measurable K := κ.measurable.comp (N21_2.measurable_reduce p.r)
  have hκ (y : WPField p.r) : κ y = (W y).map (fun z => Γ (y,z)) := by
    rw [show κ = (Kernel.id ×ₖ W).map Γ from rfl,Kernel.map_apply _ hΓ,
      Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hΓ measurable_prodMk_left]
    rfl
  have hField : P.map F = (wpField p.r).map ModField.rep := by
    change P.map (ModField.rep ∘ Prod.fst) = _
    rw [← Measure.map_map hrep measurable_fst,replicaLaw_field hp Q]
  refine ⟨K,⟨hF.aemeasurable,hΓ.aemeasurable,hK.aemeasurable,
    ae_of_all _ fun H => inferInstanceAs (IsProbabilityMeasure (κ (reduceField p.r H))),?_⟩,?_⟩
  · intro A B hA hB
    have hAB : MeasurableSet {z : ReplicaSpace p | F z ∈ A ∧ Γ z ∈ B} := (hF hA).inter (hΓ hB)
    change P {z : ReplicaSpace p | F z ∈ A ∧ Γ z ∈ B} = ∫⁻ z in F ⁻¹' A, K (F z) B ∂P
    rw [show P = wpField p.r ⊗ₘ W from rfl,Measure.compProd_apply hAB]
    have hright : (∫⁻ z in F ⁻¹' A, K (F z) B ∂P) = ∫⁻ y in ModField.rep ⁻¹' A, κ y B ∂wpField p.r := by
      have hKB : Measurable (fun H : PlaneField => K H B) := (Measure.measurable_coe hB).comp hK
      rw [← setLIntegral_map hA hKB hF,hField,setLIntegral_map hA hKB hrep]
      refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
      change K y.rep B = κ y B
      rw [show K y.rep = κ y from congrArg κ (N21_2.reduce_rep (N21_2.seed_r_pos hp) y)]
    rw [show wpField p.r ⊗ₘ W = P from rfl,hright,← lintegral_indicator (hrep hA)]
    refine lintegral_congr_ae (ae_of_all _ fun y => ?_)
    change W y (Prod.mk y ⁻¹' {z : ReplicaSpace p | F z ∈ A ∧ Γ z ∈ B}) =
      (ModField.rep ⁻¹' A).indicator (fun y => κ y B) y
    by_cases hy : y.rep ∈ A
    · rw [indicator_of_mem (show y ∈ ModField.rep ⁻¹' A from hy),hκ y]
      have hm : Measurable (fun z : PlaneRay × PlaneRay => Γ (y,z)) := hΓ.comp measurable_prodMk_left
      rw [Measure.map_apply hm hB]
      congr 1
      ext z
      simp [F,hy]
    · rw [indicator_of_notMem (show y ∉ ModField.rep ⁻¹' A from hy)]
      have he : Prod.mk y ⁻¹' {z : ReplicaSpace p | F z ∈ A ∧ Γ z ∈ B} = ∅ := by
        ext z
        simp [F,hy]
      rw [he,measure_empty]
  · exact ae_of_all _ fun H => by
      change iIndepFun (fun i z => z i) (κ (reduceField p.r H))
      rw [hκ]
      let y := reduceField p.r H
      change iIndepFun (fun i z => z i) ((W y).map (fun z => Γ (y,z)))
      rw [show W y = (Q y).prod (Q y) from Kernel.prod_apply Q Q y]
      exact iIndepFun_replica_map (Q y) (f := fun e => S (e,y)) (hS.comp measurable_prodMk_right)

end IGBlueprint.Lib.N28_3
