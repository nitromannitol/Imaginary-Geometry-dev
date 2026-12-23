import IGBlueprint.Lib.N28_4FinRkC

/-!
# Node 28.4: two conditional copies of the ray given the field, with proved inputs

See `N28_4FinRkA`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N28_4Fin.Rk
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin

/-! From `N28_3RayKernel`. -/

section

open IGBlueprint.Lib.N28_3

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped Classical

open IGBlueprint

/-- A measurable probability kernel for the literal capacity-ray law given
its regular field. The disintegration occurs in a Polish continuous-path
code and is transported back to the frozen PlaneRay type. -/
theorem exists_entrance_ray_kernel {p : Seed} (hp : p.good) :
    ∃ Q : Kernel (WPField p.r) PlaneRay, IsMarkovKernel Q ∧ Given (entrance p) Prod.snd Prod.fst (Q : _ → _) := by
  let P := entrance p
  haveI := N24_5.Closed.isProb_entrance hp
  have hgood : ∀ᵐ x ∂P, x.1 ∈ N24_5.Good := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [N24_5.Closed.map_fst_entrance hp]
    filter_upwards [(N24_5.planeLaw_rayLaw hp).2.1] with e he
    exact ⟨N24_5.continuous_U_of_generated he.1,N24_5.continuous_η_of_generated he.1,he.2.1⟩
  let C := RayCoordinates
  letI : StandardBorelSpace C := inferInstance
  let Ψ := fun z : PlanePair p => (z.2,encodeRay z.1)
  have hΨ : Measurable Ψ := measurable_snd.prodMk (measurable_encodeRay.comp measurable_fst)
  let Qcode := P.map Ψ
  haveI : IsProbabilityMeasure Qcode := (Measure.isProbabilityMeasure_map_iff hΨ.aemeasurable).2 inferInstance
  let κ := Qcode.condKernel
  haveI : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel Qcode.condKernel)
  let Q := κ.map decodeRay
  haveI : IsMarkovKernel Q := Kernel.IsMarkovKernel.map κ measurable_decodeRay
  have hf : Qcode.fst = P.map Prod.snd := by
    change (P.map Ψ).map Prod.fst = _
    rw [Measure.map_map measurable_fst hΨ]; rfl
  refine ⟨Q,inferInstance,measurable_snd.aemeasurable,measurable_fst.aemeasurable,Q.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance,?_⟩
  intro A B hA hB
  have hAB : MeasurableSet {z : PlanePair p | z.2 ∈ A ∧ z.1 ∈ B} :=
    (measurable_snd hA).inter (measurable_fst hB)
  have hB' : MeasurableSet (decodeRay ⁻¹' B) := measurable_decodeRay hB
  have hpre := hΨ (hA.prod hB')
  calc
    _ = Qcode (A ×ˢ (decodeRay ⁻¹' B)) := by
      rw [show Qcode = P.map Ψ from rfl,Measure.map_apply hΨ (hA.prod hB')]
      apply measure_congr
      filter_upwards [hgood] with z hz
      change (z.2 ∈ A ∧ z.1 ∈ B) = (z.2 ∈ A ∧ decodeRay (encodeRay z.1) ∈ B)
      rw [decode_encodeRay hz]
    _ = ∫⁻ y in A, κ y (decodeRay ⁻¹' B) ∂Qcode.fst := by
      rw [← Qcode.disintegrate κ,Measure.compProd_apply_prod hA hB',Measure.fst_compProd]
    _ = ∫⁻ z in Prod.snd ⁻¹' A, κ z.2 (decodeRay ⁻¹' B) ∂P := by
      rw [hf,setLIntegral_map hA (κ.measurable_coe hB') measurable_snd]
    _ = _ := by
      refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
      change κ z.2 (decodeRay ⁻¹' B) = Q z.2 B
      rw [show Q = κ.map decodeRay from rfl,Kernel.map_apply _ measurable_decodeRay,Measure.map_apply measurable_decodeRay hB]

end

/-! From `N28_3ReplicaLaw`. -/

section

open IGBlueprint.Lib.N28_3

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal

open IGBlueprint

theorem replicaLaw_field {p : Seed} (hp : p.good) (Q : Kernel (WPField p.r) PlaneRay) [IsMarkovKernel Q] :
    (replicaLaw p Q).map Prod.fst = wpField p.r := by
  haveI := (N24_5.Closed.isProb_entrance hp)
  haveI : IsProbabilityMeasure (wpField p.r) := by rw [← N24_5.Closed.map_snd_entrance hp]; infer_instance
  exact Measure.fst_compProd _ _

/-- The swapped entrance measure is exactly the product of its field
marginal with the specified conditional probability kernel. -/
theorem entrance_swap_eq_condProduct {p : Seed} (hp : p.good) (Q : Kernel (WPField p.r) PlaneRay)
    [IsMarkovKernel Q] (hQ : Given (entrance p) Prod.snd Prod.fst (Q : _ → _)) :
    (entrance p).map (fun x => (x.2,x.1)) = wpField p.r ⊗ₘ Q := by
  haveI := N24_5.Closed.isProb_entrance hp
  obtain ⟨κ,hκ,hκQ,h⟩ := N1_1.map_pair_eq_compProd hQ
  rw [N24_5.Closed.map_snd_entrance hp] at hκQ h
  rw [h,Measure.compProd_congr hκQ]

/-- Either original ray/field projection of the replica law has exactly the
entrance law, including its entire capacity-ray coordinate. -/
theorem replicaLaw_pair {p : Seed} (hp : p.good) (Q : Kernel (WPField p.r) PlaneRay)
    [IsMarkovKernel Q] (hQ : Given (entrance p) Prod.snd Prod.fst (Q : _ → _)) :
    (replicaLaw p Q).map (fun z => (z.2.1,z.1)) = entrance p ∧
    (replicaLaw p Q).map (fun z => (z.2.2,z.1)) = entrance p := by
  haveI := N24_5.Closed.isProb_entrance hp
  haveI : IsProbabilityMeasure (wpField p.r) := by rw [← N24_5.Closed.map_snd_entrance hp]; infer_instance
  haveI : IsProbabilityMeasure (replicaLaw p Q) := inferInstanceAs (IsProbabilityMeasure (wpField p.r ⊗ₘ (Q ×ₖ Q)))
  have hL : Measurable (fun z : ReplicaSpace p => (z.1,z.2.1)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hR : Measurable (fun z : ReplicaSpace p => (z.1,z.2.2)) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hlaw := entrance_swap_eq_condProduct hp Q hQ
  have hl : (replicaLaw p Q).map (fun z => (z.1,z.2.1)) = wpField p.r ⊗ₘ Q := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply hL (hA.prod hB)]
    have he : (fun z : ReplicaSpace p => (z.1,z.2.1)) ⁻¹' (A ×ˢ B) = A ×ˢ (B ×ˢ univ) := by ext z; simp
    rw [he,replicaLaw]
    rw [Measure.compProd_apply_prod hA (hB.prod MeasurableSet.univ),Measure.compProd_apply_prod hA hB]
    simp only [Kernel.prod_apply_prod,measure_univ,mul_one]
  have hr : (replicaLaw p Q).map (fun z => (z.1,z.2.2)) = wpField p.r ⊗ₘ Q := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply hR (hA.prod hB)]
    have he : (fun z : ReplicaSpace p => (z.1,z.2.2)) ⁻¹' (A ×ˢ B) = A ×ˢ (univ ×ˢ B) := by ext z; simp
    rw [he,replicaLaw]
    rw [Measure.compProd_apply_prod hA (MeasurableSet.univ.prod hB),Measure.compProd_apply_prod hA hB]
    simp only [Kernel.prod_apply_prod,measure_univ,one_mul]
  let S : WPField p.r × PlaneRay → PlanePair p := Prod.swap
  have hS : Measurable S := measurable_snd.prodMk measurable_fst
  have hE : ((entrance p).map (fun x => (x.2,x.1))).map S = entrance p := by
    rw [Measure.map_map hS (measurable_snd.prodMk measurable_fst)]
    exact Measure.map_id
  constructor
  · rw [← hE,hlaw,← hl,Measure.map_map hS hL]
    rfl
  · rw [← hE,hlaw,← hr,Measure.map_map hS hR]
    rfl

/-- A conull predicate of the two original replica coordinates descends to
the literal conditional pair law even if the predicate is not Borel. -/
theorem ae_conditional_pair_of_replica {p : Seed} (hp : p.good) (Q : Kernel (WPField p.r) PlaneRay) [IsMarkovKernel Q]
    {R : WPField p.r → PlaneRay → PlaneRay → Prop}
    (h : ∀ᵐ z ∂replicaLaw p Q, R z.1 z.2.1 z.2.2) :
    ∀ᵐ y ∂wpField p.r, ∀ᵐ z ∂(Q y).prod (Q y), R y z.1 z.2 := by
  haveI := N24_5.Closed.isProb_entrance hp
  haveI : IsProbabilityMeasure (wpField p.r) := by rw [← N24_5.Closed.map_snd_entrance hp]; infer_instance
  have h' := Measure.ae_ae_of_ae_compProd h
  simpa only [Kernel.prod_apply] using h'

end

/-! From `N28_3ReplicaIndep`. -/

section

open IGBlueprint.Lib.N28_3

open Set Filter Topology MeasureTheory ProbabilityTheory

open scoped ENNReal

open IGBlueprint

/-- Reading a Borel ray sequence from each actual ray is conditionally
independent over the real canonical representative, with the specified
conditional probability kernel on its original regular-field coordinate. -/
theorem independentOver_replicaSequences {p : Seed} (hp : p.good)
    (Q : Kernel (WPField p.r) PlaneRay) [IsMarkovKernel Q]
    (S : PlanePair p → Ray) (hS : Measurable S) :
    IndependentOver (replicaLaw p Q) (fun z => z.1.rep) (replicaSequences S) := by
  haveI := N24_5.Closed.isProb_entrance hp
  haveI : IsProbabilityMeasure (wpField p.r) := by rw [← N24_5.Closed.map_snd_entrance hp]; infer_instance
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

end

end IGBlueprint.Lib.N28_4Fin.Rk
