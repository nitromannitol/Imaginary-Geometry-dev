import IGBlueprint.Lib.N5_3IndependentKernel
import IGBlueprint.Lib.N1_1Cond
import IGBlueprint.Lib.N20_0Given

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- Conditioning a whole countable collection of independent observed pairs
preserves coordinatewise conditional probability kernels. -/
theorem given_independent_coordinates {Ω ι : Type} [MeasurableSpace Ω] [Countable ι]
    {A B : ι → Type} [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] [∀ i, Nonempty (B i)]
    {P : Measure Ω} [IsProbabilityMeasure P] {U : ∀ i, Ω → A i} {V : ∀ i, Ω → B i}
    (hU : ∀ i, Measurable (U i)) (hV : ∀ i, Measurable (V i))
    (hi : iIndepFun (fun i ω => (U i ω,V i ω)) P)
    {K : ∀ i, A i → Measure (B i)} (hK : ∀ i, Given P (U i) (V i) (K i)) :
    ∃ κ : ∀ i, Kernel (A i) (B i), (∀ i, IsMarkovKernel (κ i)) ∧
      (∀ i, ∀ᵐ x ∂P.map (U i), κ i x = K i x) ∧
      Given P (fun ω i => U i ω) (fun ω i => V i ω)
        (fun x => Measure.infinitePi (fun i => κ i (x i))) := by
  classical
  choose κ hκ hκK hκlaw using fun i => N1_1.map_pair_eq_compProd (hK i)
  letI := hκ
  let μ (i : ι) := P.map (U i)
  haveI (i : ι) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (hU i).aemeasurable).2 inferInstance
  let C := coordinateKernel κ
  have hmU : Measurable (fun ω i => U i ω) := measurable_pi_iff.2 hU
  have hmV : Measurable (fun ω i => V i ω) := measurable_pi_iff.2 hV
  let E := fun z : (∀ i, A i) × (∀ i, B i) => fun i => (z.1 i,z.2 i)
  let D := fun z : ∀ i, A i × B i => (fun i => (z i).1,fun i => (z i).2)
  have hE : Measurable E := measurable_pi_iff.2 fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hD : Measurable D :=
    (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i))
  have hmapU : P.map (fun ω i => U i ω) = Measure.infinitePi μ := by
    have hi' := hi.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
    exact hi'.map_fun_eq_infinitePi_map hU
  have hpair : P.map (fun ω => (fun i => U i ω,fun i => V i ω)) =
      (Measure.infinitePi μ) ⊗ₘ C := by
    have he := compProd_coordinateKernel μ κ
    have hj := hi.map_fun_eq_infinitePi_map (fun i => (hU i).prodMk (hV i))
    simp_rw [hκlaw] at hj
    have hJ := congrArg (fun m : Measure (∀ i,A i × B i) => m.map D) (hj.trans he.symm)
    rw [Measure.map_map hD (measurable_pi_iff.2 fun i => (hU i).prodMk (hV i)),
      Measure.map_map hD hE] at hJ
    exact hJ.trans Measure.map_id
  refine ⟨κ,hκ,hκK,?_⟩
  refine ⟨hmU.aemeasurable,hmV.aemeasurable,C.measurable.aemeasurable,
    ae_of_all _ fun _ => inferInstance,?_⟩
  intro S T hS hT
  have he := congrArg (fun m : Measure ((∀ i,A i) × (∀ i,B i)) => m (S ×ˢ T)) hpair
  rw [Measure.map_apply (hmU.prodMk hmV) (hS.prod hT),Measure.compProd_apply_prod hS hT,
    ←hmapU,setLIntegral_map hS (C.measurable_coe hT) hmU] at he
  exact he

end IGBlueprint.Lib.N5_3
