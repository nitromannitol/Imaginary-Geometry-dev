import IGBlueprint.Lib.N28_2ProjectiveConditional
import IGBlueprint.Lib.N22_1GivenAeTransfer

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N21_2 N22_1

/-- Common one-level conditional kernels and consistent clipping
identify the conditional law of the full countable local code across
experiments. The reference local-field marginal need only dominate
the other local-field marginal. -/
theorem projective_conditional_transfer {Ω Ω' H Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {A : Ω→H} {B : Ω'→H} {F : Ω→ℕ→Y} {G : Ω'→ℕ→Y}
    (hA : Measurable A) (hB : Measurable B) (hF : Measurable F) (hG : Measurable G)
    (hAC : Q.map B≪P.map A)
    (clip : ℕ→ℕ→Y→Y) (hclip : ∀ i j,Measurable (clip i j))
    (hConsP : ∀ i j,i≤j→∀ᵐ x∂P,F x i=clip i j (F x j))
    (hConsQ : ∀ i j,i≤j→∀ᵐ x∂Q,G x i=clip i j (G x j))
    (K : ℕ→Kernel H Y) [∀ i,IsMarkovKernel (K i)]
    (hP : ∀ i,Given P A (fun x=>F x i) (K i))
    (hQ : ∀ i,Given Q B (fun x=>G x i) (K i)) :
    Given Q B G (condDistrib F A P) := by
  let L := condDistrib F A P
  let M := condDistrib G B Q
  have hL : Given P A F L := given_condDistrib hA.aemeasurable hF.aemeasurable
  have hM : Given Q B G M := given_condDistrib hB.aemeasurable hG.aemeasurable
  let e (i : ℕ) : (ℕ→Y)→Y := fun y=>y i
  have hLm (i : ℕ) : Given P A (fun x=>F x i) (L.map (e i)) :=
    N20_0.given_kernel_congr (N29_2.given_comp_output hL (measurable_pi_apply i))
      (ae_of_all _ fun y=>(Kernel.map_apply L (measurable_pi_apply i) y).symm)
  have hMm (i : ℕ) : Given Q B (fun x=>G x i) (M.map (e i)) :=
    N20_0.given_kernel_congr (N29_2.given_comp_output hM (measurable_pi_apply i))
      (ae_of_all _ fun y=>(Kernel.map_apply M (measurable_pi_apply i) y).symm)
  have hSingle (i : ℕ) : ∀ᵐ y∂Q.map B,(L y).map (e i)=(M y).map (e i) := by
    have h1 := hAC.ae_le (given_sigmaFinite_kernel_unique hA ((measurable_pi_apply i).comp hF) _ _ (hLm i) (hP i))
    have h2 := given_sigmaFinite_kernel_unique hB ((measurable_pi_apply i).comp hG) _ _ (hMm i) (hQ i)
    filter_upwards [h1,h2] with y hy hy'
    rw [Kernel.map_apply L (measurable_pi_apply i)] at hy
    rw [Kernel.map_apply M (measurable_pi_apply i)] at hy'
    exact hy.trans hy'.symm
  let E : Set (ℕ→Y) := {y | ∀ i j,i≤j→y i=clip i j (y j)}
  have hE : MeasurableSet E := by
    have he : E=⋂ i,⋂ j,⋂ (_ : i≤j),{y | y i=clip i j (y j)} := by ext y;simp [E]
    rw [he]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>
      measurableSet_eq_fun (measurable_pi_apply i) ((hclip i j).comp (measurable_pi_apply j))
  have hEp : ∀ᵐ y∂P.map F,y∈E := (ae_map_iff hF.aemeasurable hE).2
    (ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>ae_all_iff.2 fun hij=>hConsP i j hij)
  have hEq : ∀ᵐ y∂Q.map G,y∈E := (ae_map_iff hG.aemeasurable hE).2
    (ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>ae_all_iff.2 fun hij=>hConsQ i j hij)
  have hLc := hAC.ae_le (given_ae_of_field_marginal hA hF hL hE hEp)
  have hMc := given_ae_of_field_marginal hB hG hM hE hEq
  apply N20_0.given_kernel_congr hM
  filter_upwards [ae_all_iff.2 hSingle,hLc,hMc] with y hy hyl hym
  apply (projective_code_law clip hclip ?_ ?_ hy).symm
  · intro i j hij
    exact hyl.mono fun z hz=>hz i j hij
  · intro i j hij
    exact hym.mono fun z hz=>hz i j hij

end IGBlueprint.Lib.N28_2
