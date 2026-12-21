import IGBlueprint.Lib.N28_2ProjectiveCodeLaw
import IGBlueprint.Lib.N28_2RecruitRead
import IGBlueprint.Lib.N22_1ExteriorGivenCollar

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint IGBlueprint.Lib N21_2 N22_1

/-- Conull consistency of a countable stopped code remains conull
inside almost every conditional law of any measurable observation. -/
theorem conditional_code_consistency {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω→X} {F : Ω→ℕ→Y}
    (hH : Measurable H) (hF : Measurable F) (clip : ℕ→ℕ→Y→Y)
    (hclip : ∀ i j,Measurable (clip i j))
    (hCons : ∀ i j,i≤j→∀ᵐ x∂P,F x i=clip i j (F x j)) :
    ∀ᵐ x∂P,∀ i j,i≤j→∀ᵐ y∂(condDistrib F H P) (H x),y i=clip i j (y j) := by
  classical
  let E : Set (ℕ→Y) := {y | ∀ i j,i≤j→y i=clip i j (y j)}
  have hE : MeasurableSet E := by
    have he : E=⋂ i,⋂ j,⋂ (_ : i≤j),{y | y i=clip i j (y j)} := by ext y;simp [E]
    rw [he]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>
      measurableSet_eq_fun (measurable_pi_apply i) ((hclip i j).comp (measurable_pi_apply j))
  have hEa : ∀ᵐ x∂P,F x∈E := by
    have he : ∀ᵐ x∂P,∀ i j,∀ _ : i≤j,F x i=clip i j (F x j) :=
      ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>ae_all_iff.2 fun hij=>hCons i j hij
    exact he
  have hJoint : P.map H ⊗ₘ condDistrib F H P=P.map (fun x=>(H x,F x)) :=
    compProd_map_condDistrib hH.aemeasurable hF.aemeasurable
  have h : ∀ᵐ x∂P.map H,∀ᵐ y∂condDistrib F H P x,y∈E := by
    apply (Measure.ae_compProd_iff (measurable_snd hE)).1
    rw [hJoint]
    exact (ae_map_iff (hH.prodMk hF).aemeasurable (measurable_snd hE)).2 hEa
  filter_upwards [ae_of_ae_map hH.aemeasurable h] with x hx i j hij
  exact hx.mono fun y hy=>hy i j hij

/-- If every single compact-exit read has a conditional law depending
only on the fixed local field, the entire infinite local exit code
has that same conditional locality. The proof compares true
conditional measures on the countable code, using exact clipping
rather than an independence assumption between exits of one ray. -/
theorem projective_conditional_locality {Ω X H Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω→X} {r : X→H} {F : Ω→ℕ→Y}
    (hA : Measurable A) (hr : Measurable r) (hF : Measurable F)
    (clip : ℕ→ℕ→Y→Y) (hclip : ∀ i j,Measurable (clip i j))
    (hCons : ∀ i j,i≤j→∀ᵐ x∂P,F x i=clip i j (F x j))
    (K : ℕ→Kernel H Y) [∀ i,IsMarkovKernel (K i)]
    (hK : ∀ i,Given P A (fun x=>F x i) ((K i).comap r hr)) :
    Given P A F ((condDistrib F (r∘A) P).comap r hr) := by
  let L := condDistrib F A P
  let M := condDistrib F (r∘A) P
  let e (i : ℕ) : (ℕ→Y)→Y := fun y=>y i
  have hL : Given P A F L := given_condDistrib hA.aemeasurable hF.aemeasurable
  have hM : Given P (r∘A) F M := given_condDistrib (hr.comp hA).aemeasurable hF.aemeasurable
  have hLocal (i : ℕ) : Given P (r∘A) (fun x=>F x i) (K i) := by
    exact given_factor_observation hA r hr (K i).measurable (fun _=>inferInstance) (hK i)
  have hLread (i : ℕ) : Given P A (fun x=>F x i) (L.map (e i)) := by
    have h := N29_2.given_comp_output hL (measurable_pi_apply i)
    exact N20_0.given_kernel_congr h (ae_of_all _ fun y=>(Kernel.map_apply L (measurable_pi_apply i) y).symm)
  have hMread (i : ℕ) : Given P (r∘A) (fun x=>F x i) (M.map (e i)) := by
    have h := N29_2.given_comp_output hM (measurable_pi_apply i)
    exact N20_0.given_kernel_congr h (ae_of_all _ fun y=>(Kernel.map_apply M (measurable_pi_apply i) y).symm)
  have hLM (i : ℕ) : ∀ᵐ x∂P,(L (A x)).map (e i)=(M (r (A x))).map (e i) := by
    have ha := given_kernel_unique (hLread i) (hK i)
    have hb := given_kernel_unique (hMread i) (hLocal i)
    filter_upwards [ha,hb] with x hx hy
    rw [Kernel.map_apply L (measurable_pi_apply i),Kernel.comap_apply] at hx
    rw [Kernel.map_apply M (measurable_pi_apply i)] at hy
    exact hx.trans hy.symm
  have hLA := conditional_code_consistency hA hF clip hclip hCons
  have hMA := conditional_code_consistency (hr.comp hA) hF clip hclip hCons
  have hEq : ∀ᵐ x∂P,L (A x)=M (r (A x)) := by
    filter_upwards [ae_all_iff.2 hLM,hLA,hMA] with x h₁ h₂ h₃
    exact projective_code_law clip hclip h₂ h₃ h₁
  refine ⟨hA.aemeasurable,hF.aemeasurable,(M.comap r hr).measurable.aemeasurable,
    ae_of_all _ (fun _=>inferInstance),?_⟩
  intro S B hS hB
  rw [hL.2.2.2.2 S B hS hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hEq] with x hx
  rw [Kernel.comap_apply,hx]

end IGBlueprint.Lib.N28_2
