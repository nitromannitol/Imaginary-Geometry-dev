import IGBlueprint.Lib.N27_5CommonCompletion
import IGBlueprint.Lib.N27_5ArrayHits
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! A fixed retained-field kernel completes the field and then draws
the countable ordinary array. The kernel depends only on that read.
Its two possible uses on the original pair therefore give the same
auxiliary law when the original retained fields agree. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5ArrayCompletion
open N27_5CommonCompletion N27_5FamilyKernel

variable {A H X : Type*} [MeasurableSpace A] [MeasurableSpace H] [MeasurableSpace X]

/-- Complete the field, then use all the same full conditional helper
kernels. This is a single Markov kernel on the retained-field read. -/
def completeArray (C : Kernel A H) [IsMarkovKernel C]
    (K : ℕ→Kernel H X) [∀ i,IsMarkovKernel (K i)] : Kernel A (H×(ℕ→X)) :=
  C ⊗ₖ Kernel.prodMkLeft A (productKernel K)

instance (C : Kernel A H) [IsMarkovKernel C]
    (K : ℕ→Kernel H X) [∀ i,IsMarkovKernel (K i)] :
    IsMarkovKernel (completeArray C K) := by
  unfold completeArray
  infer_instance

theorem completeArray_apply (C : Kernel A H) [IsMarkovKernel C]
    (K : ℕ→Kernel H X) [∀ i,IsMarkovKernel (K i)] (a : A) :
    completeArray C K a=(C a) ⊗ₘ productKernel K := by
  unfold completeArray
  rw [Kernel.compProd_apply_eq_compProd_sectR]
  rfl

/-- Equality of the single completion law and the field-first
sampling law, with their literal original/field/array coordinates. -/
theorem completion_assoc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (read : Ω→A) (hread : Measurable read)
    (C : Kernel A H) [IsMarkovKernel C]
    (K : ℕ→Kernel H X) [∀ i,IsMarkovKernel (K i)] :
    (P ⊗ₘ (completeArray C K).comap read hread).map MeasurableEquiv.prodAssoc.symm =
      (P ⊗ₘ C.comap read hread) ⊗ₘ (productKernel K).comap Prod.snd measurable_snd := by
  have he : (completeArray C K).comap read hread=
      (C.comap read hread) ⊗ₖ (Kernel.prodMkLeft Ω (productKernel K)) := by
    ext ω S hS
    rw [Kernel.comap_apply,completeArray_apply,Kernel.compProd_apply_eq_compProd_sectR]
    rfl
  rw [he,Measure.compProd_assoc]
  rfl

/-- The whole actual auxiliary array has dominated reference law.
The original sample retains its marginal. -/
theorem completed_array_marginal_ac {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace H] [Nonempty H]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure H) [IsProbabilityMeasure Q]
    {read : Ω→A} {ref : H→A} (hread : Measurable read) (href : Measurable ref)
    (hAC : P.map read≪Q.map ref)
    (K : ℕ→Kernel H X) [∀ i,IsMarkovKernel (K i)] :
    let C := condDistrib id ref Q
    let L := completeArray C K
    let M := P ⊗ₘ L.comap read hread
    M.map Prod.fst=P ∧ M.map Prod.snd≪Q ⊗ₘ productKernel K := by
  intro C L M
  refine ⟨Measure.fst_compProd _ _,?_⟩
  let N := P ⊗ₘ C.comap read hread
  have hN : N.map Prod.snd≪Q := completion_marginal_ac hread href hAC
  have hM : M.map Prod.snd=(N.map Prod.snd) ⊗ₘ productKernel K := by
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf measurable_snd,Measure.lintegral_compProd (hf.comp measurable_snd),
      Measure.lintegral_compProd hf]
    let g (h : H) := ∫⁻ a,f (h,a)∂productKernel K h
    have hg : Measurable g := Measurable.lintegral_kernel_prod_right' (κ:=productKernel K) hf
    rw [lintegral_map hg measurable_snd,Measure.lintegral_compProd (hg.comp measurable_snd)]
    apply lintegral_congr
    intro ω
    change (∫⁻ p,f p∂completeArray C K (read ω))=∫⁻ h,g h∂C (read ω)
    rw [completeArray_apply,Measure.lintegral_compProd hf]
    rfl
  rw [hM]
  exact hN.compProd_left _

/-- Agreement of the actual retained field is an almost sure property
of the sampling kernel, including after the original read's measure
class is changed by the prescribed ray experiment. -/
theorem ae_array_read_agrees {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace H] [Nonempty H] [MeasurableEq A]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure H) [IsProbabilityMeasure Q]
    {read : Ω→A} {ref : H→A} (hread : Measurable read) (href : Measurable ref)
    (hAC : P.map read≪Q.map ref)
    (K : ℕ→Kernel H X) [∀ i,IsMarkovKernel (K i)] :
    ∀ᵐ ω∂P,∀ᵐ a∂completeArray (condDistrib id ref Q) K (read ω),ref a.1=read ω := by
  let C := condDistrib id ref Q
  have hC : (Q.map ref) ⊗ₘ C=Q.map (fun h=>(ref h,h)) :=
    compProd_map_condDistrib href.aemeasurable measurable_id.aemeasurable
  have hGood : ∀ᵐ a∂Q.map ref,∀ᵐ h∂C a,ref h=a := by
    apply Measure.ae_ae_of_ae_compProd
    rw [hC]
    exact (ae_map_iff (href.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (href.comp measurable_snd) measurable_fst)).2 (ae_of_all _ fun _=>rfl)
  have hRead := ae_of_ae_map hread.aemeasurable (hAC.ae_le hGood)
  filter_upwards [hRead] with ω hω
  rw [completeArray_apply]
  exact Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (href.comp measurable_fst) measurable_const)
    (hω.mono fun h hh=>ae_of_all _ fun _=>hh)

end IGBlueprint.Lib.N27_5ArrayCompletion

#print axioms IGBlueprint.Lib.N27_5ArrayCompletion.completeArray_apply
#print axioms IGBlueprint.Lib.N27_5ArrayCompletion.completion_assoc
#print axioms IGBlueprint.Lib.N27_5ArrayCompletion.completed_array_marginal_ac
#print axioms IGBlueprint.Lib.N27_5ArrayCompletion.ae_array_read_agrees
