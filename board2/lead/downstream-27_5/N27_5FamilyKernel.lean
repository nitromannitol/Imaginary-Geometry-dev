import IGBlueprint.Lib.N21_2CutCoupling
import IGBlueprint.RayFamilies
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi

/-! Countably many individually specified probability kernels can be
sampled simultaneously over one regular field, with the literal
conditional independence required by OrdinaryFamily. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5FamilyKernel

/-- The finite product of measurable Markov kernels is a measurable
probability-valued map. -/
theorem measurable_finite_pi {A ι X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [Fintype ι] (K : ι→Kernel A X) [∀ i,IsMarkovKernel (K i)] :
    Measurable (fun a=>Measure.pi (fun i=>K i a)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨S,hS,rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_prod _ (fun i _=>(K i).measurable_coe (hS i (mem_univ i)))

/-- Infinite independent coordinates give a measurable kernel by the
finite cylinders, with no Borel assumption on the coordinate space. -/
def productKernel {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (K : ℕ→Kernel A X) [∀ i,IsMarkovKernel (K i)] : Kernel A (ℕ→X) where
  toFun a := Measure.infinitePi (fun i=>K i a)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    rintro S hS
    obtain ⟨I,T,hT,rfl⟩ := mem_measurableCylinders.1 hS
    simp_rw [Measure.infinitePi_cylinder _ hT]
    exact Measure.measurable_coe hT |>.comp (measurable_finite_pi (fun i : I=>K i))

instance {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (K : ℕ→Kernel A X) [∀ i,IsMarkovKernel (K i)] : IsMarkovKernel (productKernel K) where
  isProbabilityMeasure a := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun i=>K i a)))

/-- The given field marginal and coordinate kernels define one joint
measure and each coordinate has exactly the prescribed field-pair law. -/
theorem map_coordinate_product {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : ℕ→Kernel A X)
    [∀ i,IsMarkovKernel (K i)] (i : ℕ) :
    (μ ⊗ₘ productKernel K).map (fun z=>(z.1,z.2 i))=μ ⊗ₘ K i := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun z : A×(ℕ→X)=>(z.1,z.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  rw [lintegral_map hf hm,Measure.lintegral_compProd (hf.comp hm),Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro a
  have hfa : Measurable (fun x=>f (a,x)) := hf.comp measurable_prodMk_left
  change (∫⁻ z,f (a,z i)∂Measure.infinitePi (fun i=>K i a))=∫⁻ x,f (a,x)∂K i a
  rw [←lintegral_map hfa (measurable_pi_apply i),Measure.infinitePi_map_eval]

/-- The literal Conditional predicate for this joint sampling law. -/
theorem independentOver_product {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : ℕ→Kernel A X)
    [∀ i,IsMarkovKernel (K i)] :
    IndependentOver (μ ⊗ₘ productKernel K) Prod.fst Prod.snd := by
  refine ⟨productKernel K,?_ ,?_⟩
  · apply N21_2.given_of_compProd_ae measurable_fst.aemeasurable measurable_snd.aemeasurable (productKernel K)
    change (μ ⊗ₘ productKernel K).map id=((μ ⊗ₘ productKernel K).map Prod.fst) ⊗ₘ productKernel K
    rw [Measure.map_id,Measure.fst_compProd]
  · exact ae_of_all _ fun a=>iIndepFun_infinitePi (X:=fun _ x=>x) (fun _=>measurable_id)

/-- Any additional information about the distinguished receiver and
the field can be read before drawing the helpers. The other
coordinates still have their original conditional marginal. -/
theorem map_receiver_helper {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : ℕ→Kernel A X)
    [∀ i,IsMarkovKernel (K i)] {i : ℕ} (hi : i≠0) :
    (μ ⊗ₘ productKernel K).map (fun z=>((z.1,z.2 0),z.2 i))=
      (μ ⊗ₘ K 0) ⊗ₘ (K i).comap Prod.fst measurable_fst := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun z : A×(ℕ→X)=>((z.1,z.2 0),z.2 i)) :=
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  rw [lintegral_map hf hm,Measure.lintegral_compProd (hf.comp hm),
    Measure.lintegral_compProd hf]
  let g (p : A×X) := ∫⁻ u,f (p,u)∂K i p.1
  have hg : Measurable g := Measurable.lintegral_kernel_prod_right'
    (κ:=(K i).comap Prod.fst measurable_fst) hf
  change (∫⁻ a,∫⁻ z,f ((a,z 0),z i)∂Measure.infinitePi (fun i=>K i a)∂μ)=
    ∫⁻ p,g p∂μ ⊗ₘ K 0
  rw [Measure.lintegral_compProd hg]
  apply lintegral_congr
  intro a
  let ν := Measure.infinitePi (fun j=>K j a)
  have hp : ν.map (fun z=>(z 0,z i))=(K 0 a).prod (K i a) :=
    Measure.infinitePi_map_eval_prod hi.symm
  let G (p : X×X) := f ((a,p.1),p.2)
  have hG : Measurable G := hf.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  change (∫⁻ z,G (z 0,z i)∂ν)=∫⁻ x,∫⁻ y,G (x,y)∂K i a∂K 0 a
  rw [←lintegral_map hG ((measurable_pi_apply 0).prodMk (measurable_pi_apply i)),hp]
  exact lintegral_prod _ hG.aemeasurable

end IGBlueprint.Lib.N27_5FamilyKernel

#print axioms IGBlueprint.Lib.N27_5FamilyKernel.measurable_finite_pi
#print axioms IGBlueprint.Lib.N27_5FamilyKernel.productKernel
#print axioms IGBlueprint.Lib.N27_5FamilyKernel.map_coordinate_product
#print axioms IGBlueprint.Lib.N27_5FamilyKernel.independentOver_product
#print axioms IGBlueprint.Lib.N27_5FamilyKernel.map_receiver_helper
