import IGBlueprint.Lib.N27_5FamilyKernel
import IGBlueprint.Lib.N21_2GoodCode

/-! The actual compact marked ray is represented by countably many
continuous path codes. Disintegration by an arbitrary regular field
uses these standard Borel codes, and maps back to the full original
marked ray. Thus countable helpers can be sampled without presuming
that the unrestricted function space of raw PlaneRays is standard
Borel. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5FamilyCode
open N21_2 N20_0 N27_5FamilyKernel

abbrev SequenceCode := ℕ→PlaneCode

def encodeSequence (γ : Ray) : SequenceCode := fun n=>encodePlane (γ n)

def decodeSequence (c : SequenceCode) : Ray := fun n=>decodePlane (c n)

theorem measurable_encodeSequence : Measurable encodeSequence :=
  measurable_pi_iff.2 (fun n=>measurable_encodePlane.comp (measurable_pi_apply n))

theorem measurable_decodeSequence : Measurable decodeSequence :=
  measurable_pi_iff.2 (fun n=>measurable_decodePlane.comp (measurable_pi_apply n))

theorem decode_encodeSequence {γ : Ray} (h : ∀ n,γ n∈planeCont) :
    decodeSequence (encodeSequence γ)=γ := by
  funext n
  exact decodePlane_encode (h n)

/-- Given any actual ray-field marginal supported on continuous
compact records, use a standard Borel sequence code to obtain its
actual full marked conditional ray kernel. -/
theorem exists_ray_kernel {A : Type} [MeasurableSpace A] {J : Measure (A×Ray)}
    [IsProbabilityMeasure J] (h : ∀ᵐ x∂J,∀ n,x.2 n∈planeCont) :
    ∃ K : Kernel A Ray,∃ _ : IsMarkovKernel K,J=(J.map Prod.fst) ⊗ₘ K := by
  letI : StandardBorelSpace SequenceCode := StandardBorelSpace.pi_countable
  letI : Nonempty SequenceCode := ⟨encodeSequence (fun _=>⟨fun _=>0,fun _=>0,fun _=>0⟩)⟩
  let C := fun x : A×Ray=>encodeSequence x.2
  have hC : Measurable C := measurable_encodeSequence.comp measurable_snd
  let L := condDistrib C Prod.fst J
  let K := L.map decodeSequence
  haveI : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ measurable_decodeSequence
  have hL : (J.map Prod.fst) ⊗ₘ L=J.map (fun x=>(x.1,C x)) :=
    compProd_map_condDistrib measurable_fst.aemeasurable hC.aemeasurable
  let ν := J.map Prod.fst
  have he : (ν ⊗ₘ L).map (fun x=>(x.1,decodeSequence x.2))=J := by
    rw [show ν ⊗ₘ L=J.map (fun x=>(x.1,C x)) from hL,
      Measure.map_map (measurable_fst.prodMk (measurable_decodeSequence.comp measurable_snd))
        (measurable_fst.prodMk hC)]
    have hEq : (fun x : A×Ray=>(x.1,decodeSequence (C x)))=ᵐ[J] id :=
      h.mono fun x hx=>Prod.ext rfl (decode_encodeSequence hx)
    rw [Measure.map_congr hEq,Measure.map_id]
  refine ⟨K,inferInstance,?_⟩
  rw [←he]
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun x : A×SequenceCode=>(x.1,decodeSequence x.2)) :=
    measurable_fst.prodMk (measurable_decodeSequence.comp measurable_snd)
  rw [lintegral_map hf hm,Measure.lintegral_compProd (hf.comp hm),Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro a
  change (∫⁻ c,f (a,decodeSequence c)∂L a)=∫⁻ γ,f (a,γ)∂K a
  rw [Kernel.map_apply _ measurable_decodeSequence,lintegral_map
    (hf.comp measurable_prodMk_left) measurable_decodeSequence]

/-- Countably many actual marginal laws with the same field coordinate
can therefore be assembled into one independent-over-field family
with their exact full marked rays. -/
theorem exists_joint_family {A : Type} [MeasurableSpace A] {μ : Measure A}
    [IsProbabilityMeasure μ] (J : ℕ→Measure (A×Ray)) [∀ i,IsProbabilityMeasure (J i)]
    (hμ : ∀ i,(J i).map Prod.fst=μ)
    (hC : ∀ i,∀ᵐ x∂J i,∀ n,x.2 n∈planeCont) :
    ∃ K : ℕ→Kernel A Ray,∃ hK : ∀ i,IsMarkovKernel (K i),
      letI := hK
      (∀ i,μ ⊗ₘ K i=J i) ∧
      (∀ i,(μ ⊗ₘ productKernel K).map (fun z=>(z.1,z.2 i))=J i) ∧
      IndependentOver (μ ⊗ₘ productKernel K) Prod.fst Prod.snd := by
  choose K hK hJ using fun i=>exists_ray_kernel (hC i)
  letI : ∀ i,IsMarkovKernel (K i) := hK
  have hLaw (i : ℕ) : μ ⊗ₘ K i=J i := by rw [←hμ i,←hJ i]
  exact ⟨K,hK,hLaw,fun i=>(map_coordinate_product μ K i).trans (hLaw i),
    independentOver_product μ K⟩

end IGBlueprint.Lib.N27_5FamilyCode

#print axioms IGBlueprint.Lib.N27_5FamilyCode.measurable_encodeSequence
#print axioms IGBlueprint.Lib.N27_5FamilyCode.measurable_decodeSequence
#print axioms IGBlueprint.Lib.N27_5FamilyCode.decode_encodeSequence
#print axioms IGBlueprint.Lib.N27_5FamilyCode.exists_ray_kernel
#print axioms IGBlueprint.Lib.N27_5FamilyCode.exists_joint_family
