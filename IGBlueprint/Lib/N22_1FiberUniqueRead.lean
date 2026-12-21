import IGBlueprint.Lib.N22_1SigmaDisintegrate
import IGBlueprint.Lib.N22_1SharedObservationCoupling
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A Borel observation has a measurable reader for any Borel quantity
that is constant on its fibers inside a conull source set. -/
theorem recovers_of_conull_fiber_unique {Ω H Y : Type}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace H] [MeasurableEq H]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    {P : Measure Ω} [SigmaFinite P] {A : Ω→H} {X : Ω→Y}
    (hA : Measurable A) (hX : Measurable X) [SigmaFinite (P.map A)]
    {E : Set Ω} (hE : ∀ᵐ x∂P,x∈E)
    (hUnique : ∀ x∈E,∀ y∈E,A x=A y→X x=X y) :
    Recovers P A X := by
  obtain ⟨K,hK,hGiven⟩ := exists_sigmaFinite_given (P:=P) hA measurable_id
  letI := hK
  let Q := P ⊗ₘ K.comap A hA
  have hfst : Q.map Prod.fst=P := Measure.fst_compProd _ _
  have hsnd : Q.map Prod.snd=P := given_resample_marginal hA hA K hGiven rfl
  have hSame : ∀ᵐ z∂Q,A z.1=A z.2 :=
    (resample_retains_observation hA hA rfl K hGiven).mono fun _ h=>h.symm
  have hE₁ : ∀ᵐ z∂Q,z.1∈E := ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hE)
  have hE₂ : ∀ᵐ z∂Q,z.2∈E := ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ hE)
  have hEq : ∀ᵐ z∂Q,X z.1=X z.2 := by
    filter_upwards [hSame,hE₁,hE₂] with z hz h1 h2
    exact hUnique _ h1 _ h2 hz
  let e := embeddingReal Y
  have he := measurableEmbedding_embeddingReal Y
  let g (z : H) := ∫ y,Real.arctan (e (X y))∂K z
  have hm : Measurable g :=
    ((Real.continuous_arctan.measurable.comp (he.measurable.comp hX)).comp (measurable_snd : Measurable (Prod.snd : H×Ω→Ω))).stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hAE : ∀ᵐ x∂P,∀ᵐ y∂K (A x),X x=X y :=
    (Measure.ae_compProd_iff (measurableSet_eq_fun (hX.comp measurable_fst) (hX.comp measurable_snd))).1 hEq
  have hval : ∀ᵐ x∂P,g (A x)=Real.arctan (e (X x)) := by
    filter_upwards [hAE] with x hx
    have h : ∀ᵐ y∂K (A x),Real.arctan (e (X y))=Real.arctan (e (X x)) :=
      hx.mono fun _ hy=>congrArg (fun z=>Real.arctan (e z)) hy.symm
    change (∫ y,Real.arctan (e (X y))∂K (A x))=_
    rw [integral_congr_ae h]
    simp
  have htan : Measurable Real.tan := by
    rw [show Real.tan=fun x=>Real.sin x/Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  refine ⟨hA.aemeasurable,he.invFun∘Real.tan∘g,he.measurable_invFun.comp (htan.comp hm),?_⟩
  filter_upwards [hval] with x hx
  change he.invFun (Real.tan (g (A x)))=X x
  rw [hx,Real.tan_arctan,he.leftInverse_invFun]

end IGBlueprint.Lib.N22_1
