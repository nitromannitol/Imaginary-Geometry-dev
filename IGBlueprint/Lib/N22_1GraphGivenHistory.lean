import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2

/-- A graph using an exterior observation whose conditional law depends
only on the interior observation factors through the interior. -/
theorem graph_of_exterior_given_history {Ω R X Y Z : Type} [MeasurableSpace Ω]
    [MeasurableSpace R] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [SigmaFinite P] {R₀ : Ω→R} {A : R→X} {B : Ω→Y} {C : Ω→Z}
    (hR : AEMeasurable R₀ P) (hA : Measurable A) (hB : AEMeasurable B P) (hC : AEMeasurable C P)
    {K : Kernel Y Z} [IsMarkovKernel K]
    (hLaw : P.map (fun ω=>((R₀ ω,B ω),C ω))=P.map (fun ω=>(R₀ ω,B ω)) ⊗ₘ K.comap Prod.snd measurable_snd)
    {F : Y×Z→X} (hF : Measurable F) (hGraph : ∀ᵐ ω∂P,A (R₀ ω)=F (B ω,C ω)) : Recovers P B (A∘R₀) := by
  let E : Set ((R×Y)×Z) := {z | A z.1.1=F (z.1.2,z.2)}
  have hE : MeasurableSet E := measurableSet_eq_fun (hA.comp measurable_fst.fst) (hF.comp (measurable_fst.snd.prodMk measurable_snd))
  have hAll : ∀ᵐ z∂P.map (fun ω=>(R₀ ω,B ω)),∀ᵐ y∂K z.2,A z.1=F (z.2,y) := by
    have hh : ∀ᵐ z∂P.map (fun ω=>(R₀ ω,B ω)) ⊗ₘ K.comap Prod.snd measurable_snd,z∈E := by
      rw [←hLaw]
      exact (ae_map_iff ((hR.prodMk hB).prodMk hC) hE).2 hGraph
    exact (Measure.ae_compProd_iff hE).1 hh
  let e := embeddingReal X
  have he := measurableEmbedding_embeddingReal X
  let g (y : Y) := ∫ z,Real.arctan (e (F (y,z)))∂K y
  have hgm : Measurable g := (Real.continuous_arctan.measurable.comp (he.measurable.comp hF)).stronglyMeasurable.integral_kernel_prod_right'.measurable
  have hval : ∀ᵐ w∂P,g (B w)=Real.arctan (e (A (R₀ w))) := by
    filter_upwards [ae_of_ae_map (hR.prodMk hB) hAll] with w hw
    change (∫ z,Real.arctan (e (F (B w,z)))∂K (B w))=Real.arctan (e (A (R₀ w)))
    have hh : ∀ᵐ z∂K (B w),Real.arctan (e (F (B w,z)))=Real.arctan (e (A (R₀ w))) :=
      hw.mono fun z hz=>congrArg (fun x=>Real.arctan (e x)) hz.symm
    rw [integral_congr_ae hh]
    simp
  have htan : Measurable Real.tan := by
    rw [show Real.tan=fun x=>Real.sin x/Real.cos x from funext Real.tan_eq_sin_div_cos]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  refine ⟨hB,he.invFun ∘ Real.tan ∘ g,he.measurable_invFun.comp (htan.comp hgm),?_⟩
  filter_upwards [hval] with w hw
  change he.invFun (Real.tan (g (B w)))=A (R₀ w)
  rw [hw,Real.tan_arctan,he.leftInverse_invFun]

end IGBlueprint.Lib.N22_1
