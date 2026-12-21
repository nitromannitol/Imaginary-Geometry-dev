import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.Probability.Kernel.Composition.WithDensity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- If the tilted conditional measure is a scalar multiple of the
specified new probability kernel, then the tilted joint has precisely
that kernel and its observation intensity is multiplied by the scalar.
This is the measure-level substitution for the collar identity. -/
theorem given_known_tilt {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω}
    {H : Ω→X} {F : Ω→Y} (hH : Measurable H) (hF : Measurable F)
    {K K' : Kernel X Y} [IsMarkovKernel K] [IsMarkovKernel K']
    [SFinite (P.map H)]
    (hJoint : P.map (fun x=>(H x,F x))=P.map H ⊗ₘ K)
    {d : Y→ℝ≥0∞} (hd : Measurable d) {c : X→ℝ≥0∞} (hc : Measurable c)
    (hEq : ∀ᵐ z∂P.map H,(K z).withDensity d=c z • K' z) :
    let Q := P.withDensity (d∘F)
    Q.map H=(P.map H).withDensity c ∧ Given Q H F K' := by
  intro Q
  let R (x : Ω) := (H x,F x)
  have hR : Measurable R := hH.prodMk hF
  have hmap : Q.map R=(P.map R).withDensity (d∘Prod.snd) := by
    ext A hA
    rw [Measure.map_apply hR hA,show Q=P.withDensity (d∘F) from rfl,withDensity_apply _ (hR hA),
      withDensity_apply _ hA,setLIntegral_map hA (hd.comp measurable_snd) hR]
    rfl
  have hp : Q.map R=(P.map H).withDensity c ⊗ₘ K' := by
    rw [hmap,hJoint,Measure.withDensity_compProd hc]
    refine Measure.ext_of_lintegral _ fun f hf=>?_
    change (∫⁻ z,f z∂(P.map H ⊗ₘ K).withDensity (d∘Prod.snd))=∫⁻ z,f z∂(P.map H ⊗ₘ K').withDensity (c∘Prod.fst)
    rw [lintegral_withDensity_eq_lintegral_mul _ (hd.comp measurable_snd) hf,
      lintegral_withDensity_eq_lintegral_mul _ (hc.comp measurable_fst) hf,
      Measure.lintegral_compProd ((hd.comp measurable_snd).mul hf),
      Measure.lintegral_compProd ((hc.comp measurable_fst).mul hf)]
    apply lintegral_congr_ae
    filter_upwards [hEq] with z hz
    change (∫⁻ y,d y*f (z,y)∂K z)=∫⁻ y,c z*f (z,y)∂K' z
    change (∫⁻ y,(d*(f∘Prod.mk z)) y∂K z)=∫⁻ y,c z*(f∘Prod.mk z) y∂K' z
    rw [←lintegral_withDensity_eq_lintegral_mul _ hd (hf.comp measurable_prodMk_left),hz,
      lintegral_smul_measure,lintegral_const_mul _ (hf.comp measurable_prodMk_left),smul_eq_mul]
  have hQ : Q.map H=(P.map H).withDensity c := by
    rw [show Q.map H=(Q.map R).map Prod.fst from (Measure.map_map measurable_fst hR).symm,hp]
    exact Measure.fst_compProd _ _
  refine ⟨hQ,?_⟩
  haveI : SFinite (Q.map H) := by rw [hQ];infer_instance
  rw [←hQ] at hp
  refine ⟨hH.aemeasurable,hF.aemeasurable,K'.measurable.aemeasurable,ae_of_all _ fun _=>inferInstance,?_⟩
  intro A B hA hB
  have he := congrArg (fun ν : Measure (X×Y)=>ν (A×ˢ B)) hp
  rw [Measure.map_apply hR (hA.prod hB),Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA (K'.measurable_coe hB) hH] at he
  exact he

end IGBlueprint.Lib.N22_1
