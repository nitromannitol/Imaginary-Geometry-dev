import IGBlueprint.Lib.N22_1NestedGiven
import IGBlueprint.Lib.N22_1CandidateLaw
import Mathlib.Probability.Kernel.CondDistrib

/-! Conditional laws of compact directed paths depend only on the field
retained by the seam. This uses the exterior kernel identity with the
actual marked stopped record, before any assertion about a path graph. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N27_5HelperKernel

/-- Changing the order of conditional sampling of the history and
exterior when the exterior distribution depends only on the common
retained field. The statement applies also to an intensity with
sigma-finite retained-field marginal whenever its retained conditional
kernel has already been constructed. -/
theorem joint_from_retained {Ω X Y Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {P : Measure Ω} [SigmaFinite P] {read : Ω→X} {hist : Ω→Y} {exterior : Ω→Z}
    (hRead : Measurable read) (hHist : Measurable hist) (hExt : Measurable exterior)
    [SigmaFinite (P.map read)] [SigmaFinite (P.map (fun ω=>(hist ω,read ω)))]
    (K : Kernel X Y) [IsMarkovKernel K] (L : Kernel X Z) [IsMarkovKernel L]
    (hRet : P.map (fun ω=>(read ω,hist ω))=(P.map read) ⊗ₘ K)
    (hExtGiven : P.map (fun ω=>((hist ω,read ω),exterior ω))=
      (P.map (fun ω=>(hist ω,read ω))) ⊗ₘ L.comap Prod.snd measurable_snd) :
    P.map (fun ω=>((read ω,exterior ω),hist ω))=
      (P.map (fun ω=>(read ω,exterior ω))) ⊗ₘ K.comap Prod.fst measurable_fst := by
  let μ := P.map read
  let A : Ω→Y×X := fun ω=>(hist ω,read ω)
  let B : Ω→X×Z := fun ω=>(read ω,exterior ω)
  have hA : Measurable A := hHist.prodMk hRead
  have hB : Measurable B := hRead.prodMk hExt
  have hAmap : P.map A=((μ ⊗ₘ K).map Prod.swap) := by
    rw [←hRet,Measure.map_map measurable_swap (hRead.prodMk hHist)]
    rfl
  have hBmap : P.map B=μ ⊗ₘ L := by
    have he := congrArg (fun ν : Measure ((Y×X)×Z)=>ν.map (fun p=>(p.1.2,p.2))) hExtGiven
    rw [Measure.map_map (by fun_prop) (hA.prodMk hExt)] at he
    change P.map B=((P.map A) ⊗ₘ L.comap Prod.snd measurable_snd).map (fun p=>(p.1.2,p.2)) at he
    rw [he,hAmap]
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf (by fun_prop),Measure.lintegral_compProd (hf.comp (by fun_prop)),
      Measure.lintegral_compProd hf]
    let g : Y×X→ℝ≥0∞ := fun p=>∫⁻ z,f (p.2,z)∂L p.2
    have hg : Measurable g := Measurable.lintegral_kernel_prod_right'
      (κ:=L.comap Prod.snd measurable_snd) (hf.comp (by fun_prop))
    change (∫⁻ p,g p∂(μ ⊗ₘ K).map Prod.swap)=∫⁻ x,∫⁻ z,f (x,z)∂L x∂μ
    rw [lintegral_map hg measurable_swap,Measure.lintegral_compProd (hg.comp measurable_swap)]
    simp [g,Function.comp_def]
  apply Measure.ext_of_lintegral
  intro f hf
  let C : (Y×X)×Z→(X×Z)×Y := fun p=>((p.1.2,p.2),p.1.1)
  have hC : Measurable C := by fun_prop
  have he := congrArg (fun ν : Measure ((Y×X)×Z)=>ν.map C) hExtGiven
  rw [Measure.map_map hC (hA.prodMk hExt)] at he
  change P.map (fun ω=>((read ω,exterior ω),hist ω))=
    ((P.map A) ⊗ₘ L.comap Prod.snd measurable_snd).map C at he
  rw [he,hAmap,hBmap,lintegral_map hf hC,Measure.lintegral_compProd (hf.comp hC),
    Measure.lintegral_compProd hf]
  let g : Y×X→ℝ≥0∞ := fun p=>∫⁻ z,f ((p.2,z),p.1)∂L p.2
  have hg : Measurable g := Measurable.lintegral_kernel_prod_right'
    (κ:=L.comap Prod.snd measurable_snd) (hf.comp hC)
  let j : X×Z→ℝ≥0∞ := fun p=>∫⁻ y,f (p,y)∂K p.1
  have hj : Measurable j := Measurable.lintegral_kernel_prod_right'
    (κ:=K.comap Prod.fst measurable_fst) hf
  change (∫⁻ p,g p∂(μ ⊗ₘ K).map Prod.swap)=∫⁻ p,j p∂μ ⊗ₘ L
  rw [lintegral_map hg measurable_swap,Measure.lintegral_compProd (hg.comp measurable_swap),Measure.lintegral_compProd hj]
  apply lintegral_congr
  intro x
  change (∫⁻ y,∫⁻ z,f ((x,z),y)∂L x∂K x)=∫⁻ z,∫⁻ y,f ((x,z),y)∂K x∂L x
  exact lintegral_lintegral_swap (show Measurable (fun p : Y×Z=>f ((x,p.2),p.1)) from hf.comp (by fun_prop)).aemeasurable

/-- In a proper compact-exit probability law, the conditional law of
the actual history given the two overlapping field reads equals its
conditional law given only the strictly retained field. -/
theorem condDistrib_from_retained {Ω X Y Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {read : Ω→X} {hist : Ω→Y} {exterior : Ω→Z}
    (hRead : Measurable read) (hHist : Measurable hist) (hExt : Measurable exterior)
    (L : Kernel X Z) [IsMarkovKernel L]
    (hExtGiven : P.map (fun ω=>((hist ω,read ω),exterior ω))=
      (P.map (fun ω=>(hist ω,read ω))) ⊗ₘ L.comap Prod.snd measurable_snd) :
    condDistrib hist (fun ω=>(read ω,exterior ω)) P=ᵐ[P.map (fun ω=>(read ω,exterior ω))]
      (condDistrib hist read P).comap Prod.fst measurable_fst := by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hRead.prodMk hExt) hHist
  exact joint_from_retained hRead hHist hExt (condDistrib hist read P) L
    (compProd_map_condDistrib hRead.aemeasurable hHist.aemeasurable).symm hExtGiven

end IGBlueprint.Lib.N27_5HelperKernel

#print axioms IGBlueprint.Lib.N27_5HelperKernel.joint_from_retained
#print axioms IGBlueprint.Lib.N27_5HelperKernel.condDistrib_from_retained
