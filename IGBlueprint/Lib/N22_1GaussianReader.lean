import IGBlueprint.Lib.N22_1GivenRecodeSigma
import IGBlueprint.Lib.N21_2GivenCondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- An observed real predictor plus an independent centered Gaussian
residual has the precise conditional Gaussian kernel. This applies
directly to a Borel version of the collar projection. -/
theorem given_gaussian_of_reader {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω→H} (hA : Measurable A) {E Y : Ω→ℝ} (hE : Measurable E)
    (hInd : IndepFun A E P) {v : ℝ≥0} (hLaw : P.map E=gaussianReal 0 v)
    {r : H→ℝ} (hr : Measurable r) (hY : Y=ᵐ[P] fun x=>r (A x)+E x) :
    Given P A Y (fun z=>gaussianReal (r z) v) := by
  have hG : Given P A E (fun _=>gaussianReal 0 v) := by
    refine ⟨hA.aemeasurable,hE.aemeasurable,aemeasurable_const,ae_of_all _ fun _=>inferInstance,?_⟩
    intro B C hB hC
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    change P (A⁻¹' B∩E⁻¹' C)=_
    rw [hInd.measure_inter_preimage_eq_mul B C hB hC,
      ←Measure.map_apply hE hC,hLaw,mul_comm]
  let T (z : H×ℝ) := r z.1+z.2
  have hT : Measurable T := (hr.comp measurable_fst).add measurable_snd
  let K : Kernel H ℝ := Kernel.const H (gaussianReal 0 v)
  let L : Kernel H ℝ := (Kernel.id ×ₖ K).map T
  letI : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ hT
  have hL (z : H) : L z=(K z).map (fun y=>T (z,y)) := by
    rw [Kernel.map_apply _ hT,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,Measure.map_map hT measurable_prodMk_left]
    rfl
  have hOut := given_recode_sigmaFinite hA hE (show Given P A E K from hG) measurable_id hT L (ae_of_all _ fun z=>(hL z).symm)
  have hG' : Given P A (fun x=>r (A x)+E x) (fun z=>gaussianReal (r z) v) := by
    apply N20_0.given_kernel_congr hOut
    apply ae_of_all
    intro z
    rw [hL]
    change (gaussianReal 0 v).map (fun y=>r z+y)=gaussianReal (r z) v
    rw [gaussianReal_map_const_add,zero_add]
  exact RMk.given_congr hG' EventuallyEq.rfl hY.symm

end IGBlueprint.Lib.N22_1
