import IGBlueprint.Lib.N22_1GivenRecodeSigma
import IGBlueprint.Lib.N21_2GivenCondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib

/-- A scalar Gaussian residual specified by a conditional kernel gives
the same regression reader on a sigma-finite observed intensity. -/
theorem given_gaussian_of_residual {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    {P : Measure Ω} {A : Ω→H} (hA : Measurable A)
    [SigmaFinite (P.map A)] {E Y : Ω→ℝ} (hE : Measurable E)
    {v : ℝ≥0} (hG : Given P A E (Kernel.const H (gaussianReal 0 v)))
    {r : H→ℝ} (hr : Measurable r) (hY : Y=ᵐ[P] fun x=>r (A x)+E x) :
    Given P A Y (fun z=>gaussianReal (r z) v) := by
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
