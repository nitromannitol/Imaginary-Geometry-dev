import IGBlueprint.Lib.N22_1GivenRecodeSigma

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- A conditional kernel for one collar given the other yields the
conditional law of the pair by retaining the observed collar. -/
theorem given_pair_of_snd {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty X]
    {P : Measure (X×Y)} [SigmaFinite (P.map Prod.snd)]
    (K : Kernel Y X) [IsMarkovKernel K] (hK : Given P Prod.snd Prod.fst K) :
    Given P Prod.snd id (K ×ₖ Kernel.id) := by
  let L : Kernel Y (X×Y) := K ×ₖ Kernel.id
  have hL (z : Y) : (K z).map (fun x=>(x,z))=L z := by
    rw [Kernel.prod_apply,Kernel.id_apply,Measure.prod_dirac]
  have h := given_recode_sigmaFinite measurable_snd measurable_fst hK measurable_id
    (measurable_snd.prodMk measurable_fst) L (ae_of_all _ hL)
  simpa only [Function.id_comp,Prod.mk.eta] using h

theorem given_pair_of_fst {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [Nonempty Y]
    {P : Measure (X×Y)} [SigmaFinite (P.map Prod.fst)]
    (K : Kernel X Y) [IsMarkovKernel K] (hK : Given P Prod.fst Prod.snd K) :
    Given P Prod.fst id (Kernel.id ×ₖ K) := by
  let L : Kernel X (X×Y) := Kernel.id ×ₖ K
  have hL (z : X) : (K z).map (fun y=>(z,y))=L z := by
    rw [Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod]
  have h := given_recode_sigmaFinite measurable_fst measurable_snd hK measurable_id
    (measurable_fst.prodMk measurable_snd) L (ae_of_all _ hL)
  simpa only [Function.id_comp,Prod.mk.eta] using h

end IGBlueprint.Lib.N22_1
