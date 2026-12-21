import IGBlueprint.Lib.N22_1GivenWeight
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint

/-- If the conditional law of the entire observation given a collar is
shared, the full change of measure is exactly the Radon--Nikodym density
of the collar marginal. Both measures may have infinite mass. -/
theorem density_of_shared_collar {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {W P : Measure X} {H : X→Y} (hH : Measurable H)
    (K : Kernel Y X) [IsMarkovKernel K]
    (hW : Given W H id K) (hP : Given P H id K)
    [SigmaFinite (W.map H)] [SigmaFinite (P.map H)] (hac : P.map H≪W.map H) :
    P=W.withDensity (fun x=>(P.map H).rnDeriv (W.map H) (H x)) := by
  let d := (P.map H).rnDeriv (W.map H)
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  let Q := W.withDensity (d ∘ H)
  have hQ : Given Q H id K := given_weight_observation hH measurable_id K hW hd
  have hQmap : Q.map H=P.map H := by
    rw [show Q.map H=(W.map H).withDensity d from ?_]
    exact (Measure.withDensity_rnDeriv_eq _ _ hac).symm.symm
    ext D hD
    change (W.withDensity (d ∘ H)).map H D=(W.map H).withDensity d D
    rw [Measure.map_apply hH hD,withDensity_apply _ (hH hD),withDensity_apply _ hD,setLIntegral_map hD hd hH]
    rfl
  change P=Q
  ext B hB
  have h₁ := hP.2.2.2.2 univ B MeasurableSet.univ hB
  have h₂ := hQ.2.2.2.2 univ B MeasurableSet.univ hB
  simp only [mem_univ,true_and,id_eq,preimage_univ,Measure.restrict_univ] at h₁ h₂
  change P B=∫⁻ x,K (H x) B∂P at h₁
  change Q B=∫⁻ x,K (H x) B∂Q at h₂
  rw [h₁,h₂,←lintegral_map (K.measurable_coe hB) hH,←lintegral_map (K.measurable_coe hB) hH,hQmap]

end IGBlueprint.Lib.N22_1
