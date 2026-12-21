import IGBlueprint.Lib.N28_2TrialTail
import Mathlib.MeasureTheory.Constructions.Cylinders

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A positive event independent of all finite observations of an
almost-surely recovering code is conull. The code may generate only
the completed original observation space, as happens for Dirichlet
energy coordinates. -/
theorem tail_code_zero_one {Ω I : Type*} [MeasurableSpace Ω]
    {Y : I→Type*} [∀ i,MeasurableSpace (Y i)]
    (P : Measure Ω) [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E)
    (hPos : 0<P E) (F : Ω→∀ i,Y i) (hF : Measurable F) (hRec : Recovers P F id)
    (hInd : ∀ s∈measurableCylinders Y,P (E∩F ⁻¹' s)=P E*P (F ⁻¹' s)) :
    ∀ᵐ x∂P,x∈E := by
  let C := {s : Set Ω | ∃ t∈measurableCylinders Y,F ⁻¹' t=s}
  have hCpi : IsPiSystem C := isPiSystem_measurableCylinders.comap F
  have hCm : ∀ s∈C,MeasurableSet s := by
    rintro _ ⟨t,ht,rfl⟩
    exact hF (MeasurableSet.of_mem_measurableCylinders ht)
  have hGen : MeasurableSpace.comap F inferInstance=MeasurableSpace.generateFrom C := by
    rw [←generateFrom_measurableCylinders,MeasurableSpace.comap_generateFrom]
    rfl
  have hInd' : IndepSets {E} C P := by
    apply IndepSets.symm
    apply indepSets_iff_singleton_indepSets.2
    rintro _ ⟨s,hs,rfl⟩
    apply indepSets_singleton_iff.2
    rw [inter_comm,mul_comm]
    exact hInd s hs
  have hFull := IndepSets.indep' (fun _ h=> (mem_singleton_iff.1 h).symm ▸ hE) hCm
    (IsPiSystem.singleton E) hCpi hInd'
  obtain ⟨_,G,hG,hGF⟩ := hRec
  let E' := F ⁻¹' (G ⁻¹' E)
  have hE'm : MeasurableSet[MeasurableSpace.comap F inferInstance] E' := ⟨G ⁻¹' E,hG hE,rfl⟩
  have hEq : E'=ᵐ[P] E := hGF.mono fun x hx=>by change (G (F x)∈E)=(x∈E); rw [show G (F x)=x from hx]
  have hIndE := hFull.indepSet_of_measurableSet
    (MeasurableSpace.measurableSet_generateFrom (mem_singleton E)) (hGen ▸ hE'm)
  have hMass := hIndE.measure_inter_eq_mul
  have hInter : E∩E'=ᵐ[P] E := hEq.mono fun x hx=>by simp only [mem_inter_iff,hx,and_self]
  rw [measure_congr hInter,measure_congr hEq] at hMass
  have hr : (P E).toReal=(P E).toReal*(P E).toReal := by simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal hMass
  have hp : 0<(P E).toReal := ENNReal.toReal_pos hPos.ne' (measure_ne_top _ _)
  have hprod : (P E).toReal*((P E).toReal-1)=0 := by linarith [hr]
  have hone : (P E).toReal=1 := sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_left hp.ne')
  have hP : P E=1 := ENNReal.toReal_eq_one_iff.1 hone
  exact (ae_mem_iff_measure_eq hE.nullMeasurableSet).2 (by rw [hP,measure_univ])

end IGBlueprint.Lib.N28_2
