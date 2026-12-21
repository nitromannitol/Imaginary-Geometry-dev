import IGBlueprint.Laws
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Continuity

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2

/-- A uniform positive probability along the shrinking trials gives
a positive probability of infinitely many successes, even without
independence between the individual field observations. Independence
of the infinitely-often event from generating finite observations
then makes that probability one. -/
theorem shrinking_trial_tail_full {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℕ → Set Ω)
    (hm : ∀ n, MeasurableSet (A n)) {ε : ℝ≥0∞} (hε : 0<ε)
    (hprob : ∀ n, ε≤P (A n))
    {C : Set (Set Ω)} (hC : IsPiSystem C) (hCm : ∀ S∈C, MeasurableSet S)
    (hgen : m=MeasurableSpace.generateFrom C)
    (hind : ∀ S∈C, P ((⋂ n : ℕ, ⋃ j ≥ n, A j) ∩ S) = P (⋂ n : ℕ, ⋃ j ≥ n, A j)*P S) :
    ∀ᵐ x ∂P, ∀ n : ℕ, ∃ j≥n,x∈A j := by
  let E := ⋂ n : ℕ, ⋃ j ≥ n, A j
  let B (n : ℕ) := ⋃ j ≥ n, A j
  have hBm (n : ℕ) : MeasurableSet (B n) := MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j
  have hE : MeasurableSet E := MeasurableSet.iInter hBm
  have hanti : Antitone B := fun i j hij => iUnion₂_mono' fun k hk => ⟨k,le_trans hij hk,subset_rfl⟩
  have hmass : ε≤P E := by
    change ε≤P (⋂ n,B n)
    rw [hanti.measure_iInter (fun n => (hBm n).nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    exact le_iInf fun n => (hprob n).trans (measure_mono (subset_iUnion₂ n le_rfl))
  have hind' : IndepSets {E} C P := by
    apply IndepSets.symm
    apply indepSets_iff_singleton_indepSets.2
    intro S hS
    apply indepSets_singleton_iff.2
    rw [inter_comm,mul_comm]
    exact hind S hS
  have hFull := IndepSets.indep' (fun S hS => (mem_singleton_iff.1 hS).symm ▸ hE)
    hCm (IsPiSystem.singleton E) hC hind'
  have hSelf := hFull.indepSet_of_measurableSet
    (MeasurableSpace.measurableSet_generateFrom (mem_singleton E))
    (show MeasurableSet[MeasurableSpace.generateFrom C] E from by rw [← hgen]; exact hE)
  have hEq := hSelf.measure_inter_eq_mul
  rw [inter_self] at hEq
  have hReal : (P E).toReal=(P E).toReal*(P E).toReal := by
    simpa only [ENNReal.toReal_mul] using congrArg ENNReal.toReal hEq
  have hPos : 0<(P E).toReal := ENNReal.toReal_pos (hε.trans_le hmass).ne' (measure_ne_top _ _)
  have hProd : (P E).toReal*((P E).toReal-1)=0 := by linarith [hReal]
  have hOne : (P E).toReal=1 := sub_eq_zero.1 ((mul_eq_zero.1 hProd).resolve_left hPos.ne')
  have hP : P E=1 := (ENNReal.toReal_eq_one_iff.1 hOne)
  have hAE : ∀ᵐ x ∂P,x∈E := (ae_mem_iff_measure_eq hE.nullMeasurableSet).2 (by rw [hP,measure_univ])
  filter_upwards [hAE] with x hx
  simpa only [E,mem_iInter,mem_iUnion] using hx

end IGBlueprint.Lib.N28_2
