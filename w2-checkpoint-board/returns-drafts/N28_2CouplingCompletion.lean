import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Sub

set_option autoImplicit false
noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N28_2

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Complete the specified subcoupling to exact probability marginals.
This permits applying an arbitrary-coupling comparison theorem after
restricting to bounded local change-of-law densities. -/
theorem complete_subcoupling (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : Measure (X × Y)) [IsFiniteMeasure L]
    (hμ : L.map Prod.fst ≤ μ) (hν : L.map Prod.snd ≤ ν) :
    ∃ Q : Measure (X × Y), IsProbabilityMeasure Q ∧ L ≤ Q ∧
      Q.map Prod.fst = μ ∧ Q.map Prod.snd = ν := by
  let A := μ - L.map Prod.fst
  let B := ν - L.map Prod.snd
  let d := 1 - L univ
  haveI : IsFiniteMeasure (L.map Prod.fst) := Measure.isFiniteMeasure_map L _
  haveI : IsFiniteMeasure (L.map Prod.snd) := Measure.isFiniteMeasure_map L _
  haveI : IsFiniteMeasure A := isFiniteMeasure_of_le μ Measure.sub_le
  haveI : IsFiniteMeasure B := isFiniteMeasure_of_le ν Measure.sub_le
  have hA : A univ = d := by
    dsimp [A,d]
    rw [Measure.sub_apply MeasurableSet.univ hμ,measure_univ,
      Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
  have hB : B univ = d := by
    dsimp [B,d]
    rw [Measure.sub_apply MeasurableSet.univ hν,measure_univ,
      Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ]
  have hAt : A + L.map Prod.fst = μ := Measure.sub_add_cancel_of_le hμ
  have hBt : B + L.map Prod.snd = ν := Measure.sub_add_cancel_of_le hν
  have hdtop : d ≠ ∞ := by exact ne_top_of_le_ne_top ENNReal.one_ne_top (tsub_le_self : d ≤ 1)
  let Q := L + d⁻¹ • A.prod B
  have hQμ : Q.map Prod.fst = μ := by
    dsimp [Q]
    rw [Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_fst_prod,hB,← smul_assoc,smul_eq_mul]
    by_cases hd : d = 0
    · have hAz : A = 0 := Measure.measure_univ_eq_zero.1 (hA.trans hd)
      simp only [hAz,smul_zero,add_zero]
      simpa only [hAz,zero_add] using hAt
    · rw [ENNReal.inv_mul_cancel hd hdtop,one_smul,add_comm]
      exact hAt
  have hQν : Q.map Prod.snd = ν := by
    dsimp [Q]
    rw [Measure.map_add _ _ measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_snd_prod,hA,← smul_assoc,smul_eq_mul]
    by_cases hd : d = 0
    · have hBz : B = 0 := Measure.measure_univ_eq_zero.1 (hB.trans hd)
      simp only [hBz,smul_zero,add_zero]
      simpa only [hBz,zero_add] using hBt
    · rw [ENNReal.inv_mul_cancel hd hdtop,one_smul,add_comm]
      exact hBt
  have hQ : IsProbabilityMeasure Q := ⟨by
    have hh := congrArg (fun M : Measure X => M univ) hQμ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ] at hh⟩
  exact ⟨Q,hQ,Measure.le_add_right le_rfl,hQμ,hQν⟩

end IGBlueprint.Lib.N28_2
