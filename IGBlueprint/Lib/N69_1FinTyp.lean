import IGBlueprint.Lib.N37_4FinCrdRec
import IGBlueprint.Lib.N37_3AwayU
import IGBlueprint.Lib.N29_8PropLaw
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N43_1FinCut

/-!
# Node 69.1: the additive constant of a typical field

`exists_typ`: for a harmonic mean there is a measurable set of fields of full measure which does not contain two fields that differ by a constant.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem harm_const (c : ℝ) : Harmonic H fun _ => c := fun _ _ => InnerProductSpace.harmonicAt_const c

/-- **A set of full measure which fixes the additive constant.** -/
theorem exists_typ {m : ℂ → ℝ} (hm : Harmonic H m) : ∃ T : Set HField, MeasurableSet T ∧ (∀ᵐ f ∂gffLaw hWin m, f ∈ T) ∧
    ∀ (f : HField) (c : ℝ), f ∈ T → shift f c ∈ T → c = 0 := by
  have hu : mass (unitTest hWin) = 1 := N25_2Pin.mass_unitTest ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩
  obtain ⟨A, hA⟩ := N37_4Fin.exists_rec (unitTest hWin)
  have hms : Tendsto (fun n => mass (A n)) atTop (𝓝 1) := by
    have h0 := hA (fun _ => 0) (harm_const 0)
    have h1 := hA (fun _ => 1) (harm_const 1)
    have := N37_4Fin.prob_free (harm_const 0)
    have e := N29_8Prop.gffLaw_shift (U := hWin) (m := fun _ => 0) N43_1Fin.half_greenian.1 continuousOn_const 1
    simp only [zero_add] at e
    rw [← e] at h1
    have h2 := ae_of_ae_map (N25_2.measurable_add_fld _).aemeasurable h1
    obtain ⟨f, k0, k1⟩ := (h0.and h2).exists
    have h3 := k1.sub k0
    simp only [zero_mul, one_mul, integral_zero, sub_zero] at h3
    rw [show ∫ z, unitTest hWin z = 1 from hu] at h3
    refine h3.congr fun n => ?_
    show shift f 1 (A n) - f (A n) = _
    rw [N25_2Pin.shift_apply]; ring
  refine ⟨{f | Tendsto (fun n => f (A n)) atTop (𝓝 (∫ z, m z * unitTest hWin z))}, measurableSet_tendsto_fun (fun n => measurable_distOn_apply _)
    measurable_const, hA m hm, fun f c h1 h2 => ?_⟩
  simp only [mem_ofPred_eq, N25_2Pin.shift_apply] at h1 h2
  have h3 := h1.add (hms.const_mul c)
  have h4 := tendsto_nhds_unique h2 h3
  linarith

end IGBlueprint.Lib.N69_1Fin
