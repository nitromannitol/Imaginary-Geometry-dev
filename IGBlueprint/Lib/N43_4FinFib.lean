import IGBlueprint.Lib.N43_4FinCnd
import IGBlueprint.Lib.N28_2FinFam
import IGBlueprint.Lib.N21_2FinGiven

/-!
# Node 43.4: the fibres of a ray

`exists_fiber`: the conditional laws of the field given the code of a ray `R`. On the fibre of `s` the ray is `decR s`, and a field `G`
whose conditional law given `R` is known has this law on the fibre.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_4Fin

open IGBlueprint
open IGBlueprint.Lib.N28_2Fin (RayStd encR decR measurable_encR measurable_decR)

/-- The disintegration in the code of the ray. -/
theorem given_code {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] {P : Measure Ω} {R : Ω → Ray} {G : Ω → Y}
    {κ : Ray → Measure Y} (hG : Given P R G κ) (hr : ∀ᵐ h ∂P, decR (encR (R h)) = R h) :
    Given P (fun h => encR (R h)) G fun s => κ (decR s) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG
  have he : AEMeasurable (fun h => encR (R h)) P := measurable_encR.comp_aemeasurable h1
  have hm : (P.map fun h => encR (R h)).map decR = P.map R := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_decR.aemeasurable he]
    exact Measure.map_congr hr
  rw [← hm] at h3 h4
  refine ⟨he, h2, h3.comp_aemeasurable measurable_decR.aemeasurable, ae_of_ae_map measurable_decR.aemeasurable h4, fun A B hA hB => ?_⟩
  refine (h5 (encR ⁻¹' A) B (measurable_encR hA) hB).trans (lintegral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [hr] with h hh
  show κ (R h) B = κ (decR (encR (R h))) B
  rw [hh]

/-- **The fibres.** -/
theorem exists_fiber {P : Measure HField} [IsFiniteMeasure P] {R : HField → Ray} {G : HField → HField} {κ : Ray → Measure HField}
    (hG : Given P R G κ) (hr : ∀ᵐ h ∂P, decR (encR (R h)) = R h) :
    ∃ Q : RayStd → Measure HField, Given P (fun h => encR (R h)) id Q ∧ ∀ᵐ s ∂P.map (fun h => encR (R h)),
      IsProbabilityMeasure (Q s) ∧ (∀ᵐ h ∂Q s, R h = decR s) ∧ HasLawOn (Q s) G (κ (decR s)) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hc := given_code hG hr
  have hQ : Given P (fun h => encR (R h)) id (condDistrib id (fun h => encR (R h)) P) :=
    (N21_2Fin.givenL_of_map_eq hc.1 aemeasurable_id (compProd_map_condDistrib hc.1 aemeasurable_id).symm).given
  refine ⟨_, hQ, ?_⟩
  -- the code is constant on the fibre
  have h1 : ∀ᵐ s ∂P.map (fun h => encR (R h)), ∀ᵐ h ∂(condDistrib id (fun h => encR (R h)) P) s, hc.1.mk _ h = s := by
    have hS : MeasurableSet {p : RayStd × HField | hc.1.mk _ p.2 = p.1} :=
      measurableSet_eq_fun (hc.1.measurable_mk.comp measurable_snd) measurable_fst
    exact N5_2Fin.ae_kernel_of_ae hQ hS (hc.1.ae_eq_mk.mono fun h hh => hh.symm)
  have h2 := N43_1Fin.given_all hQ hc.1.ae_eq_mk
  have h3 := N43_1Fin.given_all hQ hr
  have h4 := N43_1Fin.given_all hQ hc.2.1.ae_eq_mk
  have h5 := N43_1Fin.given_all hQ (law_back hQ hc.2.1.measurable_mk hc.2.1.ae_eq_mk hc)
  filter_upwards [h1, h2, h3, h4, h5, hQ.2.2.2.1] with s g1 g2 g3 g4 g5 g6
  have e : ∀ᵐ h ∂(condDistrib id (fun h => encR (R h)) P) s, encR (R h) = s := by
    filter_upwards [g1, g2] with h a1 a2 using a2.trans a1
  refine ⟨g6, ?_, hc.2.1.measurable_mk.aemeasurable.congr (g4.mono fun h hh => hh.symm), ?_⟩
  · filter_upwards [e, g3] with h a1 a2
    rw [← a2, a1]
  · obtain ⟨h, a1, a2⟩ := (e.and g5).exists
    rw [a1] at a2
    rw [← a2]
    exact Measure.map_congr g4

end IGBlueprint.Lib.N43_4Fin
