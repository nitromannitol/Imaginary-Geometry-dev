import IGBlueprint.Lib.N25_1Replay
import IGBlueprint.Lib.N2_3Obs
import IGBlueprint.Lib.N2_3Restrict
import IGBlueprint.Lib.N30_2ReadIndependence

/-!
# Node 27.4: reading a contained window from the local field

If the window of a slit is determined by the field on every neighbourhood of its complement, then on the
event that the complement lies in `W` the window is a measurable function of the field on `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem censor_window {m : ℂ → ℝ} {P : Measure HField} [IsProbabilityMeasure P]
    {A : HField → Window} (hA : Measurable A)
    (hC : Containment (Background.proper hWin m) P id A)
    {W : Window} (hW : W ≤ hWin) :
    ∃ (D : Set (Fld W)) (a : Fld W → Window), MeasurableSet D ∧ Measurable a ∧
      ∀ᵐ h ∂P, (restrictField W h ∈ D ↔ points hWin \ points (A h) ⊆ points W) ∧
        (restrictField W h ∈ D → a (restrictField W h) = A h) := by
  have key : ∀ S : Set Window, MeasurableSet S →
      ∃ D : Set (Fld W), MeasurableSet D ∧
        ∀ᵐ h ∂P, (points hWin \ points (A h) ⊆ points W ∧ A h ∈ S) ↔ restrictField W h ∈ D := by
    intro S hS
    let E : Set HField := {h | points hWin \ points (A h) ⊆ points W ∧ A h ∈ S}
    have hE : MeasurableSet E := hA ((N25_1.measurableSet_wall_subset hWin W).inter hS)
    let Y : HField → ℝ := E.indicator fun _ => (1 : ℝ)
    have hE' : MeasurableSet[readSigma P (id : HField → HField)] E :=
      N30_2ReadIndependence.measurable_readSigma (P := P) measurable_id hE
    have hY : StronglyMeasurable[readSigma P (id : HField → HField)] Y :=
      stronglyMeasurable_const.indicator hE'
    have hint : Integrable Y P := (integrable_const (1 : ℝ)).indicator hE
    have h1 : condExp (readSigma P (id : HField → HField)) P Y = Y :=
      condExp_of_stronglyMeasurable (N30_2ReadIndependence.readSigma_le_ambient _) hY hint
    have h2 : condExp (readSigma P (id : HField → HField)) P Y =ᵐ[P]
        condExp (readSigma P (restrictField W : HField → Fld W)) P Y := hC W hW S hS
    have hs : MeasurableSet[readSigma P (restrictField W : HField → Fld W)]
        (condExp (readSigma P (restrictField W : HField → Fld W)) P Y ⁻¹' {1}) :=
      stronglyMeasurable_condExp.measurable (measurableSet_singleton 1)
    obtain ⟨B, ⟨D, hD, rfl⟩, hB⟩ := N30_2ReadIndependence.known_of_readSigma (restrictField W) hs
    refine ⟨D, hD, ?_⟩
    filter_upwards [h2, hB] with h e1 e2
    rw [h1] at e1
    have e3 : h ∈ E ↔ Y h = 1 := by
      by_cases hh : h ∈ E
      · exact ⟨fun _ => Set.indicator_of_mem hh _, fun _ => hh⟩
      · refine ⟨fun h' => absurd h' hh, fun h' => ?_⟩
        have h0 : Y h = 0 := Set.indicator_of_notMem hh _
        rw [h0] at h'
        exact absurd h' zero_ne_one
    rw [e1] at e3
    exact e3.trans e2
  obtain ⟨D, hD, hDe⟩ := key univ MeasurableSet.univ
  choose Di hDi hDie using fun i : N2_3.DiskIdx => key {V | N2_3.wcode V i = true}
    (((measurable_pi_apply i).comp N2_3.measurable_wcode) (measurableSet_singleton true))
  have ha : Measurable fun T : Fld W => N2_3.wdec fun i => decide (T ∈ Di i) := by
    refine N2_3.measurable_wdec.comp (measurable_pi_iff.2 fun i => measurable_to_bool ?_)
    have e : (fun T : Fld W => decide (T ∈ Di i)) ⁻¹' {true} = Di i := by
      ext T
      simp
    exact (congrArg MeasurableSet e).mpr (hDi i)
  refine ⟨D, fun T => N2_3.wdec fun i => decide (T ∈ Di i), hD, ha, ?_⟩
  filter_upwards [hDe, ae_all_iff.2 hDie] with h h1 h2
  have h3 : restrictField W h ∈ D ↔ points hWin \ points (A h) ⊆ points W :=
    h1.symm.trans (and_iff_left (mem_univ _))
  refine ⟨h3, fun hh => ?_⟩
  have hw := h3.1 hh
  have hc : (fun i => decide (restrictField W h ∈ Di i)) = N2_3.wcode (A h) := by
    funext i
    have h4 : N2_3.wcode (A h) i = true ↔ restrictField W h ∈ Di i :=
      (and_iff_right hw).symm.trans (h2 i)
    cases hb : N2_3.wcode (A h) i
    · refine decide_eq_false fun h5 => ?_
      have h6 := h4.2 h5
      rw [hb] at h6
      exact Bool.false_ne_true h6
    · exact decide_eq_true (h4.1 hb)
  show N2_3.wdec (fun i => decide (restrictField W h ∈ Di i)) = A h
  rw [hc]
  exact N2_3.wdec_wcode _

end IGBlueprint.Lib.N27_4
