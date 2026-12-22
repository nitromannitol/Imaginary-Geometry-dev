import IGBlueprint.Lib.N25_3_MaskedGerm
import IGBlueprint.Lib.N25_3_NoPlaneGreen

/-! 25.3: the local mean for a plane field in a turns gauge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem TurnsMean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r : ℝ} (hr : 0 < r) {h : Ω → Fld ⊤} (hh : HasLawOn P h (Background.plane r).law)
    {A : Ω → Window} (ha : Measurable A) (had : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (A x))
    (hc : Containment (Background.plane r) P h A) :
    ∃ M, LocalMean (Background.plane r) P h A M := by
  have hb : (Background.plane r).valid := Or.inr ⟨rfl, rfl, hr⟩
  have hfull : ∀ᵐ x ∂P, A x ≠ (Background.plane r).U :=
    had.mono fun x hx he => NoPlaneGreen (by rw [he] at hx; exact hx)
  have hmask : ∀ᵐ x ∂P, (if A x = (Background.plane r).U then (⊥ : Window) else A x) = A x :=
    hfull.mono fun x hx => if_neg hx
  have had' : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible
      (if A x = (Background.plane r).U then (⊥ : Window) else A x) := by
    filter_upwards [had, hmask] with x h1 h2
    rw [h2]; exact h1
  obtain ⟨M, hM⟩ := MaskedGerm hb hh ha (fun _ => le_top) hc (fun _ => ⟨r, hr, rfl⟩) had'
  obtain ⟨_, hMm, hpinM, hHar, hz, hzk, hGr⟩ := hM
  have hR : AEMeasurable (fun x => (A x, (Background.plane r).gauge.pin (M x))) P :=
    ha.aemeasurable.prodMk hpinM.1
  refine ⟨M, ⟨ha.aemeasurable, fun B hB => ?_⟩, hMm, hpinM, ?_, hz, hzk, fun φ => ?_⟩
  · obtain ⟨F, hF, hae⟩ := N25_1.known_readSigma_preimage hR (measurable_fst hB)
    exact ⟨F, hF, hae.mono fun x hx => Iff.of_eq hx⟩
  · filter_upwards [hHar, hmask] with x h1 h2
    rw [h2] at h1
    exact h1
  · filter_upwards [hGr φ, hmask] with x h1 h2
    rw [h1]
    simp only [Function.comp_apply]
    rw [h2]

end IGBlueprint.Lib.N25_3
