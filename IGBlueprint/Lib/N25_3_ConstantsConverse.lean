import IGBlueprint.Lib.N25_3_WindowVersion
import IGBlueprint.Lib.N25_3_TurnsMean
import IGBlueprint.Lib.N25_3_PinRead
import IGBlueprint.Lib.N25_3_LiftLaw
import IGBlueprint.Lib.N25_3_LiftTest
import IGBlueprint.Lib.N25_3_DropMean
import IGBlueprint.Lib.N30_2ContainmentEvent
import IGBlueprint.Lib.N21_1DiskJointStop

/-! 25.3: containment implies the local experiment in the constants gauge. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N25_3

theorem ConstantsConverse {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : Ω → Fld ⊤}
    (hh : HasLawOn P h (⟨⊤, 0, .constants⟩ : Background).law) {A : Ω → Window}
    (ha : AEMeasurable A P)
    (hal : ∀ᵐ x ∂P, (⟨⊤, 0, .constants⟩ : Background).allowed (A x))
    (hc : Containment (⟨⊤, 0, .constants⟩ : Background) P h A) :
    LocalExperiment (⟨⊤, 0, .constants⟩ : Background) P h A := by
  have htop : (points (⊤ : Window)).Nonempty := ⟨0, trivial⟩
  have hb : (⟨⊤, 0, .constants⟩ : Background).valid := Or.inr ⟨rfl, rfl, trivial⟩
  haveI : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := N25_2.isProb_unif
  set ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1) with hν
  obtain ⟨D, hD, _, hAD, hcD⟩ := WindowVersion hb hh ha hal hc
  set f : Ω → Fld ⊤ := hh.1.mk h with hfdef
  have hfm : Measurable f := hh.1.measurable_mk
  have hhf : h =ᵐ[P] f := hh.1.ae_eq_mk
  have hflaw : HasLawOn P f (⟨⊤, 0, .constants⟩ : Background).law :=
    ⟨hfm.aemeasurable, (Measure.map_congr hhf).symm.trans hh.2⟩
  obtain ⟨hHlaw, hpinf⟩ := LiftLaw hflaw
  set H : Ω × ℝ → Fld ⊤ := fun p => (Gauge.turns 1).pin (shift (f p.1) p.2) with hHdef
  set A1 : Ω → Window := D with hA1def
  have hstm : Measurable fun p : Fld ⊤ × ℝ => (Gauge.turns 1).pin (shift p.1 p.2) :=
    (N25_2Pin.measurable_pin_turns htop one_pos).comp N25_2.measurable_shiftMap
  have hHm : Measurable H := hstm.comp ((hfm.comp measurable_fst).prodMk measurable_snd)
  have hcf : ∀ O : Window, ∀ B : Set Window, MeasurableSet B →
      condExp (readSigma P f) P ({x | points ⊤ \ points (D x) ⊆ points O ∧ D x ∈ B}.indicator
        fun _ => (1 : ℝ)) =ᵐ[P]
      condExp (readSigma P (Gauge.constants.localize O ∘ f)) P
        ({x | points ⊤ \ points (D x) ⊆ points O ∧ D x ∈ B}.indicator fun _ => (1 : ℝ)) := by
    intro O B hB
    have h1 := hcD O le_top B hB
    have e1 : readSigma P h = readSigma P f := N21_1Pair.disk_readSigma_congr hhf
    have e2 : readSigma P (Gauge.constants.localize O ∘ h) =
        readSigma P (Gauge.constants.localize O ∘ f) :=
      N21_1Pair.disk_readSigma_congr (hhf.mono fun x hx => congrArg (Gauge.constants.localize O) hx)
    rw [← e1, ← e2]
    exact h1
  have hcH : Containment (Background.plane 1) (P.prod ν) H (fun p => D p.1) := by
    intro O _ B hB
    have hEm : MeasurableSet {x | points ⊤ \ points (D x) ⊆ points O ∧ D x ∈ B} :=
      (hD (N30_2ContainmentEvent.measurableSet_wall_subset_open ⊤ O.isOpen)).inter (hD hB)
    exact LiftTest hfm O ((integrable_const (1 : ℝ)).indicator hEm) (hcf O B hB)
  have had : ∀ᵐ p ∂(P.prod ν), LQGMetric.ZBAdmissible (D p.1) := by
    have h1 : ∀ᵐ x ∂P, LQGMetric.ZBAdmissible (D x) := by
      filter_upwards [hal, hAD] with x h1 h2
      have h3 := h1.2 rfl
      rwa [h2] at h3
    exact Measure.quasiMeasurePreserving_fst.ae h1
  obtain ⟨M, hM⟩ := TurnsMean (P := P.prod ν) one_pos hHlaw (hD.comp measurable_fst) had hcH
  have hDM := DropMean (P := P.prod ν) hHlaw.1 hM
  refine ⟨⟨Ω × ℝ, inferInstance, P.prod ν⟩, Gauge.constants.pin ∘ H, _, fun p => D p.1,
    ⟨((N25_2Pin.measurable_pin_constants.comp hHm).prodMk
      (hD.comp measurable_fst)).aemeasurable, ?_⟩, hDM⟩
  have e : (fun p : Ω × ℝ => (Gauge.constants.pin (H p), D p.1)) =ᵐ[P.prod ν]
      (fun x => (h x, A x)) ∘ Prod.fst := by
    have h1 : ∀ᵐ x ∂P, Gauge.constants.pin (f x) = h x ∧ D x = A x := by
      filter_upwards [hpinf, hhf, hAD] with x h1 h2 h3
      exact ⟨h1.trans h2.symm, h3.symm⟩
    refine (Measure.quasiMeasurePreserving_fst.ae h1).mono fun p hp => ?_
    have e1 : Gauge.constants.pin (H p) = Gauge.constants.pin (f p.1) := by
      rw [hHdef]
      dsimp only
      rw [(PinRead ⊤ _ 0).1, N25_2Pin.pin_constants_shift htop]
    simp only [Function.comp_apply, e1, hp.1, hp.2]
  have hpair : AEMeasurable (fun x => (h x, A x)) P := AEMeasurable.prodMk hh.1 ha
  change Measure.map (fun p : Ω × ℝ => (Gauge.constants.pin (H p), D p.1)) (P.prod ν) =
    P.map fun x => (h x, A x)
  have hf1 : Measure.map Prod.fst (P.prod ν) = P := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hpair' : AEMeasurable (fun x => (h x, A x)) (Measure.map Prod.fst (P.prod ν)) := by
    rw [hf1]; exact hpair
  rw [Measure.map_congr e,
    ← AEMeasurable.map_map_of_aemeasurable hpair' measurable_fst.aemeasurable, hf1]

end IGBlueprint.Lib.N25_3
