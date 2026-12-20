import IGBlueprint.Lib.N4_1Loc

/-! A measurable representative of the actual closed launch segment
has the frozen launch experiment law jointly with the local field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace IGBlueprint.Lib.N4_1

theorem launch_observation_law {q : ℝ} {N : Nest} {A : Launch} (hq : 0 < q)
    (hN : N.valid) (hA : A.valid N) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Stage} {h : Ω → HField} {Z : Ω → Curve}
    (hlaw : HasLawOn P (fun ω => ((X ω).path,h ω)) (paired q A.word))
    (hZ : ∀ᵐ ω ∂P, Z ω = A.segment N (X ω).path) :
    P.map (fun ω => (Z ω,A.localField N q (h ω))) = A.experiment N q := by
  have hseg : AEMeasurable (fun x : Curve × HField => A.segment N x.1) (paired q A.word) :=
    (aemeasurable_segment_curve hq hN hA).comp_measurable measurable_fst
  have hloc : Measurable (fun x : Curve × HField => A.localField N q x.2) := (measurable_localField hN hA q).comp measurable_snd
  have hread : AEMeasurable (fun x : Curve × HField => (A.segment N x.1,A.localField N q x.2))
      (paired q A.word) := hseg.prodMk hloc.aemeasurable
  unfold Launch.experiment
  rw [← hlaw.2] at hread ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hread hlaw.1]
  apply Measure.map_congr
  filter_upwards [hZ] with ω hω
  simp [hω]

end IGBlueprint.Lib.N4_1
