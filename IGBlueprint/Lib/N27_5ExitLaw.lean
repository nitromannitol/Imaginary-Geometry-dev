import IGBlueprint.InteriorTests
import IGBlueprint.Lib.N22_1MarkovCore
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.N27_1CapChart
import IGBlueprint.Lib.N27_1RefTail
import IGBlueprint.Lib.N37_3AwayU
import IGBlueprint.Lib.N27_5ExitPullAC
import IGBlueprint.Lib.N27_5ExitMarginal

/-! The law of the field of a tested exit experiment, pulled into a small disk. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N27_5
open IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open LQGMetric InteractingSLE.GFF

theorem exit_model_snd {k : ℝ} (hk : 0 < k) {D : Nest} {o : Opening} (hD : D.valid)
    (hmv : o.model.valid D) (hr : o.word.ready) :
    (o.model.experiment D k).map Prod.snd =
      (gffLaw hWin (o.word.mean k)).map
        (restrictField (U := hWin) D.middle.inside) := by
  have hle : D.middle.inside ≤ hWin := N4_1.inside_le_hWin hD.2.1
  have hm : Measurable (restrictField (U := hWin) D.middle.inside) :=
    N25_2.measurable_restrictField hle
  have hf : (fun x : Curve × HField => o.model.localField D k x.2) =
      restrictField (U := hWin) D.middle.inside ∘ Prod.snd :=
    funext fun x => N4_6.localField_id hD k o.word x.2
  have h1 : (o.model.experiment D k).map Prod.snd =
      (paired k o.word).map (fun x => o.model.localField D k x.2) := by
    unfold Launch.experiment
    exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (N4_1.experiment_aemeasurable (A := o.model) (N := D) hD hmv hk)
  have h2 : (paired k o.word).map (restrictField (U := hWin) D.middle.inside ∘ Prod.snd) =
      ((paired k o.word).map Prod.snd).map (restrictField (U := hWin) D.middle.inside) :=
    (Measure.map_map hm measurable_snd).symm
  rw [h1, hf, h2, N4_1.paired_snd' hk hr.1]
  try rfl

/-- The field law of a tested experiment, pulled into a disk inside the middle window, is
absolutely continuous with respect to a zero boundary field. -/
theorem exit_law_ac {k : ℝ} (hk : 0 < k) {D : Nest} {o : Opening} (hD : D.valid)
    (hmv : o.model.valid D) (hr : o.word.ready) {J : Measure (Curve × Fld D.middle.inside)}
    (ht : o.tested D k J) {E E'' E' : Window} {g : ℂ → ℂ} {β : ℂ → ℝ}
    (hE''ne : (points E'').Nonempty) (hE : insideCompactly E E'')
    (hE'' : insideCompactly E'' E') (hZ : ZBAdmissible E')
    (hd : DifferentiableOn ℂ g (points E')) (hi : InjOn g (points E'))
    (hmaps : MapsTo g (points E') (points D.middle.inside)) (hβ : Harmonic (points E') β) :
    (J.map Prod.snd).map (pullAdd (U := D.middle.inside) E g β) ≪
      (gffLaw E' fun _ => 0).map (restrictField (U := E') E) := by
  have hle : D.middle.inside ≤ hWin := N4_1.inside_le_hWin hD.2.1
  have hEE'' : E ≤ E'' := fun z hz => hE.2 (subset_closure hz)
  have hE''E' : E'' ≤ E' := fun z hz => hE''.2 (subset_closure hz)
  have hEE' : points E ⊆ points E' := fun z hz => hE''E' (hEE'' hz)
  have hmeas : Measurable (pullAdd (U := D.middle.inside) E g β) :=
    exit_pull_measurable hE hE'' hd hi hmaps hβ
  have h1 : J.map Prod.snd ≪ (gffLaw hWin (o.word.mean k)).map
      (restrictField (U := hWin) D.middle.inside) := by
    rw [← exit_model_snd hk hD hmv hr]
    exact ht.1.1.map measurable_snd
  refine (h1.map hmeas).trans ?_
  rw [Measure.map_map hmeas (N25_2.measurable_restrictField hle)]
  have he : pullAdd (U := D.middle.inside) E g β ∘
      restrictField (U := hWin) D.middle.inside = pullAdd (U := hWin) E g β :=
    funext fun H => N27_1.pullAdd_restrict_input hle (hd.mono hEE') (hi.mono hEE')
      (hmaps.mono_left hEE') ((N25_2.continuousOn_of_harmonic hβ).mono hEE') H
  rw [he]
  exact exit_pull_ac N27_1.RefTail.hWin_adm (N37_3A.harmonic_mean o.word k) hE''ne hE hE'' hZ hd hi
    (fun z hz => hle (hmaps hz)) hβ

end IGBlueprint.Lib.N27_5
