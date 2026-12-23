import IGBlueprint.Lib.N72_8FinFrhDefs
import IGBlueprint.Lib.N72_8FinFrhChg
import IGBlueprint.Lib.N56_9FinAsm
import IGBlueprint.Lib.N72_6FinLcl

/-!
# Node 72.8, part R0: 62.8 for the listed rays of a frame

`frameHoldAng`, `frameHoldOn`, `frameHold`: from `hold_ac` and the law of a frame (`N72_2Fin.Frame.Good.law`), through the outward field (`N56_9Fin.out_law`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (markedLaw)

/-- **62.8 for a frame field and any list of angles.** -/
theorem Frh.frame_cont {p : ConeProfile} {d : N72_2Fin.Frame} {z : ℕ → ℂ} (hp : p.good) (hd : d.Good p) (hz : denseList hWin z) {ι : Type} [Countable ι] (θ : ι → ℝ)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {φ : Ω → DiskPair} (hφ : AEMeasurable φ P) (hac : P.map φ ≪ markedLaw p)
    {Y : Ω → HeldStage} (hY : heldLaw (dual p.K) P Y) :
    ∀ᵐ x ∂P, Frh.Cont (dual p.K) (d.word.outerSteps p.K) z θ (centeredOut (dual p.K) (d.field (φ x).2)) (Y x) := by
  have hk : flowing (dual p.K) := N47_2Fin.dual_flowing hp.1
  have m1 : AEMeasurable (fun x => d.field (φ x).2) P := (hd.meas.mono_ac hac).comp_aemeasurable hφ
  have m2 : Measurable (centeredOut (dual p.K)) := N56_9Fin.meas_out _
  have h1 : P.map (fun x => d.field (φ x).2) ≪ d.word.field p.K := by
    have e : P.map (fun x => d.field (φ x).2) = (P.map φ).map fun x : DiskPair => d.field x.2 :=
      (AEMeasurable.map_map_of_aemeasurable (hd.meas.mono_ac hac) hφ).symm
    rw [e]; exact (Frh.map_ac hac hd.meas).trans hd.law
  have h2 : P.map (fun x => centeredOut (dual p.K) (d.field (φ x).2)) ≪ (d.word.outerSteps p.K).law := by
    have e : P.map (fun x => centeredOut (dual p.K) (d.field (φ x).2)) = (P.map fun x => d.field (φ x).2).map (centeredOut (dual p.K)) :=
      (AEMeasurable.map_map_of_aemeasurable m2.aemeasurable m1).symm
    rw [e, ← N56_9Fin.out_law]; exact h1.map m2
  exact Frh.hold_ac hk (N47_2Fin.outerSteps_valid p.K d.word) hz θ (m2.comp_aemeasurable m1) h2 hY

/-- **62.8 for the rays of a frame, with any list of angles**, on a space over the cone. -/
theorem frameHoldAng : FrameHoldAng := fun _ _ _ θ hp _ hd hz _ _ _ _ _ hφ hac _ hY => Frh.frame_cont hp hd hz θ hφ hac hY

/-- **62.8 for the listed rays of a frame, on a space over the cone.** -/
theorem frameHoldOn : FrameHoldOn := fun _ _ _ hp _ hd hz _ _ _ _ _ hφ hac _ hY => by
  have := N62_8Fin.countable_side
  exact Frh.frame_cont hp hd hz Side.θ hφ hac hY

/-- **R0: 62.8 for the listed rays of a frame.** -/
theorem frameHold : FrameHold := by
  intro p d z hp hc hd hz Y hY
  have hP : IsProbabilityMeasure (markedLaw p) := (N72_6Fin.Lcl.fld_gff hp hc).1
  exact frameHoldOn p d z hp hc hd hz DiskPair (markedLaw p) id aemeasurable_id (by rw [Measure.map_id]) Y hY

end IGBlueprint.Lib.N72_8Fin
