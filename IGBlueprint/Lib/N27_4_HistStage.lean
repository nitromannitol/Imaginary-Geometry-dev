import IGBlueprint.Lib.N4_6HistoryRead

/-! The recorded driving history gives back the stage up to the stop (Node 27.4). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6PrefixRead
open IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N4_6HistoryRead
open Sec7 LocalExt Sec5.Markov

variable {κ : ℝ} {w : Word} {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {T : Ω → ℝ≥0} {ω : Ω}

/-- On an alive generating sample the stage read from the stopped history is the original stage,
frozen at the stop. -/
theorem histStage_read (hg : (stageOfC w W VL VR ζ ω).generated)
    (hp : IsIntegratedSLEPath κ w.xL w.xR w.ρL w.ρR (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω))
    (hgood : StageLaw.Good κ w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω))
    (ht : (T ω : ℝ≥0∞) < ζ ω) :
    histTime (stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω) = T ω ∧
      ∀ s, (histStage (stoppedHistory (completedState W VL VR ζ)
        (fun ω => (T ω : WithTop ℝ≥0)) ω)).η s = (stageOfC w W VL VR ζ ω).η (min s (T ω)) := by
  let A := stageOfC w W VL VR ζ ω
  let y := stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω
  have hyT : histTime y = T ω := histTime_stoppedHistory (completedState W VL VR ζ) T ω
  have hη : IsGeneratingTrace A.W (T ω : ℝ≥0∞) A.η :=
    ⟨hg.1.1, hg.1.2.1.mono fun t ht' => ht'.trans ht.le, fun t ht' => hg.1.2.2 t (ht'.trans ht)⟩
  have hwe (s : ℝ≥0) (hs : (s : ℝ≥0∞) < T ω) : histDrv y s = A.W s := by
    have hs' : s ≤ T ω := (ENNReal.coe_le_coe.1 hs.le)
    rw [histDrv_stoppedHistory hp.2.2.2.1 hp.1 ht, min_eq_left hs']
    exact (hgood.2.2 s (hs.trans ht)).1.symm
  have hW0 : A.W 0 = 0 := hgood.2.1.1
  have hD := LP.drivingTrace_eq hη hgood.1.1.continuousOn hW0 hwe
  have hAc := N2_5.continuous_eta_of_generated hg
  have htr : (histStage y).η = fun s => A.η (min s (T ω)) := by
    change StageLaw.creg (LP.drivingTrace ((histTime y : ℝ≥0∞), histDrv y)).2 = _
    rw [hyT, hD]
    simp only [← ENNReal.coe_min, ENNReal.coe_toNNReal]
    exact StageLaw.creg_eq (hAc.comp (continuous_id.min continuous_const))
  exact ⟨hyT, fun s => congrFun htr s⟩

end IGBlueprint.Lib.N27_4
