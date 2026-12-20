import IGBlueprint.Lib.N4_6RestartActual
import IGBlueprint.Lib.N4_6PrefixRead

/-! The exact stopped prefix is a measurable function of the recorded driving
history. Thus the local physical domains and their normalized coordinates can
be read from the stopping-time sigma algebra, including at finite lifetimes. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N4_6HistoryRead

open IGBlueprint InteractingSLE IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6PrefixRead
open IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.PathMeasurable IGBlueprint.Lib.StrongMarkov
open Sec7 LocalExt Sec5.Markov

/-- Read the trace up to the recorded stop, with the endpoint included. -/
def histStage {nL nR : ℕ} (y : DrivingHist nL nR) : Stage :=
  N6_3.frz (histTime y) (StageLaw.creg (LP.drivingTrace ((histTime y : ℝ≥0∞), histDrv y)).2)

def histPrefix {nL nR : ℕ} (y : DrivingHist nL nR) : Curve := Curve.ofRaw (raw (histStage y))

theorem measurable_histStage (nL nR : ℕ) : Measurable (histStage (nL := nL) (nR := nR)) := by
  have hTm : Measurable (fun y : DrivingHist nL nR => (histTime y : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_histTime
  have hWm : Measurable (histDrv (nL := nL) (nR := nR)) := measurable_pi_iff.2 measurable_histDrv_apply
  have hη : Measurable fun y : DrivingHist nL nR => (histStage y).η := by
    apply StageLaw.measurable_creg
    intro t
    exact (measurable_pi_apply t).comp (measurable_snd.comp
      (LP.measurable_drivingTrace.comp (hTm.prodMk hWm)))
  refine StageLaw.measurable_of_comap ?_
  have hD : Measurable (fun y : DrivingHist nL nR => (histStage y).toDrive) := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine measurable_const.prodMk (measurable_const.prodMk (hTm.prodMk ?_))
    convert measurable_const (a := true) using 1
    funext y
    exact decide_eq_true (by simp [histStage,N6_3.frz]; exact continuous_zero)
  refine hD.prodMk (hη.prodMk ?_)
  convert measurable_const (a := true) using 1
  funext y
  exact decide_eq_true (StageLaw.continuous_creg _)

theorem measurable_histPrefix (nL nR : ℕ) : Measurable (histPrefix (nL := nL) (nR := nR)) :=
  PathMeasurable.measurable_path'.comp (measurable_histStage nL nR)

variable {κ : ℝ} {w : Word} {Ω : Type} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {T : Ω → ℝ≥0} {ω : Ω}

/-- The history prefix on an alive generating sample is the exact frozen
segment at that stop. -/
theorem histPrefix_eq (hg : (stageOfC w W VL VR ζ ω).generated)
    (hp : IsIntegratedSLEPath κ w.xL w.xR w.ρL w.ρR (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) (fun t => B t ω) (ζ ω))
    (hgood : StageLaw.Good κ w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω))
    (ht0 : 0 < T ω) (ht : (T ω : ℝ≥0∞) < ζ ω) :
    histPrefix (stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω) =
      (stageOfC w W VL VR ζ ω).segment (T ω) := by
  let A := stageOfC w W VL VR ζ ω
  let y := stoppedHistory (completedState W VL VR ζ) (fun ω => (T ω : WithTop ℝ≥0)) ω
  have hyT : histTime y = T ω := histTime_stoppedHistory (completedState W VL VR ζ) T ω
  have hη : IsGeneratingTrace A.W (T ω : ℝ≥0∞) A.η :=
    ⟨hg.1.1,hg.1.2.1.mono fun t ht' => ht'.trans ht.le,fun t ht' => hg.1.2.2 t (ht'.trans ht)⟩
  have hwe (s : ℝ≥0) (hs : (s : ℝ≥0∞) < T ω) : histDrv y s = A.W s := by
    have hs' : s ≤ T ω := (ENNReal.coe_le_coe.1 hs.le)
    rw [histDrv_stoppedHistory hp.2.2.2.1 hp.1 ht,min_eq_left hs']
    exact (hgood.2.2 s (hs.trans ht)).1.symm
  have hW0 : A.W 0 = 0 := hgood.2.1.1
  have hD := LP.drivingTrace_eq hη hgood.1.1.continuousOn hW0 hwe
  have hAc := N2_5.continuous_eta_of_generated hg
  have htr : (histStage y).η = fun s => A.η (min s (T ω)) := by
    change StageLaw.creg (LP.drivingTrace ((histTime y : ℝ≥0∞),histDrv y)).2 = _
    rw [hyT,hD]
    simp only [← ENNReal.coe_min,ENNReal.coe_toNNReal]
    exact StageLaw.creg_eq (hAc.comp (continuous_id.min continuous_const))
  have hst : histStage y = N6_3.frz (T ω) (fun s => A.η (min s (T ω))) := by
    change StageLaw.creg (LP.drivingTrace ((histTime y : ℝ≥0∞),histDrv y)).2 = _ at htr
    unfold histStage N6_3.frz
    rw [htr,hyT]
  rw [histPrefix,hst,← dseg_eq_before hg hgood.1.1 hW0 ht0 ht]
  have he : N6_3.dTrace (T ω) (N6_3.kpath A) = fun s => A.η (min s (T ω)) := by
    unfold N6_3.dTrace
    have hval (s : ℝ≥0) : LP.traceAt (min s (T ω)) (N6_3.kpath A) = A.η (min s (T ω)) := by
      have hlt : ((min s (T ω) : ℝ≥0) : ℝ≥0∞) < A.life :=
        (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt ht
      rw [LP.traceAt_congr (w' := A.W) (fun r hr => by
        simp [N6_3.kpath,(ENNReal.coe_le_coe.2 hr).trans_lt hlt])]
      exact LP.traceAt_eq_of_isGeneratingTrace hg.1 hgood.1.1.continuousOn hW0 hlt
    simp_rw [hval]
    exact StageLaw.creg_eq (hAc.comp (continuous_id.min continuous_const))
  rw [dseg,he]

end IGBlueprint.Lib.N4_6HistoryRead
