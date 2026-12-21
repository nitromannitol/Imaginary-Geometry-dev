import IGBlueprint.Lib.N62_4ChartUniform
import IGBlueprint.Lib.N62_4RestartCarrier
import IGBlueprint.Lib.N4_6BankSample

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N62_4 InteractingSLE N4_6ReceiverCharts N4_6HistoryRead N2_8
open InteractingSLE.LocalExt N4_6HistoryInverse N4_6

/-- The universal preselected chart carrier of 62.4 applies to the
complete reference chord of every actual return record, including
all genuine landing-end restarts. It is independent of the later
choice of a receiving chart or selected contact. -/
theorem ae_return_reference_carrier {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    {E : Set (Word×(Curve×HField))} (hE : MeasurableSet E)
    (hfull : ∀ u,u.ready → ∀ᵐ z∂paired k u,(u,z)∈E) (s : Side) (v : ℝ) :
    ∀ᵐ z∂paired k w, ∃ a : Stage,a.path=z.1 ∧
      a.generated ∧ Continuous a.W ∧ a.W 0=0 ∧ 0<a.life ∧ SimpleStage a ∧
      (∃ B : ℝ≥0→ℝ,IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR a.W
        (fun i=>a.toDrive.left w i) (fun j=>a.toDrive.right w j) B a.life) ∧
      (w,z)∈E ∧
      ∀ t : ℝ≥0,a.landingEnd w s v t →
        ∃ K : DrivingHist w.left.length w.right.length,∃ b : Stage,
          histPrefix K=a.segment t ∧ histChart K=N37_3.lchart a.toDrive.realDriver t ∧
          b.generated ∧ Continuous b.W ∧ b.W 0=0 ∧ b.life=a.life-t ∧
          (∀ u : ℝ≥0,(u:ℝ≥0∞)<b.life → b.W u=a.W (t+u)-a.W t) ∧
          b.path=a.liftedFuture t ∧
          (a.reword w t,(b.path,a.active k z.2 t))∈E := by
  have h := (N4_6BankSample.ae_bank_stage hk hw).and (ae_landing_carrier hk.1 hw.1 hE hfull (s:=s) (v:=v))
  have h' := N4_6BankSample.ae_paired_exists_stage hk.1 hw.1 h
  filter_upwards [h',hfull w hw] with z hz hzE
  obtain ⟨a,ha,⟨hg,hW,h0,hLife,hS,hB⟩,hL⟩ := hz
  exact ⟨a,ha,hg,hW,h0,hLife,hS,hB,hzE,hL⟩

end IGBlueprint.Lib.N28_2
