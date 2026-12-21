import IGBlueprint.Lib.N42_1ActiveWordRead

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1ActiveClosedLaw

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Restart InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW2KM2
open N42_1LaunchClosedLaw N42_1Announced N42_1RegularDriver N42_1RecordField

/-- At a finite retained record, the actual active field, restarted
labelled word and force-record mean all match the closed physical stop. -/
theorem closed_geometry {q : ℝ} {w : Word} {a : Stage} {T : ℝ≥0∞} {b : ℝ≥0→ℝ}
    (hw : w.ready) (hreg : N2_3.Regular w a)
    (hpath : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i=>a.toDrive.left w i) (fun i=>a.toDrive.right w i) b a.life)
    (hgood : IsGoodStopPath q w.xL w.xR w.ρL w.ρR T (a.W,a.life)
      (fun i=>a.toDrive.left w i) (fun i=>a.toDrive.right w i) b)
    {e : Event} (he : stage e=RootData.stopped a (min T a.life).toNNReal)
    {s : ℕ→ℝ≥0} (hs : ∀ n,(s n:ℝ≥0∞)<a.life)
    (hlim : Tendsto s atTop (𝓝 (min T a.life).toNNReal))
    {xL xR ρL ρR : ℕ→ℝ} (hxL : ∀ i : Fin w.left.length,xL i=w.xL i)
    (hxR : ∀ i : Fin w.right.length,xR i=w.xR i)
    (hρL : ∀ i : Fin w.left.length,ρL i=w.ρL i)
    (hρR : ∀ i : Fin w.right.length,ρR i=w.ρR i) (h : HField) :
    wordRead w e=a.reword w (min T a.life).toNNReal ∧
    (wordRead w e).ordered ∧
    recField q (recOf T (a.W,a.life)) h=a.active q h (min T a.life).toNNReal ∧
    EqOn ((wordRead w e).mean q)
      (forceWord q w.left.length w.right.length
        (fun i=>markPosL (rdrv (recOf T (a.W,a.life))) (rtime (recOf T (a.W,a.life))) (xL i))
        (fun j=>markPos (rdrv (recOf T (a.W,a.life))) (rtime (recOf T (a.W,a.life))) (xR j)) ρL ρR 0).mean H := by
  have hcap : ((min T a.life).toNNReal:ℝ≥0∞)≤a.life := ENNReal.coe_toNNReal_le_self.trans (min_le_right _ _)
  have hword : wordRead w e=a.reword w (min T a.life).toNNReal := by
    unfold wordRead
    rw [he]
    change N42_1WordReads.rewordC (RootData.stopped a (min T a.life).toNNReal) w (min T a.life).toNNReal=_
    exact N42_1StoppedRecord.reword_stopped_eq hreg.1.1 hreg.1.2.1 w _
  have hord : (wordRead w e).ordered := by
    rw [hword]
    by_cases h0 : (min T a.life).toNNReal=0
    · rw [h0,N42_1Origin.reword_zero hreg]
      exact hw.1
    · exact (N4_1.terminal_force_order hreg.1 hpath (pos_iff_ne_zero.2 h0) hcap).1
  refine ⟨hword,hord,(active_eq_recField hgood hreg.1.1 hreg.2.2.1 h).symm,?_⟩
  rw [hword]
  exact record_mean_eq hgood hreg.1.1 (fun i=>hreg.1.2.1 _ _) (fun j=>hreg.1.2.1 _ _)
    hs hlim hxL hxR hρL hρR

end IGBlueprint.Lib.N42_1ActiveClosedLaw

#print axioms IGBlueprint.Lib.N42_1ActiveClosedLaw.closed_geometry
