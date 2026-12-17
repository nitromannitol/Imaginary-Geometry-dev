import IGBlueprint.Lib.N4_5MeanObserve
import InteractingSLE.Spec.Sec2.T2426Cert

/-! Agreement of the measurable closing-mean observation with the frozen means on all eligible
pockets of a regular stage. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_5MeanObserveCorrect

open IGBlueprint IGBlueprint.Lib.N4_5ClosingMean IGBlueprint.Lib.N4_5MeanObserve
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5ZE
open InteractingSLE.Certify2426 InteractingSLE.MartChar.RealFlow

/-- At live times the geometric force images lie on the appropriate sides of the driver. -/
theorem mark_order {w : Word} {a : Stage} (htr : a.toDrive.transports w) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < a.life) :
    (∀ i, a.toDrive.left w i t ≤ a.W t) ∧ (∀ i, a.W t ≤ a.toDrive.right w i t) := by
  constructor
  · intro i
    obtain ⟨v, hv, he⟩ := (htr t ht).1 i
    obtain ⟨hc, -, -, him⟩ := isLeftForceImage_iff.1 hv
    have h := le_rightImg ((hc.comp continuous_real_toNNReal).neg) (-w.xL i) t.coe_nonneg
    rw [he ⟨zero_le, le_rfl⟩, him t]
    change -a.stopW t (t : ℝ).toNNReal ≤ _ at h
    rw [Real.toNNReal_coe, Drive.stopW, min_self] at h
    change -a.W t ≤ rightImg (fun s : ℝ => -a.stopW t s.toNNReal) (-w.xL i) t at h
    simpa only [neg_neg] using neg_le_neg h
  · intro i
    obtain ⟨v, hv, he⟩ := (htr t ht).2 i
    obtain ⟨hc, -, -, him⟩ := isRightForceImage_iff.1 hv
    have h := le_rightImg (hc.comp continuous_real_toNNReal) (w.xR i) t.coe_nonneg
    rw [he ⟨zero_le, le_rfl⟩, him t]
    change a.stopW t (t : ℝ).toNNReal ≤ _ at h
    rw [Real.toNNReal_coe, Drive.stopW, min_self] at h
    exact h

/-- The jointly measurable mean agrees at every point of each eligible pocket with the
canonical closing mean. -/
theorem eqOn_meanObs {k : ℝ} {w : Word} {a : Stage} (ha : a.generated)
    (hf : a.toDrive.frozen w) (hs : N2_8.SimpleStage a) (htr : a.toDrive.transports w)
    (hl : w.legal → a.life = ⊤) {p : Pocket} (hp : p.eligible w a.path)
    (hF : N4_5ZL.Frozen k w a p) : EqOn (fun z => meanObs k w (z, a)) (closingMean k w a)
      (points p.dom) := by
  intro z hz
  have hzH := (pocket_sub_offTr hp.1 hz).1
  have hclose := closing_eq ha hs hl hp hF hz
  have hpos := closeTime_pos ha hs hp.1 (N4_5ZQ.good_of_eligible hl hp)
  have hT : 0 < closing a z := hclose.symm ▸ hpos
  have hle : closing a z ≤ a.life := min_le_left _ _
  have he : (fun n => meanStep k w n (z, a)) =
      (fun n => N4_5W.stageMean k w a (approach (closing a z) n) z) := by
    funext n
    rw [meanStep_eq, closeObs_eq hf.1 hzH]
    have ht := approach_lt hT n
    have ht' := ht.trans_le hle
    have hz' : z ∈ QuantumZipper.H \ QuantumZipper.fwdHull (fun s : ℝ => a.W s.toNNReal)
        (approach (closing a z) n : ℝ) := ⟨hzH, fun h => Set.disjoint_left.1
          (N4_5ZM.disjoint_hull hp.1 hF (hclose ▸ ht)) hz h⟩
    exact stageMeanObs_eq hf.1 ht' hz' (mark_order htr ht').1 (mark_order htr ht').2
  unfold meanObs closingMean
  change limsup (fun n => meanStep k w n (z, a)) atTop =
    limsup (fun n => N4_5W.stageMean k w a (approach (closing a z) n) z) atTop
  rw [he]

/-- The measurable version of the mean has the required point means and is locally integrable
on the whole eligible union at each regular stage with the frozen values. -/
theorem meanObs_spec {k : ℝ} {w : Word} {a : Stage} (ha : a.generated)
    (hf : a.toDrive.frozen w) (hs : N2_8.SimpleStage a) (htr : a.toDrive.transports w)
    (hl : w.legal → a.life = ⊤) (hF : ∀ p : Pocket, p.eligible w a.path → N4_5ZL.Frozen k w a p) :
    LocallyIntegrableOn (fun z => meanObs k w (z, a)) (Vs w a.path) ∧
      ∀ p : Pocket, p.eligible w a.path → PointMean k w p (fun z => meanObs k w (z, a)) := by
  have hc := closingMean_spec ha hs hl hF
  have he : EqOn (fun z => meanObs k w (z, a)) (closingMean k w a) (Vs w a.path) := by
    intro z hz
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz
    exact eqOn_meanObs ha hf hs htr hl hp (hF p hp) hzp
  refine ⟨(hc.1.congr he).locallyIntegrableOn (isOpen_Vs w a.path).measurableSet, ?_⟩
  intro p hp
  obtain ⟨u, hu, h⟩ := hc.2 p hp
  refine ⟨u, hu, fun z hz => ?_⟩
  have hzp : localCoord p.chart z ∈ points p.dom := by
    rw [← (pocket_facts hp.1).2.2.2.1]
    exact mem_image_of_mem _ hz
  exact (he (mem_Vs hp hzp)).trans (h z hz)

end IGBlueprint.Lib.N4_5MeanObserveCorrect
