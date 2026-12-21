import IGBlueprint.Lib.N4_1ProtectedRecord
import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1ClosedStageForce

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex QuantumZipper InteractingSLE IGBlueprint Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N4_1Cut

/-- Restore the force coordinates of the generated record from the
actual recorded driver and the original force labels. -/
def recordForceStage (w : Word) (a : Stage) : Stage :=
  ⟨⟨a.W,fun side i =>
    match side with
    | .left => if h : i<w.left.length then recordLeft (w.xL ⟨i,h⟩) a.W else fun _=>0
    | .right => if h : i<w.right.length then recordRight (w.xR ⟨i,h⟩) a.W else fun _=>0,
    a.life⟩,a.η⟩

@[simp] theorem recordForceStage_W (w : Word) (a : Stage) : (recordForceStage w a).W=a.W := rfl
@[simp] theorem recordForceStage_life (w : Word) (a : Stage) : (recordForceStage w a).life=a.life := rfl
@[simp] theorem recordForceStage_eta (w : Word) (a : Stage) : (recordForceStage w a).η=a.η := rfl

theorem recordForceStage_left (w : Word) (a : Stage) (i : Fin w.left.length) :
    (recordForceStage w a).toDrive.left w i=recordLeft (w.xL i) a.W := by
  unfold recordForceStage Drive.left
  simp only [Stage.toDrive]
  rw [dif_pos i.isLt]

theorem recordForceStage_right (w : Word) (a : Stage) (i : Fin w.right.length) :
    (recordForceStage w a).toDrive.right w i=recordRight (w.xR i) a.W := by
  unfold recordForceStage Drive.right
  simp only [Stage.toDrive]
  rw [dif_pos i.isLt]

theorem recordForceStage_generated {w : Word} {a : Stage} (ha : a.generated) :
    (recordForceStage w a).generated := ha

theorem recordForceStage_path (w : Word) (a : Stage) :
    (recordForceStage w a).path=a.path := path_congr rfl rfl

/-- The full original driver determines the force data at the
closed observation, including both endpoints and every merged mark. -/
theorem recordForceStage_actual_prefix {q : ℝ} {w : Word} {a b : Stage} {β : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) β a.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤a.life)
    (hWb : Continuous b.W) (he : EqOn b.W a.W (Icc 0 T)) :
    (∀ i, EqOn ((recordForceStage w b).toDrive.left w i) (a.toDrive.left w i) (Icc 0 T)) ∧
      (∀ i, EqOn ((recordForceStage w b).toDrive.right w i) (a.toDrive.right w i) (Icc 0 T)) := by
  obtain ⟨hL,hR⟩ := stopped_force_read hp hf.1 (fun i => hf.2.1 _ _) (fun i => hf.2.1 _ _) hT hTl hWb he
  exact ⟨fun i t ht => by rw [recordForceStage_left]; exact (hL i ht).symm,
    fun i t ht => by rw [recordForceStage_right]; exact (hR i ht).symm⟩


/-- The canonical force read has ordered coordinates, including
coincident marks, for every finite time of any continuous driver. -/
theorem recordForceStage_ordered {w : Word} {a : Stage} (hw : w.ordered)
    (hW : Continuous a.W) (T : ℝ≥0) :
    let b := recordForceStage w a
    (b.reword w T).ordered ∧
      (∀ i,b.toDrive.left w i T≤b.W T) ∧
      (∀ i,b.W T≤b.toDrive.right w i T) := by
  intro b
  let W := Ito.rpath a.W
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hLa : Antitone (fun i => b.toDrive.left w i T) := by
    intro i j hij
    change (recordForceStage w a).toDrive.left w j T≤(recordForceStage w a).toDrive.left w i T
    rw [recordForceStage_left,recordForceStage_left]
    unfold recordLeft
    exact neg_le_neg (MartChar.RealFlow.rightImg_mono_index hWc.neg T.coe_nonneg
      (neg_le_neg (hw.1 hij)))
  have hRa : Monotone (fun i => b.toDrive.right w i T) := by
    intro i j hij
    change (recordForceStage w a).toDrive.right w i T≤(recordForceStage w a).toDrive.right w j T
    rw [recordForceStage_right,recordForceStage_right]
    unfold recordRight
    exact MartChar.RealFlow.rightImg_mono_index hWc T.coe_nonneg (hw.2.2.1 hij)
  have hL (i : Fin w.left.length) : b.toDrive.left w i T≤b.W T := by
    rw [recordForceStage_left,recordForceStage_W]
    unfold recordLeft
    have h := MartChar.RealFlow.le_rightImg hWc.neg (-w.xL i) T.coe_nonneg
    change -W T≤_ at h
    have ht : W T=a.W T := by simp [W,Ito.rpath]
    rw [ht] at h
    exact neg_le.mp h
  have hR (i : Fin w.right.length) : b.W T≤b.toDrive.right w i T := by
    rw [recordForceStage_right,recordForceStage_W]
    unfold recordRight
    simpa only [W,Ito.rpath,Real.toNNReal_coe] using (MartChar.RealFlow.le_rightImg hWc (w.xR i) T.coe_nonneg)
  refine ⟨⟨?_,?_,?_,?_⟩,hL,hR⟩
  · intro i j hij
    simp_rw [N15_1M.xL_rw]
    exact sub_le_sub_right (hLa (show Fin.cast N15_1M.length_left_rw i≤Fin.cast N15_1M.length_left_rw j from hij)) _
  · intro i
    rw [N15_1M.xL_rw]
    exact sub_nonpos.2 (hL _)
  · intro i j hij
    simp_rw [N15_1M.xR_rw]
    exact sub_le_sub_right (hRa (show Fin.cast N15_1M.length_right_rw i≤Fin.cast N15_1M.length_right_rw j from hij)) _
  · intro i
    rw [N15_1M.xR_rw]
    exact sub_nonneg.2 (hR _)
end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.recordForceStage_actual_prefix

#print axioms IGBlueprint.Lib.N4_1.recordForceStage_ordered
