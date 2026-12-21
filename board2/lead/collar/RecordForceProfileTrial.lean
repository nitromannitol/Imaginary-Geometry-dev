import IGBlueprint.Lib.N4_1ProtectedRecord
import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1ClosedStageForce
import IGBlueprint.Lib.N4_1CanonicalPairProfile
import IGBlueprint.Lib.N4_1AmbientRecordPointTarget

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

/-- On the active physical set the original Borel mean read is
exactly the canonical original record's restarted harmonic mean. -/
theorem record_stage_active_mean {Y : Type} [MeasurableSpace Y] (q : ℝ) {w : Word} (hw : w.ordered)
    {a : Stage} (haw : Continuous a.W) {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread : R d=(a.life,a.W)) {z : ℂ}
    (hz : z∈H\fwdHull (fun r : ℝ => a.W r.toNNReal) a.life.toNNReal) :
    ambientReferenceActiveMean q w R d z=
      ((recordForceStage w a).reword w a.life.toNNReal).mean q (fwdMap (fun r : ℝ => a.W r.toNNReal) a.life.toNNReal z)-
      chi q*(logDerivFwd (fun r : ℝ => a.W r.toNNReal) a.life.toNNReal z).im := by
  obtain ⟨hord,hL,hR⟩ := recordForceStage_ordered hw haw a.life.toNNReal
  let b := recordForceStage w a
  have h := active_stage_mean_read (q:=q) (w:=w)
    (W:=fun t (_ : Unit)=>a.W t) (VL:=fun i t (_ : Unit)=>recordLeft (w.xL i) a.W t)
    (VR:=fun i t (_ : Unit)=>recordRight (w.xR i) a.W t) (σ:=fun _=>a.life.toNNReal)
    () b haw rfl (fun i => congrFun (recordForceStage_left w a i).symm _) 
    (fun i => congrFun (recordForceStage_right w a i).symm _) hord hL hR hz
  unfold ambientReferenceActiveMean
  rw [hread]
  exact h

/-- A negative canonical Borel point correction is the actual
reconstructed-record discrepancy on the full physical outer cap. -/
theorem canonical_record_discrepancy_direct {Y : Type} [MeasurableSpace Y] {q : ℝ} {N : Nest} {A : Launch}
    (ha : A.valid N) {a : Stage} (haw : Continuous a.W) {v : Word}
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y) (hread : R₁ d=(a.life,a.W))
    {J : Set ℂ} {ψ : ℂ → ℂ} {α : ℂ → ℝ} (hJ : MapsTo (localCoord A.embed) (points N.outer.inside) J) :
    let b := recordForceStage A.word a
    let R := ambientReferenceActiveMean q v R₂ d
    ∀ z∈points N.outer.inside,
      canonicalLaunchDiscrepancy q A b a.life.toNNReal R ψ α z =
      -ambientRecordPointTarget q A.word v R₁ R₂ J ψ α (d,localCoord A.embed z) := by
  intro b R z hz
  let f := localCoord A.embed
  let W := fun r : ℝ => a.W r.toNNReal
  let T := a.life.toNNReal
  have hzH : f z∈H := (embed_pt ha hz).2
  have hWc : Continuous (R₁ d).2 := by rw [hread]; exact haw
  have h := ambient_point_target_read (q:=q) (w:=A.word) (v:=v) (W:=fun t d => (R₁ d).2 t)
    (V:=fun t d => (R₂ d).2 t) (WL:=fun i t d => recordLeft (A.word.xL i) (R₁ d).2 t)
    (WR:=fun i t d => recordRight (A.word.xR i) (R₁ d).2 t)
    (VL:=fun i t d => recordLeft (v.xL i) (R₂ d).2 t)
    (VR:=fun i t d => recordRight (v.xR i) (R₂ d).2 t)
    (σ:=fun d => (R₁ d).1.toNNReal) (η:=fun d => (R₂ d).1.toNNReal)
    (ψ:=ψ) (a₀:=α) d hWc (hJ hz) hzH
  unfold ambientRecordPointTarget
  rw [h]
  by_cases hk : f z∈fwdHull W T
  · have hn : d∉{d' | f z∉fwdHull (Ito.rpath (fun t => (R₁ d').2 t)) (R₁ d').1.toNNReal} := by
      intro hx
      change f z∉fwdHull (Ito.rpath (fun t => (R₁ d).2 t)) (R₁ d).1.toNNReal at hx
      rw [hread] at hx
      exact hx hk
    rw [indicator_of_notMem hn,neg_zero]
    unfold canonicalLaunchDiscrepancy
    change (if f z∈fwdHull W T then 0 else _)=0
    rw [if_pos hk]
  · have hn : d∈{d' | f z∉fwdHull (Ito.rpath (fun t => (R₁ d').2 t)) (R₁ d').1.toNNReal} := by
      change f z∉fwdHull (Ito.rpath (fun t => (R₁ d).2 t)) (R₁ d).1.toNNReal
      rw [hread]
      exact hk
    rw [indicator_of_mem hn]
    change _=-(R (ψ (f z))-ambientReferenceActiveMean q A.word R₁ d (f z)-chi q*α (f z))
    rw [record_stage_active_mean q ha.1.1 haw d hread ⟨hzH,hk⟩]
    unfold canonicalLaunchDiscrepancy
    change (if f z∈fwdHull W T then 0 else _)=_
    rw [if_neg hk]
    unfold closedLaunchMean
    simp only [b, f, recordForceStage_W]
    ring

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.recordForceStage_actual_prefix

#print axioms IGBlueprint.Lib.N4_1.recordForceStage_ordered

#print axioms IGBlueprint.Lib.N4_1.canonical_record_discrepancy_direct
