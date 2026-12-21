import IGBlueprint.Lib.N4_1ProtectedStoppedControls
import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1CanonicalChartPrefix

/-! Canonical closed force reads on every continuous driving record.
The retained and omitted coordinates are the actual original labels. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.Sec7.Lemma71B InteractingSLE.MartChar.RealFlow

def recordLeft (x : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  -rightImg (fun s => -Ito.rpath w s) (-x) t

def recordRight (x : ℝ) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  rightImg (Ito.rpath w) x t

theorem recordLeft_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t)) (x : ℝ) :
    recordLeft x w t=recordLeft x v t := by
  unfold recordLeft
  congr 1
  apply rightImg_congr (hv.comp continuous_real_toNNReal).neg t.coe_nonneg
  intro u hu
  exact congrArg Neg.neg (he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hu.2⟩)

theorem recordRight_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t)) (x : ℝ) :
    recordRight x w t=recordRight x v t :=
  rightImg_congr (hv.comp continuous_real_toNNReal) t.coe_nonneg
    (fun u hu => he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 hu.2⟩) x

theorem recordLeft_continuous {w : ℝ≥0 → ℝ} (hw : Continuous w) (x : ℝ) :
    Continuous (recordLeft x w) :=
  (MartChar.isForcePath_rightImg (hw.comp continuous_real_toNNReal).neg (-x)).1.neg

theorem recordRight_continuous {w : ℝ≥0 → ℝ} (hw : Continuous w) (x : ℝ) :
    Continuous (recordRight x w) :=
  (MartChar.isForcePath_rightImg (hw.comp continuous_real_toNNReal) x).1

theorem recordLeft_zero {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0=0)
    {x : ℝ} (hx : x≤0) : recordLeft x w 0=x := by
  unfold recordLeft
  have h : Continuous (fun s => -Ito.rpath w s) := (hw.comp continuous_real_toNNReal).neg
  rw [NNReal.coe_zero,rightImg_zero h (by simp [Ito.rpath,hw0]) (neg_nonneg.2 hx),neg_neg]

theorem recordRight_zero {w : ℝ≥0 → ℝ} (hw : Continuous w) (hw0 : w 0=0)
    {x : ℝ} (hx : 0≤x) : recordRight x w 0=x := by
  unfold recordRight
  have h : Continuous (Ito.rpath w) := hw.comp continuous_real_toNNReal
  rw [NNReal.coe_zero,rightImg_zero h (by simp [Ito.rpath,hw0]) hx]

theorem adapted_recordLeft {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {w : ℝ≥0 → Ω → ℝ} (hw : Adapted F w)
    (hc : ∀ ω, Continuous (w · ω)) (x : ℝ) :
    Adapted F (fun t ω => recordLeft x (w · ω) t) :=
  (MartChar.stronglyAdapted_geomL hw.stronglyAdapted hc (fun _ : Fin 1 => x) 0).adapted

theorem adapted_recordRight {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {w : ℝ≥0 → Ω → ℝ} (hw : Adapted F w)
    (hc : ∀ ω, Continuous (w · ω)) (x : ℝ) :
    Adapted F (fun t ω => recordRight x (w · ω) t) :=
  (MartChar.stronglyAdapted_geomR hw.stronglyAdapted hc (fun _ : Fin 1 => x) 0).adapted

variable {nL nR mL mR : ℕ}

def retainedRecordForces (xL : Fin nL → ℝ) (xR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : Fin mL ⊕ Fin mR → ℝ :=
  Sum.elim (fun i => recordLeft (xL (eL i)) w t) (fun j => recordRight (xR (eR j)) w t)

def remoteRecordDrift (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR)
    (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := by
  classical
  exact (∑ i∈Finset.univ.filter (fun i => i∉range eL), ρL i/(w t-recordLeft (xL i) w t))+
    ∑ i∈Finset.univ.filter (fun i => i∉range eR), ρR i/(w t-recordRight (xR i) w t)

theorem retainedRecordForces_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t)) (xL : Fin nL → ℝ) (xR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) :
    retainedRecordForces xL xR eL eR w t=retainedRecordForces xL xR eL eR v t := by
  funext i
  cases i with
  | inl i => exact recordLeft_prefix hv he _
  | inr i => exact recordRight_prefix hv he _

theorem remoteRecordDrift_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t)) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ)
    (eL : Fin mL ↪ Fin nL) (eR : Fin mR ↪ Fin nR) :
    remoteRecordDrift xL ρL xR ρR eL eR w t=remoteRecordDrift xL ρL xR ρR eL eR v t := by
  classical
  unfold remoteRecordDrift
  rw [he ⟨bot_le,le_rfl⟩]
  simp_rw [recordLeft_prefix hv he,recordRight_prefix hv he]

theorem recordInnovation_prefix {w v : ℝ≥0 → ℝ} (hv : Continuous v) {t : ℝ≥0}
    (he : EqOn w v (Icc 0 t)) (q : ℝ) (xL ρL : Fin nL → ℝ) (xR ρR : Fin nR → ℝ) :
    recordInnovation q xL ρL xR ρR w t=recordInnovation q xL ρL xR ρR v t := by
  change (w t - (∑ i,(-ρL i/2)*(recordLeft (xL i) w t-xL i)) -
    (∑ i,(-ρR i/2)*(recordRight (xR i) w t-xR i)))/Real.sqrt q = _
  rw [he ⟨bot_le,le_rfl⟩]
  simp_rw [recordLeft_prefix hv he,recordRight_prefix hv he]
  rfl

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.recordInnovation_prefix
#print axioms IGBlueprint.Lib.N4_1.adapted_recordLeft
#print axioms IGBlueprint.Lib.N4_1.remoteRecordDrift_prefix
