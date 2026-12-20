import IGBlueprint.Lib.N4_1AmbientActiveMeanRead
import IGBlueprint.Lib.N4_1RecordInnovation
import IGBlueprint.Lib.N4_1RecordForceGeometry
import IGBlueprint.Lib.N4_1StoppedRecordRead

/-! The actual closed restarted reference mean, including its winding
and swallowed-point zero, is read from the normalized stopped driver. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Adapt N2_2Integrand

def ambientReferenceActiveMean {Y : Type} (q : ℝ) (w : Word) (R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (d : Y) (z : ℂ) : ℝ :=
  ambientActiveMean q w (fun t (_ : Unit) => (R d).2 t)
    (fun i t _ => recordLeft (w.xL i) (R d).2 t)
    (fun i t _ => recordRight (w.xR i) (R d).2 t)
    (fun _ => (R d).1.toNNReal) () z

set_option maxHeartbeats 700000 in
theorem ambient_reference_active_read {Ω Y : Type} [MeasurableSpace Ω] {q : ℝ} {w : Word}
    {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {σ : Ω → ℝ≥0} {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)}
    (ω : Ω) (d : Y)
    (hr : R d=((σ ω:ℝ≥0∞),fun t => (X ω).W (min t (σ ω))))
    (hpath : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W
      (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω) (X ω).life)
    (hW : Continuous (X ω).W) (hL : ∀ i, Continuous ((X ω).toDrive.left w i))
    (hR : ∀ i, Continuous ((X ω).toDrive.right w i))
    (hσ : 0<σ ω) (hle : (σ ω:ℝ≥0∞)≤(X ω).life) {z : ℂ} (hz : z∈H) :
    ambientActiveMean q w (drvW X) (drvL w X) (drvR w X) σ ω z=ambientReferenceActiveMean q w R d z := by
  classical
  let T := σ ω
  let W := (X ω).W
  let V := (R d).2
  have hcap : (R d).1.toNNReal=T := by rw [hr]; rfl
  have hV : Continuous V := by rw [show V=fun t => W (min t T) from congrArg Prod.snd hr]; exact hW.comp (continuous_id.min continuous_const)
  have he : EqOn V W (Icc 0 T) := by
    intro t ht
    change (R d).2 t=W t
    rw [hr]
    change W (min t T)=W t
    rw [min_eq_left ht.2]
  obtain ⟨hl,hr'⟩ := stopped_force_read hpath hW hL hR hσ hle hV he
  have hW' : EqOn (Ito.rpath W) (Ito.rpath V) (Icc 0 (T:ℝ)) := fun t ht =>
    (he ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 ht.2⟩).symm
  have hHull : fwdHull (Ito.rpath W) T=fwdHull (Ito.rpath V) T := QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn (hW.comp continuous_real_toNNReal)
    (hV.comp continuous_real_toNNReal) T.coe_nonneg hW'
  by_cases h : z∈fwdHull (Ito.rpath W) T
  · have hnot : z∉H\fwdHull (Ito.rpath W) T := fun hh => hh.2 h
    have hnot' : z∉H\fwdHull (Ito.rpath V) T := by rw [←hHull]; exact hnot
    have hz0 : ambientLiveForward (drvW X) ω z (σ ω)=0 := by
      rw [ambientLiveForward,max_eq_left (σ ω).coe_nonneg]
      exact if_neg hnot
    have hz0' : ambientLiveForward (fun t (_ : Unit) => V t) () z (T:ℝ)=0 := by
      rw [ambientLiveForward,max_eq_left T.coe_nonneg]
      exact if_neg hnot'
    unfold ambientReferenceActiveMean ambientActiveMean
    simp only [hcap]
    rw [hz0,hz0']
    simp
  · have hz' : z∈H\fwdHull (Ito.rpath W) T := ⟨hz,h⟩
    have hz'' : z∈H\fwdHull (Ito.rpath V) T := by rw [←hHull]; exact hz'
    have ho := ambient_active_mean_read (q:=q) (w:=w) (W:=drvW X) (VL:=drvL w X) (VR:=drvR w X) (σ:=σ) ω hW hz'
    rw [ho]
    unfold ambientReferenceActiveMean
    have hn := ambient_active_mean_read (q:=q) (w:=w) (W:=fun t (_ : Unit) => V t)
      (VL:=fun i t _ => recordLeft (w.xL i) V t) (VR:=fun i t _ => recordRight (w.xR i) V t)
      (σ:=fun _ => (R d).1.toNNReal) () hV (by simpa only [hcap] using hz'')
    rw [hn]
    unfold couplingMean
    simp only [hcap]
    have hm : ambientEvolutionMean q w (drvW X) (drvL w X) (drvR w X) ω T=
        ambientEvolutionMean q w (fun t (_ : Unit) => V t) (fun i t _ => recordLeft (w.xL i) V t)
          (fun i t _ => recordRight (w.xR i) V t) () T := by
      unfold ambientEvolutionMean
      congr 2
      · funext i
        change Fin w.left.length at i
        change (X ω).toDrive.left w i T-W T=recordLeft (w.xL i) V T-V T
        have hval : (X ω).toDrive.left w i T=recordLeft (w.xL i) V T := hl i ⟨bot_le,le_rfl⟩
        rw [hval,he ⟨bot_le,le_rfl⟩]
      · funext i
        change Fin w.right.length at i
        change (X ω).toDrive.right w i T-W T=recordRight (w.xR i) V T-V T
        have hval : (X ω).toDrive.right w i T=recordRight (w.xR i) V T := hr' i ⟨bot_le,le_rfl⟩
        rw [hval,he ⟨bot_le,le_rfl⟩]
    change ambientEvolutionMean q w (drvW X) (drvL w X) (drvR w X) ω T (fwdMap (Ito.rpath W) T z)-
      chi q*(logDerivFwd (Ito.rpath W) T z).im=_
    rw [hm,Ito.fwdMap_congr_of_eqOn hW',Ito.logDerivFwd_congr_of_eqOn hW' T.coe_nonneg le_rfl]

end IGBlueprint.Lib.N4_1
