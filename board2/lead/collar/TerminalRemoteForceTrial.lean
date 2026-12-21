import IGBlueprint.Lib.N4_1ProtectedTerminalMean
import IGBlueprint.Lib.N4_1SurvivingForceHeights
import IGBlueprint.Lib.N4_1RealForwardClosed
import IGBlueprint.Lib.N4_1ClosedStageForce

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex QuantumZipper InteractingSLE IGBlueprint ConformalImage Zhan.Retarget
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

/-- Strictly remote original marks remain beyond their protected bank
endpoints at the actual closed comparison time. -/
theorem terminal_remote_force_bounds {q : ℝ} {w : Word} {A : Stage} {β : ℝ≥0 → ℝ}
    (hf : A.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR A.W
      (fun i => A.toDrive.left w i) (fun i => A.toDrive.right w i) β A.life)
    {T : ℝ≥0} (hT : 0<T) (hTl : (T:ℝ≥0∞)≤A.life) {l r : ℝ} (hl : l<0) (hr : 0<r)
    {uL uR : ℝ → ℂ}
    (hL : IsForwardSol (fun t : ℝ => A.W t.toNNReal) l T uL)
    (hR : IsForwardSol (fun t : ℝ => A.W t.toNNReal) r T uR) :
    (∀ i, w.xL i<l → A.toDrive.left w i T <(gmap (fun t : ℝ => A.W t.toNNReal) T l).re) ∧
    (∀ i, r<w.xR i → (gmap (fun t : ℝ => A.W t.toNNReal) T r).re<A.toDrive.right w i T) := by
  let W := fun t : ℝ => A.W t.toNNReal
  have hW : Continuous W := hf.1.comp continuous_real_toNNReal
  have hW0 : W 0=0 := by simpa [W] using hp.1
  have hLc (i : Fin w.left.length) : Continuous (A.toDrive.left w i) := hf.2.1 _ _
  have hRc (i : Fin w.right.length) : Continuous (A.toDrive.right w i) := hf.2.1 _ _
  obtain ⟨hLf,hRf⟩ := closed_forces_of_local_path hT (hp.isSLEPathUpTo hTl) hLc hRc
  obtain ⟨hLu,hLuc,hL0,hLsafe,_⟩ := real_forward_closed hW hW0 (NNReal.coe_pos.2 hT) hl.ne hL
  obtain ⟨hRu,hRuc,hR0,hRsafe,_⟩ := real_forward_closed hW hW0 (NNReal.coe_pos.2 hT) hr.ne' hR
  change (uL 0).re+W 0=l at hL0
  change (uR 0).re+W 0=r at hR0
  have hLinit (i : Fin w.left.length) : A.toDrive.left w i 0=w.xL i := hp.2.1 i
  have hRinit (i : Fin w.right.length) : A.toDrive.right w i 0=w.xR i := hp.2.2.1 i
  have hTI : (T:ℝ)∈Icc 0 (T:ℝ) := ⟨T.coe_nonneg,le_rfl⟩
  have hGL : (gmap W T l).re=(uL T).re+W T := by rw [gmap,fwdMap_eq_of_isForwardSol hW hL hTI,add_re,ofReal_re]
  have hGR : (gmap W T r).re=(uR T).re+W T := by rw [gmap,fwdMap_eq_of_isForwardSol hW hR hTI,add_re,ofReal_re]
  constructor
  · intro i hi
    have h0 : (uL 0).re+W 0≠A.toDrive.left w i (0:ℝ).toNNReal := by
      rw [hL0,Real.toNNReal_zero,hLinit i]
      exact hi.ne'
    have h := surviving_force_comparisons hW hLu ((hLc i).comp continuous_real_toNNReal).continuousOn
      hLuc (hLf i) hLsafe h0 T hTI
    have hv : A.toDrive.left w i (T:ℝ).toNNReal < (uL T).re+W T := h.2.mpr (by
      change A.toDrive.left w i (0:ℝ).toNNReal < (uL 0).re+W 0
      rw [hL0,Real.toNNReal_zero,hLinit i]; exact hi)
    rw [Real.toNNReal_coe] at hv
    change _ < (gmap W T l).re
    rw [hGL]
    exact hv
  · intro i hi
    have h0 : (uR 0).re+W 0≠A.toDrive.right w i (0:ℝ).toNNReal := by
      rw [hR0,Real.toNNReal_zero,hRinit i]
      exact hi.ne
    have h := surviving_force_comparisons hW hRu ((hRc i).comp continuous_real_toNNReal).continuousOn
      hRuc (hRf i) hRsafe h0 T hTI
    have hv : (uR T).re+W T < A.toDrive.right w i (T:ℝ).toNNReal := h.1.mpr (by
      change (uR 0).re+W 0 < A.toDrive.right w i (0:ℝ).toNNReal
      rw [hR0,Real.toNNReal_zero,hRinit i]; exact hi)
    rw [Real.toNNReal_coe] at hv
    change (gmap W T r).re < _
    rw [hGR]
    exact hv

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.terminal_remote_force_bounds
