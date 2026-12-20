import IGBlueprint.Lib.N61_1S

/-! Deterministic pointwise counterpart of the complete-stage
dilation, for the actual successful reference witness. -/
set_option autoImplicit false
noncomputable section
open InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 InteractingSLE.Sec7.Dilation

theorem ambient_reference_path_reindex {q : ℝ} {nL nR mL mR : ℕ} (hL : nL=mL) (hR : nR=mR)
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ}
    {W B : ℝ≥0 → ℝ} {VL : Fin nL → ℝ≥0 → ℝ} {VR : Fin nR → ℝ≥0 → ℝ} {ζ : ℝ≥0∞}
    (h : IsIntegratedSLEPath q xL xR ρL ρR W VL VR B ζ) :
    IsIntegratedSLEPath q (fun i => xL (Fin.cast hL.symm i)) (fun i => xR (Fin.cast hR.symm i))
      (fun i => ρL (Fin.cast hL.symm i)) (fun i => ρR (Fin.cast hR.symm i)) W
      (fun i => VL (Fin.cast hL.symm i)) (fun i => VR (Fin.cast hR.symm i)) B ζ := by
  subst hL hR
  exact h

theorem ambient_reference_path_sdil {q : ℝ} {c : ℝ≥0} (hc : c≠0) {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) B a.life) :
    let v := wdil (√(c:ℝ))⁻¹ w
    IsIntegratedSLEPath q v.xL v.xR v.ρL v.ρR (sdil c a).W
      (fun i => (sdil c a).toDrive.left v i) (fun i => (sdil c a).toDrive.right v i)
      (dilPath c B) (sdil c a).life := by
  intro v
  have h := ambient_reference_path_reindex (length_left (√(c:ℝ))⁻¹ w) (length_right (√(c:ℝ))⁻¹ w) (hp.dilate hc)
  change IsIntegratedSLEPath q (wdil (√(c:ℝ))⁻¹ w).xL (wdil (√(c:ℝ))⁻¹ w).xR
    (wdil (√(c:ℝ))⁻¹ w).ρL (wdil (√(c:ℝ))⁻¹ w).ρR (sdil c a).W _ _ _ _
  rw [xL_wdil,xR_wdil,ρL_wdil,ρR_wdil]
  exact h

end IGBlueprint.Lib.N4_1
