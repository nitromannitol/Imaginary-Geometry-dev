import IGBlueprint.Lib.N4_1AmbientReferencePathDilation
import IGBlueprint.Lib.N4_1AmbientReferenceActiveDilation
import IGBlueprint.Lib.N4_1AmbientReferenceActiveRead
import IGBlueprint.Lib.N4_1ActiveStageMean

/-! A single actual reference witness reads its restarted mean and
winding in the canonical normalized record, pointwise at every active
point. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N61_1 N2_2Integrand InteractingSLE.Sec7.Dilation

theorem ambient_reference_witness_mean {Y : Type} {q : ℝ} {c : ℝ≥0} (hc : c≠0)
    {w : Word} {a : Stage} {B : ℝ≥0 → ℝ}
    (hf : a.toDrive.frozen w)
    (hp : IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR a.W
      (fun i => a.toDrive.left w i) (fun i => a.toDrive.right w i) B a.life)
    {S : ℝ≥0} (hS : 0<S) (hle : (S:ℝ≥0∞)≤a.life)
    (ho : (a.reword w S).ordered) (hl : ∀ i,a.toDrive.left w i S≤a.W S)
    (hr : ∀ i,a.W S≤a.toDrive.right w i S)
    {R : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (d : Y)
    (hread : R d=(((S/c:ℝ≥0):ℝ≥0∞),fun t => (sdil c a).W (min t (S/c))))
    {z : ℂ} (hz : z∈H\fwdHull (Ito.rpath a.W) S) :
    ambientReferenceActiveMean q (wdil (√(c:ℝ))⁻¹ w) R d (z/(√(c:ℝ):ℂ))=
      (a.reword w S).mean q (fwdMap (Ito.rpath a.W) S z)-chi q*(logDerivFwd (Ito.rpath a.W) S z).im := by
  let X (_ : Unit) := a
  let T (_ : Unit) := S
  let Y' (_ : Unit) := sdil c a
  let T' (_ : Unit) := S/c
  let v := wdil (√(c:ℝ))⁻¹ w
  have hpos : 0<c := pos_iff_ne_zero.2 hc
  have hz' : z/(√(c:ℝ):ℂ)∈H := by
    change 0<(z/(√(c:ℝ):ℂ)).im
    rw [div_eq_mul_inv,←ofReal_inv,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add]
    exact mul_pos (show 0<z.im from hz.1) (inv_pos.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 hpos)))
  have hS' : ((S/c:ℝ≥0):ℝ≥0∞)≤(sdil c a).life := by
    change ((S/c:ℝ≥0):ℝ≥0∞)≤a.life/(c:ℝ≥0∞)
    rw [ENNReal.coe_div hc]
    exact ENNReal.div_le_div_right hle _
  letI : MeasurableSpace Unit := ⊤
  have hnew := ambient_reference_active_read (X:=Y') (σ:=T')
    (B:=fun t (_ : Unit) => dilPath c B t) () d hread (ambient_reference_path_sdil hc hp)
    (frozen_sdil hc hf).1 (fun i => (frozen_sdil hc hf).2.1 .left i)
    (fun i => (frozen_sdil hc hf).2.1 .right i) (div_pos hS hpos) hS' hz'
  have hscale := ambient_reference_active_dilation (X:=X) (σ:=T) (w:=w) (q:=q) hc () hf.1 hz.1
  have hold := active_stage_mean_read (q:=q) (w:=w) (W:=drvW X)
    (VL:=drvL w X) (VR:=drvR w X) (σ:=T) () a hf.1 rfl (fun _ => rfl) (fun _ => rfl)
    ho hl hr hz
  exact hnew.symm.trans (hscale.trans hold)

end IGBlueprint.Lib.N4_1
