import InteractingSLE.Spec.Supplement.GW2SdlScale
import QuantumZipper.Proofs.Thm18.ASepGCFwd

/-! Positive affine normalization of the actual image driver preserves
the continuous Loewner winding and rescales the centered coordinate. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE
namespace IGBlueprint.Lib.N4_1

theorem ambient_normalized_driver_read (U : ℝ → ℝ) {c : ℝ} (hc : 0<c) (d : ℝ)
    {t : ℝ} (ht : 0≤t) (z : ℂ) :
    let V := fun u => (U (c^2*u)-d)/c
    fwdMap V t ((z-d)/c)=fwdMap U (c^2*t) z/c ∧
      logDerivFwd V t ((z-d)/c)=logDerivFwd U (c^2*t) z := by
  intro V
  have he : (c:ℂ)*((z-d)/c)=z-d := by
    have hn : (c:ℂ)≠0 := ofReal_ne_zero.2 hc.ne'
    field_simp
  have hV : V=(fun u => (fun v => U v-d) (c^2*u)/c) := rfl
  refine ⟨?_,?_⟩
  · rw [hV,B3d.fwdMap_scale_of (fun v => U v-d) hc ht,he,ASep.GC.fwdMap_sub_const]
  · rw [hV,Theorem14.GW2Sdl.logDerivFwd_scale_of (fun v => U v-d) hc ht,he]
    unfold logDerivFwd
    simp_rw [ASep.GC.fwdMap_sub_const]

theorem ambient_arg_div_positive {c : ℝ} (hc : 0<c) (z : ℂ) : arg (z/c)=arg z := by
  rw [div_eq_mul_inv,←ofReal_inv]
  exact arg_mul_real (inv_pos.2 hc) z

end IGBlueprint.Lib.N4_1
