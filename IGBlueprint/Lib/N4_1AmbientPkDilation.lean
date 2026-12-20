import IGBlueprint.Lib.N4_1AmbientAffineRead
import IGBlueprint.Lib.N2_2Green2

/-! The actual killed point Poisson factor transforms by the inverse
length scale under positive Loewner dilation. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE
open scoped ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green

theorem ambient_pk_dilation (W : ℝ → ℝ) {a : ℝ} (ha : 0<a) {t : ℝ} (ht : 0≤t)
    {z : ℂ} (hz : z∈H) :
    pk (fun u => W (a^2*u)/a) t (z/(a:ℂ))=a*pk W (a^2*t) z := by
  have haC : (a:ℂ)≠0 := ofReal_ne_zero.2 ha.ne'
  have hz' : z/(a:ℂ)∈H := by
    change 0<(z/(a:ℂ)).im
    rw [div_eq_mul_inv,←ofReal_inv,mul_im,ofReal_re,ofReal_im,mul_zero,zero_add]
    exact mul_pos (show 0<z.im from hz) (inv_pos.2 ha)
  have he : (a:ℂ)*(z/(a:ℂ))=z := by field_simp
  have hmem := LoewnerAlgebra.mem_fwdHull_scale_iff W ha ht (z/(a:ℂ))
  rw [he] at hmem
  have hAlive : ENNReal.ofReal t<swallowTime (fun u => W (a^2*u)/a) (z/(a:ℂ)) ↔
      ENNReal.ofReal (a^2*t)<swallowTime W z := by
    have hle : swallowTime (fun u => W (a^2*u)/a) (z/(a:ℂ))≤ENNReal.ofReal t ↔
      swallowTime W z≤ENNReal.ofReal (a^2*t) := by
      simpa only [fwdHull,mem_setOf_eq,hz,hz',true_and] using hmem
    simpa only [not_le] using not_congr hle
  have hmap : fwdMap (fun u => W (a^2*u)/a) t (z/(a:ℂ))=fwdMap W (a^2*t) z/(a:ℂ) := by
    rw [B3d.fwdMap_scale_of W ha ht,he]
  unfold pk
  by_cases h : ENNReal.ofReal (a^2*t)<swallowTime W z
  · rw [if_pos h,if_pos (hAlive.2 h),hmap]
    have hm (x : ℂ) : 2/(x/(a:ℂ))=(a:ℂ)*(2/x) := by
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    rw [hm,im_ofReal_mul]
  · rw [if_neg h,if_neg (fun h' => h (hAlive.1 h')),mul_zero]

end IGBlueprint.Lib.N4_1
