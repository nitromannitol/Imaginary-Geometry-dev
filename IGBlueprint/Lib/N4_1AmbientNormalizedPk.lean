import IGBlueprint.Lib.N4_1AmbientPastImage
import IGBlueprint.Lib.N4_1AmbientAffineRead

/-! A translated continuous image driver has the identical centered
Poisson factor at the corresponding translated spatial point. -/
set_option autoImplicit false
noncomputable section
open Set Complex QuantumZipper InteractingSLE
open scoped ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Green

theorem ambient_pk_translate (W : ℝ → ℝ) (d : ℝ) {z : ℂ} (hz : z∈H) {t : ℝ} (ht : 0≤t) :
    pk (fun u => W u-d) t (z-d)=pk W t z := by
  have hzQ : z∈QuantumZipper.H := hz
  have hz' : z-(d:ℂ)∈QuantumZipper.H := by
    change 0<(z-(d:ℂ)).im
    simpa using (show 0<z.im from hz)
  have hAlive : ENNReal.ofReal t<swallowTime (fun u => W u-d) (z-d) ↔
      ENNReal.ofReal t<swallowTime W z := by
    have hle : swallowTime (fun u => W u-d) (z-d)≤ENNReal.ofReal t ↔ swallowTime W z≤ENNReal.ofReal t := by
      simpa only [fwdHull,mem_setOf_eq,hzQ,hz',true_and] using ASep.GC.mem_fwdHull_sub_const W d z t
    simpa only [not_le] using not_congr hle
  have he : fwdMap (fun u => W u-d) t (z-d)=fwdMap W t z := by
    exact ASep.GC.fwdMap_sub_const W d z t
  unfold pk
  by_cases hlt : ENNReal.ofReal t<swallowTime W z
  · rw [if_pos hlt,if_pos (hAlive.2 hlt),he]
  · rw [if_neg hlt,if_neg (fun h' => hlt (hAlive.1 h'))]

end IGBlueprint.Lib.N4_1
