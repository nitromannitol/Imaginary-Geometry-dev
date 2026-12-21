import IGBlueprint.Lib.N21_1DiskCoordAC
import IGBlueprint.Lib.N21_1DiskForwardStep

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.RadSew

/-- The deterministic initial finite-dimensional coordinate state. -/
def diskInitialCoord (a : CircleWord) (z : ℂ) : DiskCoord a := (a.w,fun i => a.v i,z,0,0)

theorem diskCoordAt_zero {q b : ℝ} {a : CircleWord} {r : Radial} {B : Angle}
    (hs : r.solves q (b/Real.sqrt q) a B) {z : ℂ} (hz : z∈D) :
    diskCoordAt a q r B z 0=diskInitialCoord a z := by
  have hz0 : z∈r.dom 0 := radialDomain_of_bounded_before (T := 0) hs.1.1 hz (ρ := 0) (by norm_num)
    (fun s h => (not_lt_of_ge zero_le h).elim)
  have hg := radial_image_eq_integral hs.1.1 hz0
  simp only [NNReal.coe_zero,intervalIntegral.integral_same,add_zero] at hg
  have hl := radialMap_logRatio_integral (contW hs.1.1 0) hz0
  have hd := radialMap_logDeriv_integral (contW hs.1.1 0) hz0
  have hw := (hs.2 0 zero_le).2.2.2
  have hV (i : a.Idx) := ((hs.2 0 zero_le).2.2.1 i).2
  unfold cotInt at hw hV
  simp only [NNReal.coe_zero,intervalIntegral.integral_same,mul_zero,Finset.sum_const_zero,zero_div,sub_zero,add_zero] at hw hV
  unfold diskCoordAt diskInitialCoord
  rw [hw,hg]
  have h1 : logRatio (r.dom 0) (r.g 0) 0 z=0 := by
    change logRatio (radialDomain r.W 0) (radialMap r.W 0) 0 z=0
    simpa using hl
  have h2 : logDeriv (r.dom 0) (r.g 0) 0 z=0 := by
    change logDeriv (radialDomain r.W 0) (radialMap r.W 0) 0 z=0
    simpa using hd
  simp only [hV,h1,h2,NNReal.coe_zero,add_sub_cancel_right]

/-- With the deterministic initial value subtracted from the additive
constant the survivor observable starts at zero. -/
theorem diskObservable_initial_centered (a : CircleWord) (q b C : ℝ) (z : ℂ) :
    diskObservable a q b (C-a.harmonic q C z) (diskInitialCoord a z,0)=0 := by
  have h := word_harmonic_angle_terms a q C z
  unfold diskObservable diskInitialCoord diskCoordW diskCoordZ
  simp only [mul_zero,add_zero,sub_zero]
  rw [h]
  ring

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.diskCoordAt_zero
#print axioms IGBlueprint.Lib.N21_1Pair.diskObservable_initial_centered
