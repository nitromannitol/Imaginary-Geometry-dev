import IGBlueprint.Lib.RadWinC
import IGBlueprint.Lib.N21_1DiskMean

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.SW

/-- The moving Cayley chart transforms the radial Poisson factor by
exactly the square root of the chordal capacity clock speed. -/
theorem mob_poisson_factor {A C θ w : ℝ} (hA : 0<A) (hp : Real.sin ((θ-w)/2)≠0)
    {z : ℂ} (hz : z∈D) :
    (A*(Real.cot ((θ-w)/2)^2+1)/2)*(-2*((mob A C (cis θ) z-mob A C (cis θ) (cis w))⁻¹).im)=
      (radQ (z*cis (-w))).re := by
  have hn (a : ℝ) : cis a-z≠0 := by
    intro he
    have hh := congrArg norm (sub_eq_zero.1 he)
    rw [norm_cis] at hh
    have hlt := mem_ball_zero_iff.1 hz
    linarith
  have hpw := cis_sub_ne hp
  have hp0 := cis_ne_zero θ
  have hw0 := cis_ne_zero w
  have hA0 : (A:ℂ)≠0 := Complex.ofReal_ne_zero.2 hA.ne'
  have he : (A:ℂ)*((Real.cot ((θ-w)/2):ℂ)^2+1)*
      (mob A C (cis θ) z-mob A C (cis θ) (cis w))⁻¹ =
      -(Real.cot ((θ-w)/2):ℂ)-I*radQ (z*cis (-w)) := by
    rw [← cay_cis hp,mob_sub A C (cis θ) z (cis w) (hn θ) hpw,SW.cis_neg]
    unfold cay radQ
    have hzw : z-cis w≠0 := sub_ne_zero.2 (sub_ne_zero.1 (hn w)).symm
    have hq : 1-z*(cis w)⁻¹≠0 := by
      intro he
      apply hn w
      have h := sub_eq_zero.1 he
      field_simp at h
      exact sub_eq_zero.2 h
    field_simp [hA0,hp0,hw0,hn θ,hn w,hpw,hzw,hq]
    ring_nf
    simp only [Complex.I_sq,Complex.I_pow_four]
    ring_nf
  -- The first two factors are real.
  have hfact : (A:ℂ)*((Real.cot ((θ-w)/2):ℂ)^2+1)=
      (A*(Real.cot ((θ-w)/2)^2+1):ℝ) := by push_cast;rfl
  rw [hfact] at he
  have him' := congrArg Complex.im he
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.neg_im,Complex.sub_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,add_zero,zero_add,neg_zero,zero_sub] at him'
  nlinarith

set_option maxHeartbeats 800000 in
/-- A traced radial window identifies the surviving original-clock
Poisson factor with the centered chordal one at the corresponding
clock, including points already swallowed by that time. -/
theorem window_poisson_factor {W : Angle} {T : ℝ} {θ A C u : ℝ → ℝ}
    (hw : IsWindow W T θ A C u) {t : ℝ≥0} (ht : (t:ℝ)≤T) {z : ℂ} (hz : z∈D) :
    (if z∈radialDomain W t then (radQ (radialMap W t z*cis (-W t))).re else 0)=
      Real.sqrt (udot A θ W t)*
        (if mob (A 0) (C 0) (cis (θ 0)) z∉QuantumZipper.fwdHull (chordDriver A C θ W u T) (u t)
          then -2*((QuantumZipper.fwdMap (chordDriver A C θ W u T) (u t)
            (mob (A 0) (C 0) (cis (θ 0)) z))⁻¹).im else 0) := by
  have htm : (t:ℝ)∈Icc 0 T := ⟨t.2,ht⟩
  have hroot : Real.sqrt (udot A θ W t)=A t*(zc θ W t^2+1)/2 := by
    rw [show udot A θ W t=(A t*(zc θ W t^2+1)/2)^2 by unfold udot;ring,Real.sqrt_sq_eq_abs]
    have hA := hw.A_pos t htm
    exact abs_of_pos (by positivity)
  by_cases h : z∈radialDomain W t
  · have h' := (hw.mem_radialDomain_iff ht hz).1 h
    have hsep : Real.sin ((θ t-W t)/2)≠0 := by simpa only [Real.toNNReal_coe] using hw.sep t htm
    have hzCay : cay (cis (θ t)) (cis (W t))=(zc θ W t:ℂ) := by
      unfold zc
      rw [Real.toNNReal_coe]
      exact cay_cis hsep
    have he : (wch A C θ W t:ℂ) = mob (A t) (C t) (cis (θ t)) (cis (W t)) := by
      simp only [wch,mob_eq,hzCay,Complex.ofReal_add,Complex.ofReal_mul]
    rw [if_pos h,if_pos h',hw.fwdMap_chart ht h,hroot,he]
    have hroot' : A t*(zc θ W t^2+1)/2=A t*(Real.cot ((θ t-W t)/2)^2+1)/2 := by
      simp only [zc,Real.toNNReal_coe]
    rw [hroot']
    exact (mob_poisson_factor (A := A t) (C := C t) (θ := θ t) (w := W t) (z := radialMap W t z)
      (hw.A_pos t htm) hsep (radialMap_mem h)).symm
  · have h' : ¬mob (A 0) (C 0) (cis (θ 0)) z∉QuantumZipper.fwdHull (chordDriver A C θ W u T) (u t) :=
      fun h' => h ((hw.mem_radialDomain_iff ht hz).2 h')
    simp only [if_neg h,if_neg h',mul_zero]

end IGBlueprint.Lib.N21_1Pair
