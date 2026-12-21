import IGBlueprint.Lib.N27_2Turn

set_option autoImplicit false
noncomputable section

open Set Topology Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The actual half-plane argument is continuous on the closed
upper half-plane away from zero, including the negative real
bank with its upper value. -/
theorem continuousOn_upperArg :
    ContinuousOn Complex.arg {z : ℂ|0≤z.im ∧ z≠0} := by
  intro z hz
  by_cases h : z∈Complex.slitPlane
  · exact (Complex.continuousAt_arg h).continuousWithinAt
  · have hnot := fun h' : 0<z.re ∨ z.im≠0=>h (Complex.mem_slitPlane_iff.2 h')
    have hre : z.re≤0 := le_of_not_gt fun hr=>hnot (Or.inl hr)
    have him : z.im=0 := by by_contra hne;exact hnot (Or.inr hne)
    have hre' : z.re<0 := lt_of_le_of_ne hre (fun he=>hz.2 (Complex.ext he him))
    exact (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hre' him).mono (fun w hw=>hw.1)

/-- The chosen closed-side argument is continuous at the real
bank in its own side convention. This includes the incoming
lower half-plane value at a negative real displacement. -/
theorem continuousOn_halfArg (e : Side) :
    ContinuousOn (Flattening.halfArg e) {z : ℂ|0≤e.sign*z.im ∧ z≠0} := by
  cases e
  · change ContinuousOn (fun z : ℂ=>-(star z).arg) {z : ℂ|0≤ -1*z.im ∧ z≠0}
    apply (continuousOn_upperArg.comp continuous_star.continuousOn ?_).neg
    intro z hz
    refine ⟨?_,?_⟩
    · change 0≤(star z).im
      simpa [Complex.star_def] using hz.1
    · exact star_ne_zero.2 hz.2
  · simpa [Flattening.halfArg,Side.select,Side.sign] using continuousOn_upperArg

/-- The limiting half-plane convention at either nonzero real
displacement gives the exact signed value. -/
theorem halfArg_negative_real (e : Side) {x : ℝ} (hx : x<0) :
    Flattening.halfArg e (x:ℂ)=e.select (-Real.pi) Real.pi := by
  cases e <;> simp [Flattening.halfArg,Side.select,Complex.arg_ofReal_of_neg hx]

theorem halfArg_positive_real (e : Side) {x : ℝ} (hx : 0<x) :
    Flattening.halfArg e (x:ℂ)=0 := by
  cases e <;> simp [Flattening.halfArg,Side.select,Complex.arg_ofReal_of_nonneg hx.le]

end IGBlueprint.Lib.N28_2
