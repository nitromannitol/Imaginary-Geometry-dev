import IGBlueprint.Lib.PrintedR4AGoSheet

/-!
# The branch of the logarithm along a path from the origin

A path from `0` which avoids the cut has a continuous logarithm, seen from the cone point, which
starts at the principal value. So it does not depend on the cut.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped Real ComplexConjugate

namespace IGBlueprint.PrintedIV.R4A

open IGBlueprint IGBlueprint.Lib

/-- The cut lies in the open upper half plane. -/
theorem cutSet_im_pos {p : ℕ → ℂ} {n : ℕ} (hpos : ∀ k ≤ n, 0 < (p k).im) {y : ℂ}
    (hy : y ∈ cutSet p n) : 0 < y.im := by
  rcases hy with hy | ⟨v, hv0, rfl⟩
  · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
    have hj' : j < n := Finset.mem_range.1 hj
    exact (convex_halfSpace_im_gt (0 : ℝ)).segment_subset (hpos j hj'.le) (hpos (j + 1) hj') hyj
  · have := hpos n le_rfl
    have hv1 : 0 ≤ v := hv0
    simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith

/-- **The logarithm along a path from the origin.** -/
theorem lineSheet_branch {p : ℕ → ℂ} {n : ℕ} {p0 : ℂ} (hpz : p 0 = p0)
    (hpos : ∀ k ≤ n, 0 < (p k).im) {ξ : ℝ → ℂ} {b : ℝ} (hξ : ContinuousOn ξ (Icc 0 b))
    (h0 : ξ 0 = 0) (hncut : ∀ m ∈ Icc 0 b, ξ m ∉ cutSet p n) :
    ContinuousOn (fun m => (lineSheet p n).log (ξ m - p0)) (Icc 0 b) ∧
      (∀ m ∈ Icc 0 b, exp ((lineSheet p n).log (ξ m - p0)) = ξ m - p0) ∧
      (lineSheet p n).log (ξ 0 - p0) = Complex.log (-p0) := by
  have hp0 : 0 < p0.im := hpz ▸ hpos 0 (Nat.zero_le _)
  have hne : ∀ m ∈ Icc 0 b, ξ m - p0 ≠ 0 := fun m hm e => by
    have := ne_of_notMem_cutSet (hncut m hm) (Nat.zero_le n)
    rw [hpz] at this
    exact this e
  have e : (fun m => (lineSheet p n).log (ξ m - p0))
      = fun m => (Real.log ‖ξ m - p0‖ : ℂ) + (lineArg p n (ξ m) : ℂ) * I := by
    funext r
    show (Real.log ‖ξ r - p0‖ : ℂ) + (lineArg p n (ξ r - p0 + p 0) : ℂ) * I = _
    rw [hpz, sub_add_cancel]
  refine ⟨?_, fun m hm => exp_lineSheet fun i hi => ?_, ?_⟩
  · rw [e]
    intro m hm
    have h1 : ContinuousWithinAt (fun m => lineArg p n (ξ m)) (Icc 0 b) m :=
      (harmonicAt_lineArg (hncut m hm)).1.continuousAt.comp_continuousWithinAt (hξ m hm)
    exact (continuous_ofReal.continuousAt.comp_continuousWithinAt
      (((hξ m hm).sub continuousWithinAt_const).norm.log (norm_ne_zero_iff.2 (hne m hm)))).add
      ((continuous_ofReal.continuousAt.comp_continuousWithinAt h1).mul continuousWithinAt_const)
  · rw [hpz, sub_add_cancel]
    exact ne_of_notMem_cutSet (hncut m hm) hi
  · have harg : lineArg p n 0 = arg (-p0) := by
      have h1 := arg_add_lineArg_ofReal (p := p) (n := n) hpos 0
      rw [ofReal_zero, hpz] at h1
      have h2 : arg (-p0) ≠ π := fun e => by
        have h3 := (arg_eq_pi_iff.1 e).2
        rw [neg_im] at h3
        linarith
      have h4 : (0 : ℂ) - conj p0 = conj (-p0) := by rw [map_neg, zero_sub]
      rw [h4, arg_conj, ite_eq_right h2] at h1
      linarith
    rw [congrFun e 0, h0, zero_sub, harg, Complex.log]

end IGBlueprint.PrintedIV.R4A
