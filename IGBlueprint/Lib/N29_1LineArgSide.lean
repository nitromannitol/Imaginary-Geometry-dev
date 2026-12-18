import IGBlueprint.Lib.N29_1LineArg

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- The integer branch change is constant throughout a connected component of the complement. -/
theorem lineArg_of_preconnected {f : ℝ → ℂ} (hf : ProperLine f) {A : Set ℂ}
    (hA : IsPreconnected A) (hsub : A ⊆ (range f)ᶜ) {z w : ℂ} (hz : z ∈ A) (hw : w ∈ A)
    {j : ℤ} (hj : LineArg f z j) : LineArg f w j := by
  let S (n : ℤ) : Set ℂ := {w | LineArg f w n}
  have hS (n : ℤ) : IsOpen (S n) := isOpen_iff_mem_nhds.2 fun w hw => lineArg_locally hf hw
  let B := ⋃ n : {n : ℤ // n ≠ j}, S n
  have hB : IsOpen B := isOpen_iUnion fun n => hS n
  have hdis : Disjoint (S j) B := by
    refine Set.disjoint_left.2 fun w hw hwb => ?_
    obtain ⟨n,hn⟩ := mem_iUnion.1 hwb
    exact n.2 (lineArg_unique hn hw)
  have hcov : A ⊆ S j ∪ B := by
    intro w hw
    obtain ⟨n,hn⟩ := exists_lineArg hf (hsub hw)
    by_cases h : n = j
    · exact Or.inl (h ▸ hn)
    · exact Or.inr (mem_iUnion.2 ⟨⟨n,h⟩,hn⟩)
  exact hA.subset_left_of_subset_union (hS j) hB hdis hcov ⟨z,hz,hj⟩ hw

/-- A branch cut pointing either upward or downward provides an explicit normalization. -/
theorem lineArg_rotated {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} {ε : ℝ} {j : ℤ}
    (hε : |ε| = π/2) (hj : π + j*fullTurn = 2*ε)
    (h : ∀ t, cis (-ε)*(z-f t) ∈ Complex.slitPlane) : LineArg f z j := by
  let R := fun t => cis (-ε)*(z-f t)
  have hne (t : ℝ) : R t ≠ 0 := fun he => by simpa [R,he] using h t
  let a := fun t => ε + (R t).arg
  have hA (t : ℝ) : ArgOf (a t) (z-f t) := by
    have hc : ArgOf ε (cis ε) := ⟨Complex.exp_ne_zero _, by rw [norm_cis]; simp⟩
    have he : cis ε * R t = z-f t := by
      dsimp [R]
      rw [← mul_assoc, mul_comm (cis ε), cis_neg_mul_cis,one_mul]
    rw [← he]
    exact argOf_product hc ⟨hne t,(Complex.norm_mul_exp_arg_mul_I _).symm⟩
  have hRc : Continuous R := continuous_const.mul (continuous_const.sub hf.cont)
  have ha : Continuous a := continuous_const.add <| continuous_iff_continuousAt.2 fun t => by
    have ht : R t ∈ Complex.slitPlane := h t
    exact (Complex.continuousAt_arg ht).comp hRc.continuousAt
  have hb := abs_le.1 hε.le
  refine ⟨a,ha,hA,?_,?_⟩
  · filter_upwards [hf.lo.eventually (eventually_lt_atBot z.re)] with t ht
    apply arg_close_eq (hA t) ⟨(hA t).1,(Complex.norm_mul_exp_arg_mul_I _).symm⟩
    have h1 := Complex.arg_mem_Ioc (R t)
    have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (z-f t).re by rw [Complex.sub_re]; exact sub_pos.2 ht))
    rw [abs_lt] at h2
    rw [fullTurn,abs_lt]
    dsimp [a]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,hb.1,hb.2,Real.pi_pos]
  · filter_upwards [hf.hi.eventually (eventually_gt_atTop z.re)] with t ht
    apply arg_close_eq (hA t)
    · have hπ := argOf_product (x := π) (y := (f t-z).arg) (z := (-1 : ℂ)) (w := f t-z)
        (by rw [← Complex.arg_neg_one]; exact ⟨by norm_num,(Complex.norm_mul_exp_arg_mul_I _).symm⟩)
        ⟨sub_ne_zero.2 fun h => (hA t).1 (sub_eq_zero.2 h.symm),(Complex.norm_mul_exp_arg_mul_I _).symm⟩
      simpa only [neg_one_mul,neg_sub] using (argOf_add_int_mul j).2 hπ
    · have h1 := Complex.arg_mem_Ioc (R t)
      have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (f t-z).re by rw [Complex.sub_re]; exact sub_pos.2 ht))
      rw [abs_lt] at h2
      rw [fullTurn,abs_lt]
      unfold fullTurn at hj
      dsimp [a]
      constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,hb.1,hb.2,Real.pi_pos]

/-- The upper and lower components have respectively zero and minus one full turns in
the normalized directed argument convention. -/
theorem lineArg_sides {f : ℝ → ℂ} (hf : ProperLine f) :
    (∀ z ∈ upSet f, LineArg f z 0) ∧ (∀ z ∈ downSet f, LineArg f z (-1)) := by
  obtain ⟨-, -, -, hcov,hU,hD,⟨Y,hY⟩,⟨Z,hZ⟩⟩ := hf.sides
  obtain ⟨M,hM⟩ := hf.exists_im_bound 0 0
  let y := max Y (M+1)
  let z := min Z (-M-1)
  have hy : (y : ℂ)*Complex.I ∈ upSet f := hY _ (le_max_left _ _)
  have hz : (z : ℂ)*Complex.I ∈ downSet f := hZ _ (min_le_left _ _)
  have hYarg : LineArg f ((y : ℂ)*Complex.I) 0 := by
    apply lineArg_rotated hf (ε := π/2) (abs_of_pos (by positivity)) (by simp; ring)
    have hcis : cis (-(π/2)) = -Complex.I := by unfold cis; push_cast; simpa only [neg_div] using Complex.exp_neg_pi_div_two_mul_I
    intro t
    rw [hcis,Complex.mem_slitPlane_iff]
    by_cases ht : (f t).re = 0
    · left
      have hm := hM t (show (f t).re ∈ Icc (0 : ℝ) 0 by simp [ht])
      simp only [Complex.neg_im,Complex.neg_re,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,
        zero_sub,neg_neg,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,add_zero]
      linarith [le_max_right Y (M+1),lt_of_abs_lt hm]
    · right
      simpa [Complex.mul_im,Complex.sub_re] using ht
  have hZarg : LineArg f ((z : ℂ)*Complex.I) (-1) := by
    apply lineArg_rotated hf (ε := -(π/2)) (by rw [abs_neg,abs_of_pos (by positivity)]) (by unfold fullTurn; push_cast; ring)
    have hcis : cis (-(-(π/2))) = Complex.I := by rw [neg_neg]; unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I
    intro t
    rw [hcis,Complex.mem_slitPlane_iff]
    by_cases ht : (f t).re = 0
    · left
      have hm := hM t (show (f t).re ∈ Icc (0 : ℝ) 0 by simp [ht])
      simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,
        Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_one,mul_zero,add_zero]
      rw [abs_lt] at hm
      linarith [min_le_right Z (-M-1),hm.1]
    · right
      simpa [Complex.mul_im,Complex.sub_re] using ht
  exact ⟨fun w hw => lineArg_of_preconnected hf hU (hcov ▸ subset_union_left) hy hw hYarg,
    fun w hw => lineArg_of_preconnected hf hD (hcov ▸ subset_union_right) hz hw hZarg⟩

end IGBlueprint.Lib.N29_1
