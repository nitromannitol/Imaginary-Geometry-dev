import IGBlueprint.Lib.N48_1FinSame
import IGBlueprint.Lib.N29_7FinRead

/-!
# Node 40.4: the argument of a composed chart

`arg_comp`: if `F = L ∘ φ` on the half plane, the turns of `F` and `L` agree on the right half line, and `v` is the argument of `φ'`
which vanishes on the right half line, then the arguments of `F'` and `L'` differ by `v`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N48_1Fin

theorem argOf_div {a b : ℝ} {x y : ℂ} (h : ArgOf a (x * y)) (h' : ArgOf b x) : ArgOf (a - b) y := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  have hy : y ≠ 0 := right_ne_zero_of_mul h1
  refine ⟨hy, ?_⟩
  have hx : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h3
  have hb : cis b ≠ 0 := by unfold cis; exact Complex.exp_ne_zero _
  have he : cis a = cis b * cis (a - b) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  refine mul_left_cancel₀ (mul_ne_zero hx hb) ?_
  rw [← h4, h2, he, norm_mul]
  push_cast
  have h5 := congrArg (fun t => t * ((‖y‖ : ℂ) * cis (a - b))) h4
  rw [h5]; ring

theorem argOf_arg {z : ℂ} (h : z ≠ 0) : ArgOf z.arg z := by
  refine ⟨h, ?_⟩
  unfold cis
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

theorem re_pos_of_argOf {a : ℝ} {z : ℂ} (h : ArgOf a z) (ha : |a| < 1) : 0 < z.re := by
  rw [h.2]
  unfold cis
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have := abs_lt.1 ha
  exact mul_pos (norm_pos_iff.2 h.1) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)

/-- The slopes of a map have positive real part where the derivative has. -/
theorem slope_re {φ : ℂ → ℂ} {B : Set ℂ} (hB : Convex ℝ B) (hBo : IsOpen B) (hd : DifferentiableOn ℂ φ B)
    (hre : ∀ z ∈ B, 0 < (deriv φ z).re) {z w : ℂ} (hz : z ∈ B) (hw : w ∈ B) : 0 < (dslope φ z w).re := by
  rcases eq_or_ne w z with rfl | h
  · rw [dslope_same]; exact hre _ hz
  rw [dslope_of_ne _ h, slope_def_field]
  have hzw : w - z ≠ 0 := sub_ne_zero.2 h
  let g : ℝ → ℝ := fun s => (φ (z + s * (w - z)) / (w - z)).re
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, z + s * (w - z) ∈ B := fun s hs => by
    have := hB.add_smul_sub_mem hz hw hs
    rwa [Complex.real_smul] at this
  have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (deriv φ (z + s * (w - z))).re s := fun s hs => by
    have h1 := (hd.differentiableAt (hBo.mem_nhds (hm s hs))).hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ => z + u * (w - z)) (w - z) (s : ℂ) := by
      simpa using ((hasDerivAt_id (s : ℂ)).mul_const (w - z)).const_add z
    have h3 := (HasDerivAt.comp (s : ℂ) h1 h2).div_const (w - z)
    rw [mul_div_cancel_right₀ _ hzw] at h3
    exact h3.real_of_complex
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope g zero_lt_one (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
    fun s hs => (hg s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt
  rw [(hg c (Ioo_subset_Icc_self hc)).deriv] at he
  have h4 := hre _ (hm c (Ioo_subset_Icc_self hc))
  rw [he] at h4
  have h5 : (g 1 - g 0) / (1 - 0) = ((φ w - φ z) / (w - z)).re := by
    show ((φ (z + ((1 : ℝ) : ℂ) * (w - z)) / (w - z)).re - (φ (z + ((0 : ℝ) : ℂ) * (w - z)) / (w - z)).re) / (1 - 0) = _
    rw [Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero, add_sub_cancel, sub_zero, div_one, sub_div, Complex.sub_re]
  rwa [h5] at h4

/-- The chain rule for divided differences. -/
theorem dslope_chain {F L φ : ℂ → ℂ} (hL : DifferentiableOn ℂ L H) (hφ : DifferentiableOn ℂ φ H) (hm : MapsTo φ H H)
    (hi : InjOn φ H) (hF : ∀ z ∈ H, F z = L (φ z)) {z w : ℂ} (hz : z ∈ H) (hw : w ∈ H) :
    dslope F z w = dslope L (φ z) (φ w) * dslope φ z w := by
  rcases eq_or_ne w z with rfl | h
  · rw [dslope_same, dslope_same, dslope_same]
    have h1 : F =ᶠ[𝓝 w] L ∘ φ := by filter_upwards [H_open.mem_nhds hw] with u hu using hF u hu
    rw [h1.deriv_eq]
    exact deriv_comp w (hL.differentiableAt (H_open.mem_nhds (hm hw))) (hφ.differentiableAt (H_open.mem_nhds hw))
  · have h1 : φ w ≠ φ z := fun e => h (hi hw hz e)
    rw [dslope_of_ne _ h, dslope_of_ne _ h1, dslope_of_ne _ h, slope_def_field, slope_def_field, slope_def_field, hF z hz, hF w hw]
    have := sub_ne_zero.2 h1
    have := sub_ne_zero.2 h
    field_simp

theorem int_zero_of_lt {j : ℤ} (h : |(j : ℝ) * (2 * π)| < 2 * π) : j = 0 := by
  have h1 : |(j : ℝ)| < 1 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) Real.two_pi_pos.le
    linarith
  have : |j| < 1 := by exact_mod_cast h1
  exact Int.abs_lt_one_iff.1 this

/-- **The argument of a composed chart.** -/
theorem arg_comp {F L φ : ℂ → ℂ} {S T : ℂ → ℂ → ℝ} {ΘF ΘL : ℂ × ℂ → ℝ} {v : ℂ → ℝ}
    (hF : Diag F S ΘF) (hL : Diag L T ΘL)
    (hS : PairLift (closure H \ {0}) F S) (hT : PairLift (closure H \ {0}) L T)
    (hLd : DifferentiableOn ℂ L H) (hφd : DifferentiableOn ℂ φ H) (hφc : ContinuousOn φ (closure H \ {0}))
    (hφm : MapsTo φ (closure H \ {0}) (closure H \ {0})) (hφH : MapsTo φ H H) (hφi : InjOn φ (closure H \ {0}))
    (hFL : ∀ z ∈ H, F z = L (φ z)) (hv : Lift H φ v) (hv0 : ∀ x : ℝ, 0 < x → Tendsto v (𝓝[H] (x : ℂ)) (𝓝 0))
    (hcal : ∀ x y : ℝ, 0 < x → 0 < y → x ≠ y → S x y = T (φ x) (φ y)) :
    ∀ z ∈ H, ΘF (z, z) = ΘL (φ z, φ z) + v z := by
  have hiH : InjOn φ H := hφi.mono H_sub
  let E : ℂ × ℂ → ℝ := fun q => ΘF q - ΘL (φ q.1, φ q.2)
  have hEc : ContinuousOn E (H ×ˢ H) := by
    refine hF.cont.sub (hL.cont.comp (f := fun q : ℂ × ℂ => (φ q.1, φ q.2)) ?_ fun q hq => ⟨hφH hq.1, hφH hq.2⟩)
    exact (hφd.continuousOn.comp continuousOn_fst fun q hq => hq.1).prodMk (hφd.continuousOn.comp continuousOn_snd fun q hq => hq.2)
  have hEa : ∀ q ∈ H ×ˢ H, ArgOf (E q) (dslope φ q.1 q.2) := fun q hq => by
    have h1 := hF.arg q hq
    rw [dslope_chain hLd hφd hφH hiH hFL hq.1 hq.2] at h1
    exact argOf_div h1 (hL.arg (φ q.1, φ q.2) ⟨hφH hq.1, hφH hq.2⟩)
  -- one integer on the diagonal
  obtain ⟨j, hj⟩ := arg_const (convex_H.isPreconnected) (x := fun z => E (z, z)) (y := v) (z := deriv φ)
    (hEc.comp (continuous_id.prodMk continuous_id).continuousOn fun z hz => ⟨hz, hz⟩) hv.1
    (fun z hz => by have := hEa (z, z) ⟨hz, hz⟩; rwa [dslope_same] at this) hv.2
  -- a half disk where the argument is small
  obtain ⟨δ, hδ, hB⟩ : ∃ δ > 0, ∀ z ∈ ball ((1 : ℝ) : ℂ) δ ∩ H, |v z| < 1 := by
    have h1 := (hv0 1 one_pos).eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact ⟨δ, hδ, fun z hz => by have := h2 hz; simpa [Real.dist_eq] using this⟩
  set B := ball ((1 : ℝ) : ℂ) δ ∩ H
  have hBH : B ⊆ H := inter_subset_right
  have hBc : Convex ℝ B := (convex_ball _ _).inter convex_H
  have hBo : IsOpen B := isOpen_ball.inter H_open
  have hre : ∀ z ∈ B, ∀ w ∈ B, 0 < (dslope φ z w).re := fun z hz w hw =>
    slope_re hBc hBo (hφd.mono hBH) (fun u hu => re_pos_of_argOf (hv.2 u (hBH hu)) (hB u hu)) hz hw
  have hsub : B ×ˢ B ⊆ H ×ˢ H := prod_mono hBH hBH
  have hdc := (N29_5Fin.continuousOn_dslope H_open hφd).mono hsub
  obtain ⟨k, hk⟩ := arg_const (hBc.prod hBc).isPreconnected (x := E) (y := fun q => (dslope φ q.1 q.2).arg)
    (z := fun q => dslope φ q.1 q.2) (hEc.mono hsub)
    (fun q hq => ContinuousAt.comp_continuousWithinAt (f := fun q : ℂ × ℂ => dslope φ q.1 q.2)
      (Complex.continuousAt_arg (.inl (hre _ hq.1 _ hq.2))) (hdc q hq))
    (fun q hq => hEa q (hsub hq)) fun q hq => argOf_arg fun h => by have := hre _ hq.1 _ hq.2; rw [h] at this; simp at this
  have hsm : ∀ q ∈ B ×ˢ B, |(dslope φ q.1 q.2).arg| < π / 2 := fun q hq =>
    Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (hre _ hq.1 _ hq.2))
  -- the integer of the half disk is zero
  have hin : ∀ x : ℝ, |x - 1| < δ → (x : ℂ) ∈ closure B := fun x hx => by
    refine isOpen_ball.inter_closure ⟨?_, ofReal_clH x⟩
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hx
  set y : ℝ := 1 + δ / 2 with hy
  have hy0 : 0 < y := by positivity
  have hy1 : (1 : ℝ) ≠ y := by rw [hy]; linarith
  have hcl : (((1 : ℝ) : ℂ), (y : ℂ)) ∈ closure (B ×ˢ B) := by
    rw [closure_prod_eq]
    refine ⟨hin 1 (by simpa using hδ), hin y ?_⟩
    rw [hy, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
  have hk0 : k = 0 := by
    refine int_zero_of_lt (j := k) ?_
    let P : Set (ℂ × ℂ) := {z | z.1 ∈ closure H \ {0} ∧ z.2 ∈ closure H \ {0} ∧ z.1 ≠ z.2}
    let E' : ℂ × ℂ → ℝ := fun q => S q.1 q.2 - T (φ q.1) (φ q.2)
    have hE'c : ContinuousOn E' P := by
      refine ContinuousOn.sub hS.1 (hT.1.comp (f := fun q : ℂ × ℂ => (φ q.1, φ q.2)) ?_ fun q hq =>
        ⟨hφm hq.1, hφm hq.2.1, fun e => hq.2.2 (hφi hq.1 hq.2.1 e)⟩)
      exact (hφc.comp continuousOn_fst fun q hq => hq.1).prodMk (hφc.comp continuousOn_snd fun q hq => hq.2.1)
    have hmem : (((1 : ℝ) : ℂ), (y : ℂ)) ∈ P :=
      ⟨⟨ofReal_clH 1, by simp⟩, ⟨ofReal_clH y, by simpa using hy0.ne'⟩, fun e => hy1 (Complex.ofReal_injective e)⟩
    have h1 : (((1 : ℝ) : ℂ), (y : ℂ)) ∈ closure (B ×ˢ B ∩ {q | q.1 ≠ q.2}) := by
      have ho : IsOpen {q : ℂ × ℂ | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
      have := ho.inter_closure (t := B ×ˢ B) ⟨hmem.2.2, hcl⟩
      rwa [inter_comm] at this
    have h2 : E' (((1 : ℝ) : ℂ), (y : ℂ)) ∈ closure (E' '' (B ×ˢ B ∩ {q | q.1 ≠ q.2})) :=
      ((hE'c _ hmem).mono fun q hq => ⟨H_sub (hBH hq.1.1), H_sub (hBH hq.1.2), hq.2⟩).mem_closure_image h1
    have h3 : E' (((1 : ℝ) : ℂ), (y : ℂ)) = 0 := sub_eq_zero.2 (hcal 1 y one_pos hy0 hy1)
    have h4 : closure (E' '' (B ×ˢ B ∩ {q | q.1 ≠ q.2})) ⊆ closedBall ((k : ℝ) * (2 * π)) (π / 2) := by
      refine closure_minimal ?_ isClosed_closedBall
      rintro _ ⟨q, hq, rfl⟩
      have e1 : E' q = E q := by
        show S q.1 q.2 - T (φ q.1) (φ q.2) = ΘF q - ΘL (φ q.1, φ q.2)
        rw [hF.eq q (hsub hq.1) hq.2, hL.eq (φ q.1, φ q.2) ⟨hφH (hBH hq.1.1), hφH (hBH hq.1.2)⟩ fun e =>
          hq.2 (hiH (hBH hq.1.1) (hBH hq.1.2) e)]
      rw [mem_closedBall, Real.dist_eq, e1, hk q hq.1, add_sub_cancel_right]
      exact (hsm q hq.1).le
    have h5 := h4 h2
    rw [h3, mem_closedBall, Real.dist_eq, zero_sub, abs_neg] at h5
    linarith [Real.pi_pos]
  -- comparison on the diagonal
  obtain ⟨z₀, hz₀⟩ : B.Nonempty := closure_nonempty_iff.1 ⟨_, hin 1 (by simpa using hδ)⟩
  have hj0 : j = 0 := by
    refine int_zero_of_lt (j := j) ?_
    have h1 := hj z₀ (hBH hz₀)
    have h2 := hk (z₀, z₀) ⟨hz₀, hz₀⟩
    have h3 := abs_lt.1 (hsm (z₀, z₀) ⟨hz₀, hz₀⟩)
    have h4 := abs_lt.1 (hB z₀ hz₀)
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at h2
    simp only at h1 h2 h3
    rw [abs_lt]
    constructor <;> linarith [Real.pi_gt_three]
  intro z hz
  have := hj z hz
  rw [hj0, Int.cast_zero, zero_mul, add_zero] at this
  have h1 : ΘF (z, z) - ΘL (φ z, φ z) = v z := this
  linarith

end IGBlueprint.Lib.N40_4Fin
