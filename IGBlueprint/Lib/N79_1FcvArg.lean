import IGBlueprint.Lib.N79_1EdgeReflect
import IGBlueprint.Lib.N67_1FinTrn
import IGBlueprint.Lib.N29_8FinHyd
import IGBlueprint.Lib.N72_8FinTtcRef

/-!
# `HeightStep` of 79.1, part 2: the argument of the derivative at the real line

`Near G`: `G` is a conformal map of the half plane into itself which is a translation at the top. If `G` has real limits at the real points near `θ`, then these limits
are continuous and strictly increasing (`real_side`), and the argument of `G'` which is small at the top goes to `0` at `θ` (`arg_zero`), not to another multiple of `2π`:
the secants of `G` on the vertical line of `θ` stay in the right half plane.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real ComplexOrder

namespace IGBlueprint.Lib.N79_1Fcv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin
open QuantumZipper.CA (schwarzReflect)

/-- A conformal map of the half plane into itself, a translation at the top. -/
structure Near (G : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G H
  inj : InjOn G H
  maps : MapsTo G H H
  far : ∃ c : ℂ, ∀ ε > 0, ∃ R > 0, ∀ z : ℂ, R ≤ z.im → ‖G z - z - c‖ ≤ ε

variable {G : ℂ → ℂ}

theorem Near.ds_high (h : Near G) : ∃ R > 0, ∀ u v : ℂ, R ≤ u.im → R ≤ v.im → ‖dslope G u v - 1‖ ≤ 1 / 2 := by
  obtain ⟨c, hc⟩ := h.far
  obtain ⟨R, hR0, hR⟩ := hc (1 / 2) (by norm_num)
  set g : ℂ → ℂ := fun y => G y - y - c with hgd
  have hd : ∀ y : ℂ, 0 < y.im → HasDerivAt g (deriv G y - 1) y := fun y hy =>
    (((h.diff.differentiableAt (H_open.mem_nhds hy)).hasDerivAt).sub (hasDerivAt_id y)).sub_const c
  have hder : ∀ y : ℂ, R + 1 ≤ y.im → ‖deriv g y‖ ≤ 1 / 2 := by
    intro y hy
    have hb : ∀ w ∈ closedBall y 1, R ≤ w.im := fun w hw => by
      have h1 := (Complex.abs_im_le_norm (w - y)).trans (by simpa [dist_eq_norm] using hw)
      rw [Complex.sub_im] at h1
      linarith [(abs_le.1 h1).1]
    have h2 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := y) (R := 1) (C := 1 / 2) (f := g)
      one_pos ⟨fun w hw => (hd w (by linarith [hb w (ball_subset_closedBall hw)])).differentiableAt.differentiableWithinAt, by
        rw [closure_ball _ one_ne_zero]
        exact fun w hw => (hd w (by linarith [hb w hw])).continuousAt.continuousWithinAt⟩
      (fun w hw => hR w (hb w (sphere_subset_closedBall hw)))
    simpa using h2
  refine ⟨R + 1, by linarith, fun u v hu hv => ?_⟩
  have hcv : Convex ℝ {y : ℂ | R + 1 ≤ y.im} := convex_halfSpace_im_ge _
  have hpos : ∀ y : ℂ, R + 1 ≤ y.im → 0 < y.im := fun y hy => by linarith
  by_cases huv : v = u
  · rw [huv, dslope_same, ← (hd u (hpos u hu)).deriv]
    exact hder u hu
  · have h1 := hcv.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (f := g) (C := 1 / 2)
      (fun y hy => (hd y (hpos y hy)).differentiableAt) hder hu hv
    have hne : v - u ≠ 0 := sub_ne_zero.2 huv
    rw [dslope_of_ne _ huv, slope_def_field]
    have h2 : (G v - G u) / (v - u) - 1 = (g v - g u) / (v - u) := by
      simp only [hgd]; field_simp; ring
    rw [h2, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
    exact h1

/-- **The reflected map.** -/
theorem Near.real_side (h : Near G) {θ R : ℝ} (hR : 0 < R) {y : ℝ → ℝ}
    (hy : ∀ x ∈ Ioo (θ - R) (θ + R), Tendsto G (𝓝[H] (x : ℂ)) (𝓝 (y x : ℂ))) :
    ∃ K : ℂ → ℂ, DifferentiableOn ℂ K (ball (θ : ℂ) R) ∧ (∀ x : ℝ, (x : ℂ) ∈ ball (θ : ℂ) R → (K x).im = 0 ∧ 0 < deriv K x) ∧
      EqOn K G (H ∩ ball (θ : ℂ) R) ∧ ∀ x ∈ Ioo (θ - R) (θ + R), K x = y x := by
  set Φ : ℂ → ℂ := fun w => -I * G (I * w) with hΦ
  have hstr : ∀ w ∈ re ⁻¹' Ioo 0 R, I * w ∈ H := fun w hw => by
    show 0 < (I * w).im
    have : 0 < w.re := hw.1
    simpa using this
  have hlim : ∀ x ∈ Ioo (θ - R) (θ + R), Tendsto Φ (𝓝[re ⁻¹' Ioo 0 R] (((-x : ℝ) : ℂ) * I)) (𝓝 (((-y x : ℝ) : ℂ) * I)) := fun x hx => by
    have h1 : Tendsto (fun w : ℂ => I * w) (𝓝[re ⁻¹' Ioo 0 R] (((-x : ℝ) : ℂ) * I)) (𝓝[H] (x : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hstr⟩
      have h2 := (continuous_const_mul I).tendsto (((-x : ℝ) : ℂ) * I)
      have e : I * (((-x : ℝ) : ℂ) * I) = x := by push_cast; linear_combination (-(x : ℂ)) * Complex.I_mul_I
      rw [e] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h3 := ((hy x hx).comp h1).const_mul (-I)
    have e : -I * (y x : ℂ) = ((-y x : ℝ) : ℂ) * I := by push_cast; ring
    rwa [e] at h3
  have hmem : ∀ x : ℝ, |x - (-θ)| < R → -x ∈ Ioo (θ - R) (θ + R) := fun x hx => by
    rw [abs_lt] at hx; constructor <;> linarith [hx.1, hx.2]
  obtain ⟨φ, hφ, h1, h2⟩ := N79_1EdgeReflect.edge_reflect (Φ := Φ) (m := R) (y0 := -θ) (r := R) le_rfl
    ((h.diff.comp ((differentiable_id.const_mul I).differentiableOn) hstr).const_mul (-I))
    (fun a ha b hb hab => by
      have h3 := mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) hab
      exact mul_left_cancel₀ I_ne_zero (h.inj (hstr a ha.1) (hstr b hb.1) h3))
    (fun w hw => by
      have h3 : 0 < (G (I * w)).im := h.maps (hstr w hw.1)
      simpa [hΦ] using h3)
    (fun x hx => ⟨-y (-x), by have := hlim _ (hmem x hx); rwa [neg_neg] at this⟩)
  rw [neg_neg] at hφ h1
  refine ⟨schwarzReflect φ, hφ.differentiableOn_schwarzReflect, fun x hx => ⟨(hφ.im_schwarzReflect hx).2.1 (Complex.ofReal_im x),
    Complex.lt_def.2 ⟨(hφ.deriv_schwarzReflect_pos hx).2, (hφ.deriv_schwarzReflect_pos hx).1.symm⟩⟩, fun z hz => ?_, fun x hx => ?_⟩
  · rw [N72_8Fin.Ttc.ref_up (show 0 ≤ z.im from le_of_lt hz.1), h1 z hz]
    simp only [hΦ]
    rw [show I * (-I * z) = z by linear_combination (-z) * Complex.I_mul_I]
    linear_combination (-G z) * Complex.I_mul_I
  · rw [N72_8Fin.Ttc.ref_up (Complex.ofReal_im x).ge]
    have h3 := h2 (-x) (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) (-y x) (by have := hlim x hx; exact this)
    rwa [neg_neg, neg_neg] at h3

/-- **The limits at the real points are continuous and increase.** -/
theorem real_mono {K : ℂ → ℂ} {θ R : ℝ} {y : ℝ → ℝ} (hK : DifferentiableOn ℂ K (ball (θ : ℂ) R))
    (hr : ∀ x : ℝ, (x : ℂ) ∈ ball (θ : ℂ) R → (K x).im = 0 ∧ 0 < deriv K x) (hy : ∀ x ∈ Ioo (θ - R) (θ + R), K x = y x) :
    ContinuousOn y (Ioo (θ - R) (θ + R)) ∧ StrictMonoOn y (Ioo (θ - R) (θ + R)) := by
  have hm : ∀ x ∈ Ioo (θ - R) (θ + R), (x : ℂ) ∈ ball (θ : ℂ) R := fun x hx => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hd : ∀ x ∈ Ioo (θ - R) (θ + R), HasDerivAt y (deriv K x).re x := fun x hx => by
    have h1 := ((hK.differentiableAt (isOpen_ball.mem_nhds (hm x hx))).hasDerivAt).real_of_complex
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    rw [hy u hu, Complex.ofReal_re]
  have hc : ContinuousOn y (Ioo (θ - R) (θ + R)) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  refine ⟨hc, strictMonoOn_of_deriv_pos (convex_Ioo _ _) hc fun x hx => ?_⟩
  rw [interior_Ioo] at hx
  rw [(hd x hx).deriv]
  exact (Complex.lt_def.1 (hr x (hm x hx)).2).1

/-- A continuous argument of a function in the right half plane. -/
theorem near_pos {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {x : X → ℝ} (hx : ContinuousOn x S) {z : X → ℂ}
    (hz : ContinuousOn z S) (h1 : ∀ u ∈ S, ArgOf (x u) (z u)) (hre : ∀ u ∈ S, 0 < (z u).re) :
    ∃ j : ℤ, ∀ u ∈ S, |x u - j * (2 * π)| < π / 2 := by
  obtain ⟨j, hj⟩ := arg_const hS hx (y := fun u => (z u).arg)
    (fun u hu => (Complex.continuousAt_arg (Or.inl (hre u hu))).tendsto.comp (hz u hu)) h1
    (fun u hu => N59_2Fin.argOf_principal fun h => by have := hre u hu; rw [h] at this; simp at this)
  refine ⟨j, fun u hu => ?_⟩
  rw [hj u hu, add_sub_cancel_right]
  exact Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hre u hu))

theorem int_eq {i j : ℤ} {x y : ℝ} (h1 : |x - i * (2 * π)| < π / 2) (h2 : |y - j * (2 * π)| < π / 2) (h : |x - y| ≤ π) : i = j := by
  have hp := Real.pi_pos
  rw [abs_lt] at h1 h2
  rw [abs_le] at h
  have a1 : (i : ℝ) - j < 1 := by by_contra hn; nlinarith [not_lt.1 hn, h1.1, h2.2, h.2]
  have a2 : (j : ℝ) - i < 1 := by by_contra hn; nlinarith [not_lt.1 hn, h1.2, h2.1, h.1]
  have b1 : i - j < 1 := by exact_mod_cast a1
  have b2 : j - i < 1 := by exact_mod_cast a2
  omega

end IGBlueprint.Lib.N79_1Fcv
