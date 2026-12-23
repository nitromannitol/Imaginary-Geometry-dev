import IGBlueprint.Lib.N35_3FinRebDrv
import IGBlueprint.Lib.N4_1TransportForce
import IGBlueprint.Lib.ChartChord

/-!
# Node 35.3: the marks of the branch to the second target

`driver_eq`: the drivers correspond under the lift of the moving automorphism.
`mark_eq`: the same for every mark, also after it has been swallowed.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N35_3

open IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

namespace Reb

/-- A continuous real function on an interval with constant `cis` is constant. -/
theorem const_of_cis {S : Set ℝ} (hS : IsPreconnected S) {d : ℝ → ℝ} (hd : ContinuousOn d S)
    (h : ∀ u ∈ S, cis (d u) = 1) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : d x = d y := by
  have hpi : (2 * π) ≠ 0 := by positivity
  have hT : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    ⟨(Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph).symm.isEmbedding.discreteTopology⟩
  have h1 := hS.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ)) hT (f := fun u => d u / (2 * π))
    (hd.div_const _) (fun u hu => by
      have h2 := h u hu
      unfold cis at h2
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h2
      refine ⟨n, ?_⟩
      have h3 : (d u : ℂ) = ((n * (2*π) : ℝ) : ℂ) := by
        have := Complex.I_ne_zero
        push_cast
        refine mul_right_cancel₀ this ?_
        rw [hn]
        ring
      have h4 := Complex.ofReal_injective h3
      show (n : ℝ) = d u / (2*π)
      rw [h4, mul_div_cancel_right₀ _ hpi]) hx hy
  exact (div_left_inj' hpi).1 h1

/-- The angle of the lift in terms of the position of the second target. -/
theorem lift_pos (W : Angle) (a : ℂ) (θ u x : ℝ) :
    lift35 (ang W a θ u) (cen W a θ u) x = x - ang W a θ u - 2*(1 - star (pos W a u) * cis x).arg := by
  unfold lift35
  congr 4
  rw [cen, star_mul, cstar, cneg, inv_inv, mul_assoc, ← cadd]
  congr 2
  ring

theorem contOn_lift {W : Angle} {a : ℂ} {p : ℝ≥0} (hW : Continuous W) (ha : a ∈ radialDomain W p) (θ : ℝ)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 (p:ℝ))) :
    ContinuousOn (fun u => lift35 (ang W a θ u) (cen W a θ u) (f u)) (Icc 0 (p:ℝ)) := by
  simp only [lift_pos]
  refine (hf.sub (contOn_ang hW ha θ)).sub (continuousOn_const.mul fun u hu => ?_)
  refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt
    (continuousWithinAt_const.sub ((continuous_star.continuousAt.comp_continuousWithinAt (contOn_pos ha u hu)).mul
      (ccont.continuousAt.comp_continuousWithinAt (hf u hu))))
  exact sub_slit (pos_mem ha hu.2) (IGBlueprint.Lib.norm_cis _).le

theorem Chain.driver_eq {W W' : Angle} {a : ℂ} {θ : ℝ} {p : ℝ≥0} (h : Chain W W' a θ p) :
    ∀ u ∈ Icc 0 (p:ℝ), W' (clk W a u).toNNReal = lift35 (ang W a θ u) (cen W a θ u) (W u.toNNReal) := by
  have hz : W' (clk W a 0).toNNReal = lift35 (ang W a θ 0) (cen W a θ 0) (W (0:ℝ).toNNReal) := by
    rw [clk_zero h.ha, Real.toNNReal_zero, ang_zero, cen, ang_zero, pos_zero h.ha]
    exact h.zero
  have hcl : ContinuousOn (fun u => W' (clk W a u).toNNReal) (Icc 0 (p:ℝ)) :=
    (h.cW'.comp continuous_real_toNNReal).comp_continuousOn (contOn_clk h.cW h.ha)
  have hli := contOn_lift h.cW h.ha θ (wc h.cW p)
  have hd := hcl.sub hli
  rcases eq_or_lt_of_le p.2 with h0 | h0
  · intro u hu
    have h1 : u = 0 := le_antisymm (hu.2.trans h0.symm.le) hu.1
    rw [h1]
    exact hz
  have hcis : EqOn (fun u => cis (W' (clk W a u).toNNReal))
      (fun u => cis (lift35 (ang W a θ u) (cen W a θ u) (W u.toNNReal))) (Icc 0 (p:ℝ)) := by
    refine EqOn.of_subset_closure (s := Ioo 0 (p:ℝ)) (fun u hu => h.cis_driver hu)
      (ccont.comp_continuousOn hcl) (ccont.comp_continuousOn hli) Ioo_subset_Icc_self ?_
    exact (closure_Ioo (show (0:ℝ) ≠ p from h0.ne)).ge
  intro u hu
  have h1 := const_of_cis isPreconnected_Icc hd (fun x hx => by
    show cis (W' (clk W a x).toNNReal - lift35 (ang W a θ x) (cen W a θ x) (W x.toNNReal)) = 1
    have h2 : cis (W' (clk W a x).toNNReal) = cis (lift35 (ang W a θ x) (cen W a θ x) (W x.toNNReal)) := hcis hx
    rw [sub_eq_add_neg, cadd, cneg, h2, mul_inv_cancel₀ (cne _)]) hu (left_mem_Icc.2 p.2)
  have h2 : W' (clk W a u).toNNReal - lift35 (ang W a θ u) (cen W a θ u) (W u.toNNReal) =
      W' (clk W a 0).toNNReal - lift35 (ang W a θ 0) (cen W a θ 0) (W (0:ℝ).toNNReal) := h1
  linarith

/-! ### Uniqueness of a mark -/

/-- Two gaps with one driver and one start agree. -/
theorem gap_unique {G g : ℝ → ℝ} {S : ℝ} (hS : 0 ≤ S)
    (hi : IntervalIntegrable (fun s => Real.cot (G s/2)) volume 0 S)
    (hi' : IntervalIntegrable (fun s => Real.cot (g s/2)) volume 0 S)
    (he : ∀ᵐ s : ℝ, s ∈ Icc 0 S → G s ∈ Ioo 0 (2*π)) (he' : ∀ᵐ s : ℝ, s ∈ Icc 0 S → g s ∈ Ioo 0 (2*π))
    (hD : ∀ s ∈ Icc 0 S, G s - g s = (∫ v in (0:ℝ)..s, Real.cot (G v/2)) - ∫ v in (0:ℝ)..s, Real.cot (g v/2)) :
    ∀ s ∈ Icc 0 S, G s = g s := by
  have h0 : (0:ℝ) ∈ uIcc 0 S := left_mem_uIcc
  set x : ℝ → ℝ := fun s => (∫ v in (0:ℝ)..s, Real.cot (G v/2)) - ∫ v in (0:ℝ)..s, Real.cot (g v/2) with hx
  have hA : AbsolutelyContinuousOnInterval x 0 S :=
    (hi.absolutelyContinuousOnInterval_intervalIntegral h0).sub
      (hi'.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hE := hA.mul hA
  have hd : ∀ᵐ t : ℝ, t ∈ Ioo 0 S → HasDerivAt (x * x)
      (2*(x t * (Real.cot (G t/2) - Real.cot (g t/2)))) t := by
    filter_upwards [hi.ae_hasDerivAt_integral, hi'.ae_hasDerivAt_integral] with t h1 h2 ht
    have htu : t ∈ uIcc 0 S := by rw [uIcc_of_le hS]; exact Ioo_subset_Icc_self ht
    have h3 := (h1 htu 0 h0).sub (h2 htu 0 h0)
    refine (h3.mul h3).congr_deriv ?_
    simp only [hx, Pi.sub_apply]
    ring
  obtain ⟨-, hint⟩ := N4_1.integrate_real_velocity hS hE hd
  intro s hs
  have h1 := hint s hs
  have hx0 : x 0 = 0 := by simp [hx]
  have h2 : ∫ u in (0:ℝ)..s, 2*(x u * (Real.cot (G u/2) - Real.cot (g u/2))) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hs.1]
    refine integral_nonpos_of_ae ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    filter_upwards [he, he'] with u h3 h4 hu
    have hu' : u ∈ Icc 0 S := ⟨hu.1.le, hu.2.trans hs.2⟩
    have h5 := GapContraction.cot_half_monotone (h3 hu') (h4 hu')
    have h6 : x u = G u - g u := (hD u hu').symm
    rw [h6]
    show 2*((G u - g u) * (Real.cot (G u/2) - Real.cot (g u/2))) ≤ 0
    nlinarith [sq_nonneg (G u - g u)]
  have h3 : x s * x s ≤ 0 := by
    have : (x * x) s = x s * x s := rfl
    rw [← this, h1, Pi.mul_apply, hx0]
    linarith
  have h4 : x s = 0 := by nlinarith [mul_self_nonneg (x s), mul_self_eq_zero.1 (le_antisymm h3 (mul_self_nonneg _))]
  have h5 := hD s hs
  have h6 : G s - g s = x s := h5
  linarith

end Reb

end IGBlueprint.Lib.N35_3
