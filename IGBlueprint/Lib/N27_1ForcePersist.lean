import IGBlueprint.Lib.N27_1AngleBase
import IGBlueprint.Lib.N20_2Flow
import IGBlueprint.Lib.N21_3InteriorDerivative
import IGBlueprint.S23

/-! Node 27.1 (board draft, igc-c2): **the force point stays at the base while the separator is
interior.**

`AngleBase` reduces angle nondegeneracy to `ForceAtBase`. Here `ForceAtBase` is propagated along a
step on which `X` stays in `(0, 2π)`, using two Lib results:

* `N21_3.hasDerivAt_force_of_interior`: for an admissible ray, `V = U + X` is differentiable with
  `V' = cot (X / 2)` wherever `X` is interior. This is deterministic, from coherence;
* `N20_2.radialInv_cis_of_flow`: the inverse radial map carries back any boundary angle solving
  `Θ' = −cot ((W − Θ) / 2)` that never meets the driver `W`.

In the inward chart at `s` the separator angle is `Θ τ = (w s + U s) − V (s + τ)`. Then
`W − Θ = X (s + τ)` and `Θ' = −cot (X / 2)`, which is exactly the flow. The endpoints are `v s`
and `v (s + T)` up to `2π`-periods. So `(inward s).inv T (cis v(s+T)) = cis (v s)`, and
`AngleBase.forceAtBase_step` applies.

What remains of `ForceAtBase` along a fresh ray is therefore only its start (the limit at `−∞`)
and the barrier: `X` cannot reach `{0, 2π}` while the force point is at the base and the tip is
away from `0`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

namespace ForcePersist

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  simp only [cis]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem cis_sub (a b : ℝ) : cis (a - b) = cis a / cis b := by
  simp only [cis]
  rw [← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem cis_sub_fracTurn (x : ℝ) : cis (x - fracTurn x) = 1 := by
  rw [cis_sub, N20_0.cis_fracTurn_view]
  exact div_self (Complex.exp_ne_zero _)

/-- **ForceAtBase persists along a step on which the separator stays interior.** -/
theorem forceAtBase_persist {e : PlaneRay} (he : e.admissible) (hU : Continuous e.U) {s : ℝ}
    {T : NNReal} (hstep : e.step s T) (hX : ∀ u ∈ Icc s (s + T), e.X u ∈ Ioo 0 fullTurn)
    (hb : AngleBase.ForceAtBase e s) : AngleBase.ForceAtBase e (s + T) := by
  set W : Angle := (e.inward s).W with hWdef
  have hW : ∀ u : ℝ, 0 ≤ u → W u.toNNReal = e.w s - (e.U (s + u) - e.U s) := by
    intro u hu
    show e.w s - (e.U (s + (u.toNNReal : ℝ)) - e.U s) = _
    rw [Real.coe_toNNReal u hu]
  set Θ : ℝ → ℝ := fun τ => (e.w s + e.U s) - e.V (s + τ) with hΘ
  have hdiff : ∀ u ∈ Icc (0 : ℝ) T, W u.toNNReal - Θ u = e.X (s + u) := by
    intro u hu
    rw [hW u hu.1]
    simp only [hΘ, PlaneRay.V]
    ring
  have hXu : ∀ u ∈ Icc (0 : ℝ) T, e.X (s + u) ∈ Ioo 0 fullTurn := fun u hu =>
    hX (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hΘd : ∀ u ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt Θ (-Real.cot ((W u.toNNReal - Θ u) / 2)) (Icc 0 T) u := by
    intro u hu
    rw [hdiff u hu]
    have h1 := N21_3.hasDerivAt_force_of_interior he (hXu u hu)
    have h2 := (h1.comp_const_add s u).const_sub (e.w s + e.U s)
    exact h2.hasDerivWithinAt
  have hsin : ∀ u ∈ Icc (0 : ℝ) T, Real.sin ((Θ u - W u.toNNReal) / 2) ≠ 0 := by
    intro u hu
    have h := hdiff u hu
    have hx' : e.X (s + u) ∈ Ioo 0 (2 * π) := hXu u hu
    rw [show Θ u - W u.toNNReal = -(e.X (s + u)) by linarith, neg_div, Real.sin_neg,
      neg_ne_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx'.1]) (by linarith [hx'.2])).ne'
  have hWc : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)) := by
    have hc : Continuous (fun r : ℝ => W r.toNNReal) := by
      show Continuous fun r : ℝ => e.w s - (e.U (s + (r.toNNReal : ℝ)) - e.U s)
      exact continuous_const.sub ((hU.comp (continuous_const.add
        (NNReal.continuous_coe.comp continuous_real_toNNReal))).sub continuous_const)
    exact hc.continuousOn
  have hF : ContinuousOn (radialInv W T) (closure D) := hstep.1.1
  have hflow := N20_2.radialInv_cis_of_flow hWc hF hΘd hsin
  have h0 : cis (Θ 0) = cis (e.v s) := by
    congr 1
    simp only [hΘ, PlaneRay.V, PlaneRay.v, add_zero]
    ring
  have hTT : cis (Θ T) = cis (e.v (s + T)) := by
    have hq : Θ T = e.v (s + T) + (e.U s - fracTurn (e.U s)) -
        (e.U (s + T) - fracTurn (e.U (s + T))) := by
      simp only [hΘ, PlaneRay.V, PlaneRay.v, PlaneRay.w]
      ring
    rw [hq, cis_sub, cis_add, cis_sub_fracTurn, cis_sub_fracTurn, mul_one, div_one]
  have htr : (e.inward s).inv T (cis (e.v (s + T))) = cis (e.v s) := by
    rw [← hTT, ← h0]
    exact hflow
  exact AngleBase.forceAtBase_step hstep htr hb

/-- The `η ≠ 0` input of `AngleBase` comes from the 23.1 premise: `ordinaryTo T` gives it at every
time up to `T`. -/
theorem eta_ne_zero_of_ordinary {e : PlaneRay} {T s : ℝ} (h : e.ordinaryTo T) (hs : s ≤ T) :
    e.η s ≠ 0 :=
  (h.2.2 s hs).1

/-- **Angle nondegeneracy from the base and 23.1.** -/
theorem angle_interior_of_ordinary {e : PlaneRay} {T s : ℝ} (hat : e.atTip s)
    (hX : e.X s ∈ Icc 0 fullTurn) (hbase : AngleBase.ForceAtBase e s) (hord : e.ordinaryTo T)
    (hs : s ≤ T) : e.X s ∈ Ioo 0 (2 * π) :=
  AngleBase.angle_interior_of_base hat hX hbase (eta_ne_zero_of_ordinary hord hs)

end ForcePersist

end IGBlueprint.Lib.N27_1
