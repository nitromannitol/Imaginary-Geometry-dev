import MoT.S07HB
import MoT.S07HDef
import MoT.S07G

/-!
# S07H, file N: `revFlow` is the solution of the reverse radial equation

`revFlow_eq`: the flow of the ray between the reverse times `t₀` and `t₀ + s` is `fl u s`, for every `u` with `e^{iu} = U`.
`revFlow_ode`, `revFlow_unique`: the equation and its uniqueness, for a ray with a continuous driver.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped NNReal Real

namespace MoT.S07H

/-- The inverse radial map depends on the driving point only, up to the time in question. -/
theorem radialInv_congr {W W' : Angle} {t : ℝ≥0} (h : ∀ q ≤ t, cis (W q) = cis (W' q)) : radialInv W t = radialInv W' t := by
  have e (z : ℂ) : DiskSol W t z = DiskSol W' t z := by
    funext y
    unfold DiskSol
    refine propext (and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun u hu => ?_)
    rw [S07G.cis_neg', S07G.cis_neg', h _ (Real.toNNReal_le_iff_le_coe.2 hu.2)]
  funext v
  unfold radialInv radialDomain radialMap
  simp only [e]

theorem fl_congr {u u' : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (h : ∀ r, 0 ≤ r → r ≤ s → cis (u r) = cis (u' r)) : fl u s = fl u' s := by
  funext z
  unfold fl
  rw [radialInv_congr fun q hq => h _ (sub_nonneg.2 ((Real.le_toNNReal_iff_coe_le hs).1 hq)) (sub_le_self _ q.coe_nonneg)]

theorem cis_inward (a : PlaneRay) (t : ℝ) (q : ℝ≥0) : cis ((a.inward (-t)).W q) = Anc7.rayTip a (t - q) := by
  show cis (a.w (-t) - (a.U (-t + q) - a.U (-t))) = cis (a.w (-(t - q)))
  rw [sub_eq_add_neg, ← Lib.cis_mul_cis, S07G.cis_w, S07G.cis_w, Lib.cis_mul_cis]
  congr 1; rw [show -(t - (q : ℝ)) = -t + q by ring]; ring

theorem revFlow_eq (a : PlaneRay) (t₀ : ℝ) {u : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ r, 0 ≤ r → r ≤ s → cis (u r) = Anc7.rayTip a (t₀ + r)) : revFlow a t₀ (t₀ + s) = fl u s := by
  funext z
  unfold revFlow fl
  rw [add_sub_cancel_left]
  refine congrFun (radialInv_congr fun q hq => ?_) z
  rw [cis_inward, h _ (sub_nonneg.2 ((Real.le_toNNReal_iff_coe_le hs).1 hq)) (sub_le_self _ q.coe_nonneg)]
  congr 1; ring

/-- The driving angle from the reverse time `t₀` on. -/
def tipFrom (a : PlaneRay) (t₀ r : ℝ) : ℝ := S07G.tipAngle a (t₀ + r)

theorem continuous_tipFrom {a : PlaneRay} (ha : Continuous a.U) (t₀ : ℝ) : Continuous (tipFrom a t₀) := by
  unfold tipFrom S07G.tipAngle; fun_prop

theorem revFlow_tip (a : PlaneRay) {t₀ t : ℝ} (ht : t₀ ≤ t) : revFlow a t₀ t = fl (tipFrom a t₀) (t - t₀) := by
  have := revFlow_eq a t₀ (u := tipFrom a t₀) (sub_nonneg.2 ht) fun r _ _ => S07G.cis_tip a _
  rwa [add_sub_cancel] at this

theorem revFlow_self {a : PlaneRay} (ha : Continuous a.U) (t₀ : ℝ) {z : ℂ} (hz : z ∈ D) : revFlow a t₀ t₀ z = z := by
  rw [revFlow_tip a le_rfl, sub_self, fl_zero (continuous_tipFrom ha t₀) hz]

theorem conf_revFlow {a : PlaneRay} (ha : Continuous a.U) {t₀ t : ℝ} (ht : t₀ ≤ t) : Conf (revFlow a t₀ t) dWin dWin := by
  rw [revFlow_tip a ht]; exact conf_fl (continuous_tipFrom ha t₀) (sub_nonneg.2 ht)

/-- **The reverse radial equation** `∂_t g = -g 𝒫(g/U_t)`. -/
theorem revFlow_ode {a : PlaneRay} (ha : Continuous a.U) {t₀ t : ℝ} (ht : t₀ ≤ t) {z : ℂ} (hz : z ∈ D) :
    revFlow a t₀ t z ∈ D ∧ HasDerivWithinAt (fun t => revFlow a t₀ t z)
      (-(revFlow a t₀ t z * radQ (revFlow a t₀ t z / Anc7.rayTip a t))) (Ici t₀) t := by
  have hu := continuous_tipFrom ha t₀
  have h := fl_deriv hu hz (sub_nonneg.2 ht)
  have h1 : HasDerivWithinAt (fun t => t - t₀) 1 (Ici t₀) t := ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
  have h2 := h.scomp t h1 fun s hs => sub_nonneg.2 (mem_Ici.1 hs)
  have e : xr (tipFrom a t₀) (t - t₀) z = revFlow a t₀ t z / Anc7.rayTip a t := by
    rw [revFlow_tip a ht, xr, S07G.cis_neg', tipFrom, add_sub_cancel, S07G.cis_tip, div_eq_mul_inv]
  refine ⟨by rw [revFlow_tip a ht]; exact (fl_mem hu hz _).1, ?_⟩
  rw [← e, revFlow_tip a ht]
  refine (h2.congr_deriv (one_smul ℝ _)).congr (fun s hs => ?_) ?_
  · rw [revFlow_tip a hs]; rfl
  · rw [revFlow_tip a ht]; rfl

/-- **Uniqueness**: a solution in the disk with `y_{t₀} = z` is the reverse flow. -/
theorem revFlow_unique {a : PlaneRay} (ha : Continuous a.U) {t₀ T : ℝ} (hT : t₀ ≤ T) {z : ℂ} {y : ℝ → ℂ} (h0 : y t₀ = z)
    (hy : ∀ t ∈ Icc t₀ T, y t ∈ D ∧ HasDerivWithinAt y (-(y t * radQ (y t / Anc7.rayTip a t))) (Icc t₀ T) t) :
    y T = revFlow a t₀ T z := by
  have hz : z ∈ D := h0 ▸ (hy t₀ ⟨le_rfl, hT⟩).1
  have hu := continuous_tipFrom ha t₀
  have hL : 0 ≤ T - t₀ := sub_nonneg.2 hT
  have hW : ContinuousOn (fun r : ℝ => (fun q : ℝ≥0 => tipFrom a t₀ (T - t₀ - q)) r.toNNReal)
      (Icc 0 (((T - t₀).toNNReal : ℝ≥0) : ℝ)) := by
    have : Continuous fun r : ℝ => tipFrom a t₀ (T - t₀ - (r.toNNReal : ℝ)) := by fun_prop
    exact this.continuousOn
  have hsol : SolOn (fun q : ℝ≥0 => tipFrom a t₀ (T - t₀ - q)) 0 (((T - t₀).toNNReal : ℝ≥0) : ℝ) fun q => y (T - q) := by
    rw [Real.coe_toNNReal _ hL]
    intro r hr
    have hm : MapsTo (fun q : ℝ => T - q) (Icc 0 (T - t₀)) (Icc t₀ T) := fun q hq => ⟨by linarith [hq.2], by linarith [hq.1]⟩
    refine ⟨(hy _ (hm hr)).1, ?_⟩
    have h1 : HasDerivWithinAt (fun q : ℝ => T - q) (-1) (Icc 0 (T - t₀)) r := ((hasDerivAt_id r).const_sub _).hasDerivWithinAt
    refine ((hy _ (hm hr)).2.scomp r h1 hm).congr_deriv ?_
    show _ = y (T - r) * radQ (y (T - r) * cis (-(tipFrom a t₀ (T - t₀ - (r.toNNReal : ℝ)))))
    rw [Real.coe_toNNReal _ hr.1, S07G.cis_neg', tipFrom, S07G.cis_tip, show t₀ + (T - t₀ - r) = T - r by ring, neg_smul, one_smul,
      neg_neg, div_eq_mul_inv]
  have := radialInv_eq_of_solOn hW hz hsol (by rw [Real.coe_toNNReal _ hL]; simpa using h0)
  rw [revFlow_tip a hT, fl, this, sub_zero]

end MoT.S07H
