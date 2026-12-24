import IGBlueprint.Lib.P6bCircle
import IGBlueprint.Lib.P6cCross

/-!
P7 in a proper window, the lemma on sets alone: if no component of the sphere complement is a point of the plane,
and infinity lies in a component with more than one point or the complement is not thin at infinity, then connected
compact sets through one point which leave every compact part of the window have divergent capacity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.PrintedIV
open IGBlueprint IGBlueprint.Lib

/-- No one-point component of the sphere complement in the plane (no punctures). -/
def thickInPlane (U : Window) : Prop :=
  ∀ p : ℂ, p ∉ points U → (connectedComponentIn (onSphere U)ᶜ (pt p)).Nontrivial

/-- If the component through infinity has more than one point, connected sets from a fixed point which reach far
have large capacity. -/
theorem cost_far {U : Window} (hi : p6cThickAtInfinity U) {x : ℂ} (M : ℝ) :
    ∃ R : ℝ, ∀ K : Set ℂ, IsCompact K → K ⊆ points U → IsPreconnected K → x ∈ K →
      (∃ v ∈ K, R < ‖v‖) → M ≤ capacity U K := by
  have hcont : Continuous pt := OnePoint.continuous_coe
  have hinj : Function.Injective pt := OnePoint.coe_injective
  set A := connectedComponentIn (onSphere U)ᶜ pole with hAdef
  have hpC : pole ∈ (onSphere U)ᶜ := by
    rintro ⟨v, -, hv⟩
    exact OnePoint.coe_ne_infty v hv
  have hpA : pole ∈ A := mem_connectedComponentIn hpC
  have hAc : IsPreconnected A := isPreconnected_connectedComponentIn
  have hAsub : A ⊆ (onSphere U)ᶜ := connectedComponentIn_subset _ _
  obtain ⟨q, hqA, hqp⟩ := (hi A ⟨pole, hpC, rfl⟩ hpA).exists_ne pole
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, pt z = q := OnePoint.ne_infty_iff_exists.1 hqp
  have hE1 : 1 < Real.exp (max M 0 * (2 * Real.pi)^2 + 1) :=
    Real.one_lt_exp_iff.2 (by positivity)
  set E := Real.exp (max M 0 * (2 * Real.pi)^2 + 1) with hE
  have hE0 : 0 < E := zero_lt_one.trans hE1
  have hlog : M ≤ Real.log E / (2 * Real.pi)^2 := by
    rw [hE, Real.log_exp, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (le_max_left M 0) (sq_nonneg (2 * Real.pi))
    linarith
  set b := dist x z + 1 with hb
  have hb0 : 0 < b := by positivity
  have hbE : b < b * E := lt_mul_of_one_lt_right hb0 hE1
  refine ⟨‖z‖ + b * E, fun K hKc hKU hKp hxK ⟨v, hvK, hv⟩ => ?_⟩
  have hvz : b * E < dist v z := by
    have := norm_sub_norm_le v z
    rw [dist_eq_norm]
    linarith
  have h0 : ∀ r ∈ Ioo b (b * E), ∃ w ∈ Metric.sphere z r, w ∉ points U := by
    intro r hr
    have hp : pole ∉ pt '' Metric.closedBall z r := fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
    obtain ⟨w, hw, hwA⟩ := N26_3.sphere_cross hAc (z := z) (r := r)
      ⟨pt z, hqA, z, Metric.mem_ball_self (hb0.trans hr.1), rfl⟩ ⟨pole, hpA, hp⟩
    exact ⟨w, hw, fun h => hAsub hwA ⟨w, h, rfl⟩⟩
  have h1 : ∀ r ∈ Ioo b (b * E), ∃ w ∈ Metric.sphere z r, w ∈ K := by
    intro r hr
    have hxb : x ∈ Metric.ball z r := by
      rw [Metric.mem_ball]
      linarith [hr.1]
    have hvb : pt v ∉ pt '' Metric.closedBall z r := by
      rintro ⟨w, hw, hwv⟩
      rw [hinj hwv, Metric.mem_closedBall] at hw
      linarith [hr.2]
    obtain ⟨w, hw, v', hv', hvw⟩ := N26_3.sphere_cross (hKp.image pt hcont.continuousOn)
      (z := z) (r := r) ⟨pt x, ⟨x, hxK, rfl⟩, x, hxb, rfl⟩ ⟨pt v, ⟨v, hvK, rfl⟩, hvb⟩
    exact ⟨w, hw, hinj hvw ▸ hv'⟩
  have h := N26_3.ring_capacity hKc hKU hb0 hbE h0 h1
  rw [show b * E / b = E by field_simp] at h
  exact hlog.trans h

/-- The lemma on sets alone: connected compact sets through one point which leave every compact subset of `U` have
divergent capacity. -/
theorem capacity_of_no_punctures {U : Window} (hP : thickInPlane U) (hI : p6cThickAtInfinity U ∨ notThinAtInfinity U)
    {x : ℂ} (hx : x ∈ points U) {K : ℕ → Set ℂ}
    (hK : ∀ n, IsCompact (K n) ∧ K n ⊆ points U ∧ IsPreconnected (K n) ∧ x ∈ K n) (hmono : Monotone K)
    (hex : ∀ L : Set ℂ, IsCompact L → L ⊆ points U → ∀ᶠ n in atTop, ¬ K n ⊆ L) :
    Tendsto (fun n => capacity U (K n)) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  choose ε hε hcap using fun p : ((points U)ᶜ : Set ℂ) =>
    IGBlueprint.Lib.P6b.cost_near hx M p.2 (hP p p.2)
  set O : Set ℂ := ⋃ p : ((points U)ᶜ : Set ℂ), Metric.ball (p : ℂ) (ε p) with hOdef
  have hO : IsOpen O := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hUO : (points U)ᶜ ⊆ O := fun v hv =>
    mem_iUnion.2 ⟨⟨v, hv⟩, Metric.mem_ball_self (hε _)⟩
  by_cases hmeet : ∃ n, ∃ v ∈ K n, v ∈ O
  · obtain ⟨n, v, hv, hvO⟩ := hmeet
    obtain ⟨p, hp⟩ := mem_iUnion.1 hvO
    filter_upwards [eventually_ge_atTop n] with j hj
    exact hcap p (K j) (hK j).1 (hK j).2.1 (hK j).2.2.1 (hK j).2.2.2 ⟨v, hmono hj hv, hp⟩
  have hfar : ∀ R : ℝ, ∃ n, ∃ v ∈ K n, R < ‖v‖ := by
    intro R
    by_contra hcon
    push Not at hcon
    have hL : IsCompact (Metric.closedBall (0 : ℂ) R ∩ Oᶜ) :=
      (isCompact_closedBall _ _).inter_right hO.isClosed_compl
    have hLU : Metric.closedBall (0 : ℂ) R ∩ Oᶜ ⊆ points U := fun v hv =>
      by_contra fun hvU => hv.2 (hUO hvU)
    obtain ⟨n, hn⟩ := (hex _ hL hLU).exists
    exact hn fun v hv => ⟨mem_closedBall_zero_iff.2 (hcon n v hv), fun hvO => hmeet ⟨n, v, hv, hvO⟩⟩
  rcases hI with hi | ht
  · obtain ⟨R, hR⟩ := cost_far hi (x := x) M
    obtain ⟨n, v, hv, hvR⟩ := hfar R
    filter_upwards [eventually_ge_atTop n] with j hj
    exact hR (K j) (hK j).1 (hK j).2.1 (hK j).2.2.1 (hK j).2.2.2 ⟨v, hmono hj hv, hvR⟩
  · exact tendsto_atTop.1 (IGBlueprint.PrintedIV.Crossing.crossing U ht x K
      (fun n => ⟨(hK n).1, (hK n).2.2.1, (hK n).2.1⟩) (fun n => (hK n).2.2.2) hmono hfar) M

end IGBlueprint.PrintedIV

