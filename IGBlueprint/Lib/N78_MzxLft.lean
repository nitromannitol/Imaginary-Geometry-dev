import IGBlueprint.Lib.N27_1Q13Side
import IGBlueprint.Lib.N27_1FinSecant
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N29_1Deck
import IGBlueprint.Lib.N27_3FinArg
import IGBlueprint.Lib.N5_3LiftBase
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N17_2Window

/-!
# Node 78.1, `FactF`: the turn from a point to a line which ends on the wall

`exists_turn`: for a curve `L` with its end on the real line or at the pole, `Θ s w` is a lift of the argument of `1 - w / L(s)`, continuous in the time `s` and in the points `w` of the
closed half-plane off `L`, and zero at `w = 0`. `secants_turn`: the last secants of a path from `0` to its first contact `L(s)` are `Θ s` along the path, up to the argument of `L(s)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_Mzx
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_2 (unit)

/-- The reciprocal coordinate on the sphere. -/
def rcp (p : Sph) : ℂ := (value p)⁻¹

theorem rcp_cont {p : Sph} (hp : p ≠ pt 0) : ContinuousAt rcp p := by
  induction p using OnePoint.rec with
  | infty =>
    have h0 : rcp pole = 0 := by show (value pole)⁻¹ = 0; exact inv_zero
    show Tendsto rcp (𝓝 pole) (𝓝 (rcp pole))
    rw [h0]
    refine OnePoint.tendsto_nhds_infty.2 fun s hs => ?_
    refine ⟨show rcp pole ∈ s by rw [h0]; exact mem_of_mem_nhds hs, ?_⟩
    obtain ⟨ε, hε, h1⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨closedBall 0 ε⁻¹, isClosed_closedBall, isCompact_closedBall _ _, fun z hz => h1 ?_⟩
    have h2 : ε⁻¹ < ‖z‖ := by simpa using hz
    show (value (pt z))⁻¹ ∈ ball 0 ε
    rw [show value (pt z) = z from rfl, mem_ball_zero_iff, norm_inv]
    exact inv_lt_of_inv_lt₀ hε h2
  | coe z =>
    have hz : z ≠ 0 := fun h => hp (by rw [h]; rfl)
    exact (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)).inv₀ hz

variable {L : Curve} {σ₀ : ℝ} {A : Set ℂ}

/-- **The turn function of a line which ends on the wall.** -/
theorem exists_turn (hσ : σ₀ ∈ Icc (0:ℝ) 1) (h0 : pt 0 ∉ L.trace) (h1 : (value (L.run 1)).im = 0) (hA : ∀ w ∈ A, 0 ≤ w.im ∧ pt w ∉ L.trace) :
    ∃ Θ : ℝ → ℂ → ℝ, ContinuousOn (Function.uncurry Θ) (Icc σ₀ 1 ×ˢ A) ∧ (∀ s ∈ Icc σ₀ 1, ∀ w ∈ A, ArgOf (Θ s w) (1 - w * rcp (L.run s))) ∧
      ((0:ℂ) ∈ A → ∀ s ∈ Icc σ₀ 1, Θ s 0 = 0) := by
  classical
  have hne0 : ∀ r ∈ Icc (0:ℝ) 1, L.run r ≠ pt 0 := fun r hr h => h0 ⟨r, hr, h⟩
  have hc : ContinuousOn (fun r => rcp (L.run r)) (Icc 0 1) := fun r hr =>
    ((rcp_cont (hne0 r hr)).comp (N17_2Window.continuous_run L).continuousAt).continuousWithinAt
  have hne : ∀ r ∈ Icc (0:ℝ) 1, ∀ w ∈ A, 1 - w * rcp (L.run r) ≠ 0 := fun r hr w hw h => by
    have h2 : w * (value (L.run r))⁻¹ = 1 := (sub_eq_zero.1 h).symm
    have h3 : value (L.run r) ≠ 0 := fun h4 => by rw [h4, inv_zero, mul_zero] at h2; exact zero_ne_one h2
    have h4 : w = value (L.run r) := by field_simp at h2; exact h2
    refine (hA w hw).2 ⟨r, hr, ?_⟩
    have h5 : L.run r ≠ pole := fun h6 => h3 (by rw [h6]; rfl)
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 h5
    rw [h4, ← hv]; rfl
  -- the start value
  obtain ⟨c, hc1⟩ : ∃ c : ℝ, rcp (L.run 1) = c := by
    refine ⟨(rcp (L.run 1)).re, Complex.ext rfl ?_⟩
    show ((value (L.run 1))⁻¹).im = _
    rw [Complex.inv_im, h1]; simp
  obtain ⟨e, he⟩ : ∃ e : Side, ∀ w ∈ A, 0 ≤ e.sign * (1 - w * rcp (L.run 1)).im := by
    have h2 : ∀ w : ℂ, (1 - w * rcp (L.run 1)).im = -(c * w.im) := fun w => by rw [hc1]; simp [mul_comm]
    rcases le_total 0 c with h3 | h3
    · exact ⟨.left, fun w hw => by rw [h2]; simp only [Side.sign]; nlinarith [mul_nonneg h3 (hA w hw).1]⟩
    · exact ⟨.right, fun w hw => by rw [h2]; simp only [Side.sign]; nlinarith [mul_nonneg (neg_nonneg.2 h3) (hA w hw).1]⟩
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let D := Icc σ₀ 1 ×ˢ A
  let ρ : unitInterval × D → ℝ := fun p => 1 - (p.1 : ℝ) * (1 - p.2.1.1)
  have hρ : ∀ p, ρ p ∈ Icc (0:ℝ) 1 := fun p => by
    have a1 := p.1.2.1; have a2 := p.1.2.2; have a3 := p.2.2.1.1; have a4 := p.2.2.1.2; have a5 := hσ.1
    constructor <;> simp only [ρ] <;> nlinarith
  let q : unitInterval × D → ℂ := fun p => 1 - p.2.1.2 * rcp (L.run (ρ p))
  have cρ : Continuous ρ := by unfold ρ; fun_prop
  have cq : Continuous q := by
    have : Continuous fun p => rcp (L.run (ρ p)) := hc.comp_continuous cρ hρ
    unfold q; fun_prop
  have hq : ∀ p, q p ≠ 0 := fun p => hne _ (hρ p) _ p.2.2.2
  have cu : Continuous fun p => unit (q p) := by
    refine continuous_induced_rng.2 ?_
    exact (cq.div (Complex.continuous_ofReal.comp cq.norm) fun p => by
      change (‖q p‖ : ℂ) ≠ 0
      exact_mod_cast norm_ne_zero_iff.2 (hq p)).congr fun p => (N4_2.coe_unit (hq p)).symm
  let β : ℂ → ℝ := fun w => Flattening.halfArg e (1 - w * rcp (L.run 1))
  have cβ : ContinuousOn β A := (N27_1Q13.halfArg_cont e).comp (by fun_prop) fun w hw => ⟨he w hw, hne 1 m1 w hw⟩
  let H : C(unitInterval × D, Circle) := ⟨_, cu⟩
  let B : C(D, ℝ) := ⟨fun p => β p.1.2, cβ.comp_continuous (by fun_prop) fun p => p.2.2⟩
  have hh : ∀ p, H (0, p) = Circle.exp (B p) := fun p => by
    have e1 : q (0, p) = 1 - p.1.2 * rcp (L.run 1) := by
      show 1 - p.1.2 * rcp (L.run (1 - ((0 : unitInterval) : ℝ) * (1 - p.1.1))) = _
      simp
    show unit (q (0, p)) = Circle.exp (β p.1.2)
    rw [e1]
    exact (N4_2.exp_eq_unit (N27_1Q13.argOf_halfArg e (hne 1 m1 _ p.2.2))).symm
  let R := Circle.isCoveringMap_exp.liftHomotopy H B hh
  have hR : ∀ p, Circle.exp (R p) = unit (q p) := fun p => congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H B hh) p
  have hR0 : ∀ p : D, R (0, p) = β p.1.2 := fun p => Circle.isCoveringMap_exp.liftHomotopy_zero H B hh p
  let Θ : ℝ → ℂ → ℝ := fun s w => if h : (s, w) ∈ D then R (1, ⟨(s, w), h⟩) else 0
  have hΘ : ∀ p : D, Θ p.1.1 p.1.2 = R (1, p) := fun p => dite_eq_left p.2
  refine ⟨Θ, ?_, fun s hs w hw => ?_, fun h2 s hs => ?_⟩
  · change ContinuousOn (Function.uncurry Θ) D
    rw [continuousOn_iff_continuous_domRestrict]
    exact (R.continuous.comp (continuous_const.prodMk continuous_id)).congr fun p => (hΘ p).symm
  · have e1 : q (1, ⟨(s, w), hs, hw⟩) = 1 - w * rcp (L.run s) := by
      show 1 - w * rcp (L.run (1 - ((1 : unitInterval) : ℝ) * (1 - s))) = _
      simp
    rw [hΘ ⟨(s, w), hs, hw⟩]
    refine N5_3LiftBase.argOf_of_exp_eq_unit (hne s ⟨hσ.1.trans hs.1, hs.2⟩ w hw) ?_
    rw [hR, e1]
  · set p : D := ⟨(s, 0), hs, h2⟩ with hp
    have e1 : ∀ t : unitInterval, q (t, p) = 1 := fun t => by
      show 1 - (0:ℂ) * _ = 1
      rw [zero_mul, sub_zero]
    have h3 : ∀ t : unitInterval, ∃ j : ℤ, R (t, p) = j * fullTurn := fun t => by
      have h4 : ArgOf (R (t, p)) 1 := N5_3LiftBase.argOf_of_exp_eq_unit one_ne_zero (by rw [hR, e1])
      have h5 : ArgOf (0:ℝ) 1 := by simpa using N27_1Fin.argOf_arg (w := 1) one_ne_zero
      obtain ⟨j, hj⟩ := N27_1Fin.argOf_diff h4 h5
      exact ⟨j, by rw [← hj, sub_zero]⟩
    have h4 := N29_1.connected_turn_constant (U := (univ : Set unitInterval)) isPreconnected_univ (d := fun t => R (t, p))
      (R.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn (fun t _ => h3 t) (mem_univ 1) (mem_univ 0)
    have h5 : β 0 = 0 := by
      show Flattening.halfArg e (1 - 0 * rcp (L.run 1)) = 0
      rw [zero_mul, sub_zero]
      cases e <;> simp [Flattening.halfArg, Side.select]
    show Θ p.1.1 p.1.2 = 0
    rw [hΘ p]
    exact h4.trans ((hR0 p).trans h5)

/-- **The last secants of a path to its first contact.** -/
theorem secants_turn {Θ : ℝ → ℂ → ℝ} (hc : ContinuousOn (Function.uncurry Θ) (Icc σ₀ 1 ×ˢ A)) (hΘ : ∀ s ∈ Icc σ₀ 1, ∀ w ∈ A, ArgOf (Θ s w) (1 - w * rcp (L.run s)))
    (hz : (0:ℂ) ∈ A → ∀ s ∈ Icc σ₀ 1, Θ s 0 = 0) {s t : ℝ} (hs : s ∈ Icc σ₀ 1) {c : ℂ} (hLc : L.run s = pt c) (hc0 : c ≠ 0) {x : ℝ → ℂ} {S : ℝ → ℝ → ℝ}
    (ht : 0 < t) (hx : ContinuousOn x (Ico 0 t)) (hxA : ∀ u ∈ Ico 0 t, x u ∈ A) (hx0 : x 0 = 0) (hS : ContinuousOn (fun u => S u t) (Ico 0 t))
    (hSa : ∀ u ∈ Ico 0 t, ArgOf (S u t) (c - x u)) (hS0 : S 0 t = c.arg) : ∀ u ∈ Ico 0 t, S u t = Θ s (x u) + c.arg := by
  intro u hu
  have m0 : (0:ℝ) ∈ Ico 0 t := ⟨le_rfl, ht⟩
  have h1 : ContinuousOn (fun u => Θ s (x u)) (Ico 0 t) :=
    hc.comp (f := fun u => (s, x u)) (continuousOn_const.prodMk hx) fun u hu => ⟨hs, hxA u hu⟩
  have h2 : ∀ u ∈ Ico 0 t, ∃ j : ℤ, S u t - (Θ s (x u) + c.arg) = j * fullTurn := fun u hu => by
    have h3 := N27_3Fin.argOf_mul (hΘ s hs _ (hxA u hu)) (N27_1Fin.argOf_arg hc0)
    have h4 : (1 - x u * rcp (L.run s)) * c = c - x u := by
      rw [hLc]; show (1 - x u * c⁻¹) * c = _
      field_simp
    rw [h4] at h3
    exact N27_1Fin.argOf_diff (hSa u hu) h3
  have h3 := N29_1.connected_turn_constant isPreconnected_Ico (hS.sub (h1.add continuousOn_const)) h2 hu m0
  have h4 : S 0 t - (Θ s (x 0) + c.arg) = 0 := by
    have h5 := hz (hx0 ▸ hxA 0 m0) s hs
    rw [hx0, h5, hS0]; ring
  have h5 : S u t - (Θ s (x u) + c.arg) = S 0 t - (Θ s (x 0) + c.arg) := h3
  linarith

end IGBlueprint.Lib.N78_Mzx
