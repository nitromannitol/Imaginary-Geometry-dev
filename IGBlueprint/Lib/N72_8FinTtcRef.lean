import IGBlueprint.Lib.N67_1FinTrn
import IGBlueprint.Lib.N72_8FinTtc
import IGBlueprint.Lib.N69_2FinGapUni
import InteractingSLE.Spec.Supplement.R6RefPhase
import InteractingSLE.Spec.Sec7.R6FcCore

/-!
# Node 72.8, `TurnCone`: charts which are real on the line

* `arg_base`: the argument of a chart which is real on an interval has one limit `2πn` at all points of the interval.
* `inj_real`: the projection of such a chart is one to one near a real point which does not go to `0`.
* `shift_cases`: two points of the half-plane with the same projection differ by a turn; `turn_shift`: the turn of the moved point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_8Fin.Ttc

open IGBlueprint IGBlueprint.Lib
open InteractingSLE.R16 (IsRealBoundaryConformal)
open QuantumZipper.CA (schwarzReflect)
open QuantumZipper (Hbar)

variable {φ : ℂ → ℂ} {a : ℂ → ℝ} {x δ : ℝ}

theorem ref_up {z : ℂ} (hz : 0 ≤ z.im) : schwarzReflect φ z = φ z := by simp [schwarzReflect, hz]

theorem ref_deriv {z : ℂ} (hz : z ∈ H) : deriv (schwarzReflect φ) z = deriv φ z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [QuantumZipper.isOpen_H.mem_nhds hz] with w hw
  exact ref_up (le_of_lt hw)

/-- **One limit of the argument along an interval.** -/
theorem arg_base {S : Set ℝ} (hS : IsPreconnected S) (h : ∀ x ∈ S, ∃ δ > 0, IsRealBoundaryConformal φ x δ ∧ Lift (H ∩ ball (x : ℂ) δ) φ a) :
    ∃ n : ℤ, ∀ x ∈ S, Tendsto a (𝓝[H] (x : ℂ)) (𝓝 (n * (2 * π))) := by
  have h1 : ∀ x ∈ S, ∃ n : ℤ, ∃ δ > 0, ∀ w : ℝ, (w : ℂ) ∈ ball (x : ℂ) δ → Tendsto a (𝓝[H] (w : ℂ)) (𝓝 (n * (2 * π))) := fun x hx => by
    obtain ⟨δ, hδ, hR, hl⟩ := h x hx
    obtain ⟨n, δ', hδ', -, -, h2⟩ := N67_1Fin.lift_const (G := schwarzReflect φ) (μ := a) (isOpen_ball (x := (x : ℂ)) (ε := δ)) hR.differentiableOn_schwarzReflect
      (fun w hw => ⟨(hR.im_schwarzReflect hw).2.1 (Complex.ofReal_im w), Complex.lt_def.2 ⟨(hR.deriv_schwarzReflect_pos hw).2, (hR.deriv_schwarzReflect_pos hw).1.symm⟩⟩)
      ⟨hl.1.mono fun z hz => ⟨hz.2, hz.1⟩, fun z hz => by rw [ref_deriv hz.2]; exact hl.2 z ⟨hz.2, hz.1⟩⟩ (mem_ball_self hδ)
    exact ⟨n, δ', hδ', h2⟩
  choose! N ε hε hN using h1
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact ⟨0, fun x hx => hx.elim⟩
  have hc : ContinuousOn N S := fun x hx => by
    have h2 : ∀ᶠ w : ℝ in 𝓝 x, (w : ℂ) ∈ ball (x : ℂ) (ε x) := Complex.continuous_ofReal.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self (hε x hx)))
    refine (tendsto_const_nhds (x := N x)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with w hw hw'
    have := N59_1Fin.neBot_real w
    have h3 := tendsto_nhds_unique (hN x hx w hw') (hN w hw w (mem_ball_self (hε w hw)))
    have h4 : (N x : ℝ) = N w := mul_right_cancel₀ (by positivity) h3
    exact_mod_cast h4
  exact ⟨N y, fun x hx => by rw [← hS.constant hc hx hy]; exact hN x hx x (mem_ball_self (hε x hx))⟩

/-- **The projection is one to one near a real point** which does not go to `0`. -/
theorem inj_real (hδ : 0 < δ) (hR : IsRealBoundaryConformal φ x δ) (h0 : φ x ≠ 0) :
    ∃ r > 0, r ≤ δ ∧ InjOn (fun z => Complex.exp (coverTurn (φ z))) (Hbar ∩ ball (x : ℂ) r) := by
  have hx : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have e0 : schwarzReflect φ x = φ x := ref_up (Complex.ofReal_im x).ge
  have hcK : ContinuousAt (schwarzReflect φ) x := (hR.differentiableOn_schwarzReflect.differentiableAt (isOpen_ball.mem_nhds hx)).continuousAt
  have h1 : HasStrictDerivAt (fun v : ℂ => Complex.exp (coverTurn v)) (Complex.exp (coverTurn (φ x)) * (Complex.I / φ x ^ 2)) (φ x) := by
    have h2 : HasStrictDerivAt coverTurn (Complex.I / φ x ^ 2) (φ x) := by
      have h3 := ((hasStrictDerivAt_inv h0).const_mul (-Complex.I))
      have e : -Complex.I * -(φ x ^ 2)⁻¹ = Complex.I / φ x ^ 2 := by rw [neg_mul_neg, div_eq_mul_inv]
      rw [e] at h3
      exact h3
    exact h2.cexp
  have h2 : Complex.exp (coverTurn (φ x)) * (Complex.I / φ x ^ 2) ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (div_ne_zero Complex.I_ne_zero (pow_ne_zero _ h0))
  obtain ⟨s, hs, hi⟩ : ∃ s ∈ 𝓝 (φ x), InjOn (fun v : ℂ => Complex.exp (coverTurn v)) s :=
    have h3 := h1.hasStrictFDerivAt_equiv h2
    ⟨_, (HasStrictFDerivAt.toOpenPartialHomeomorph _ h3).open_source.mem_nhds (HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source h3),
      (HasStrictFDerivAt.toOpenPartialHomeomorph _ h3).injOn⟩
  rw [← e0] at hs
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 (hcK.preimage_mem_nhds hs)
  refine ⟨min r δ, lt_min hr hδ, min_le_right _ _, fun z hz w hw e => ?_⟩
  have m1 : ∀ z ∈ Hbar ∩ ball (x : ℂ) (min r δ), φ z ∈ s := fun z hz => by
    rw [← ref_up (φ := φ) hz.1]; exact hb (ball_subset_ball (min_le_left _ _) hz.2)
  have h3 := hi (m1 z hz) (m1 w hw) e
  rw [← ref_up (φ := φ) hz.1, ← ref_up (φ := φ) hw.1] at h3
  exact hR.injOn_schwarzReflect (ball_subset_ball (min_le_right _ _) hz.2) (ball_subset_ball (min_le_right _ _) hw.2) h3

theorem ne0 {v : ℂ} (hv : v ∈ H) : v ≠ 0 := fun h => by
  have h1 : 0 < v.im := hv
  rw [h] at h1; exact lt_irrefl _ h1

/-- **Two points of the half-plane over one point.** -/
theorem shift_cases {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) (h : coneProjection (pt v) = coneProjection (pt w)) :
    ∃ m : ℤ, coverTurn w = coverTurn v + 2 * π * m * Complex.I ∧ pt w = coverShift m (pt v) := by
  rw [N72_6Fin.cone_pt (ne0 hv), N72_6Fin.cone_pt (ne0 hw)] at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (OnePoint.coe_injective h).symm
  refine ⟨m, by rw [hm]; ring, N69_2Fin.shift_of m hv hw ?_⟩
  unfold coverTurn at hm
  have h1 : -Complex.I * (w⁻¹) = -Complex.I * (v⁻¹ - (m : ℂ) * (2 * π)) := by
    rw [← div_eq_mul_inv, hm]; ring
  have h2 := mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h1
  rw [h2]; ring

end IGBlueprint.Lib.N72_8Fin.Ttc
