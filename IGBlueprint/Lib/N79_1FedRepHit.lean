import IGBlueprint.Lib.N79_1FedTrnTop
import IGBlueprint.HalfRays

/-!
# `follows_edge` of node 79.1: the parts of `HitStep`

The arc of the path before a contact is read in the coordinate `ζ = i w` of the half disc of the edge.

* `TailStep`: in this coordinate the arc is the end of the ray of a half-plane field from a rational inner point. The half-plane field is one which gives the
  field of the edge in the half disc; it can be chosen in any prescribed set of full measure.
* `CornerStep`: a statement about one half-plane field with step data. When a ray from an inner point lands on the real line, with its absolute heights and
  coming from above by a half turn in one of the two directions, a line of the same field from a near rational point runs along the ray before the landing.

`end_turn`: at a contact the path has made half a turn, in one of the two directions; it is proved here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1PosSta (jumps)
open IGBlueprint.Lib.N79_1RulCal (Hold)
open IGBlueprint.Lib.N79_1RulOrd (Graph full)

/-- The path in the coordinate `ζ = i w`: positions and turns, with offset 0. -/
def halfPass (A : Curve) : Passage :=
  ⟨univ, fun r => Complex.I * N79_1Cross.ext A r, fun r s => logSecants univ (N79_1Cross.ext A) r s + π / 2, 0⟩

/-- On `[u,t)` the passage `v` runs along the ray of `G` from `z`, forward, and `G` has the flow line heights of `v` there. -/
def Along (k : ℝ) (b : Steps) (G : HField) (z : ℂ) (v : Passage) (u t : ℝ) : Prop :=
  (∃ f : ℝ → ℝ, StrictMonoOn f (Ico u t) ∧ ContinuousOn f (Ico u t) ∧ ∀ r ∈ Ico u t,
    Ray.live (around hWin z) (halfRay k 0 b z G) (f r) ∧ v.pos r = Ray.atPoint hWin z (halfRay k 0 b z G) (f r)) ∧
  ∀ r ∈ Ioo u t, IGBlueprint.Lib.N62_8Fin.Banked k G v r

/-- **Part: the arc before a contact is the end of a ray of the half-plane.** -/
def TailStep : Prop := ∀ T : PairParameters → AnnularCut → ℚ → ℚ → Set HField,
  (∀ p I (c ε : ℚ), p.good → 0 < ε → ∀ᵐ G ∂(I.edgeSteps p c ε).law, G ∈ T p I c ε) →
    InRefs fun p I x h A => ∀ c ε : ℚ, 0 < ε → 2 * (ε : ℝ) < min π I.modulus → (ε : ℝ) < mid I x →
      ∀ a t : ℝ, 0 < a → a < t → t < 1 → A.run t ∈ I.base → (∀ u ∈ Ico a t, A.run u ∈ I.strip) → (∀ u ∈ Icc a t, A.run u ∈ disc c ε) →
        (∀ u ∈ Ico a t, Hold p I false A h u 0) →
          ∃ G ∈ T p I c ε, restrictField (halfDisc c ε) G = I.edgeField p h c ε ∧
            ∃ z ∈ H, ratPoint z ∧ ∃ u ∈ Ico a t, Along p.q (I.edgeSteps p c ε) G z (halfPass A) u t

/-- **Part: the corner at the first landing of a ray of the half-plane.** The data near the landing point are a constant `w` between the critical
heights. The last secants of the ray point downwards, with the argument in `(-π,0)` or in `(π,2π)`. -/
def CornerStep : Prop := ∀ k : ℝ, flowing k → ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ᵐ G ∂b.law,
  ∀ (v : Passage) (u t x₀ w c ε : ℝ), u < t → Icc u t ⊆ v.I → ContinuousOn v.pos (Icc u t) → v.pos t = x₀ → liftedSecants (Icc u t) v.pos v.arg →
    v.offset = 0 → Along k b G z v u t →
    ((∀ r ∈ Ico u t, v.arg r t ∈ Ioo (-π) 0) ∨ ∀ r ∈ Ico u t, v.arg r t ∈ Ioo π (2 * π)) →
    (∀ᶠ y in 𝓝 x₀, y ∉ b.changes → b.value y = w) → |w| < lam k → |x₀ + c| < ε → ∀ ρ : ℝ, 0 < ρ →
      ∃ (y : ℚ) (a' b' : ℝ), |(y : ℝ) - x₀| < ρ ∧ (b.word k y 0).ready ∧ u < a' ∧ a' < b' ∧ b' < t ∧
        (Curve.ofFun fun s => pt (v.pos (a' + (b' - a') * s))).subarc ((b.line k y 0 G).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ)

/-- **At a contact the path has made half a turn**, in one of the two directions. -/
theorem end_turn (p : PairParameters) {M : ℝ} {A : Curve} {W : ℂ} (g : Graph M A W) {a t : ℝ} (ha : 0 < a) (hat : a < t) (h0 : (N79_1Cross.ext A t).re = 0)
    (hpos : ∀ r ∈ Ico a t, 0 < (N79_1Cross.ext A r).re) :
    (∀ r ∈ Ico a t, (halfPass A).arg r t ∈ Ioo (-π) 0) ∨ ∀ r ∈ Ico a t, (halfPass A).arg r t ∈ Ioo π (2 * π) := by
  have ht : 0 < t := ha.trans hat
  have hL := N29_1.logSecants_spec g.proper
  set f := N79_1Cross.ext A with hf
  have hc : Continuous f := g.proper.cont
  have hne : ∀ v ∈ Ico 0 t, f v - f t ≠ 0 := fun v hv e => hv.2.ne (g.proper.inj (sub_eq_zero.1 e))
  have hre : ∀ v ∈ Ico 0 t, 0 ≤ (f v - f t).re := fun v hv => by rw [Complex.sub_re, h0, sub_zero]; exact g.re_nonneg hv.1
  have hsl : ∀ v ∈ Ico 0 t, f v - f t ∈ Complex.slitPlane := fun v hv => by
    rw [Complex.mem_slitPlane_iff]
    by_contra hn
    push Not at hn
    exact hne v hv (Complex.ext (le_antisymm hn.1 (hre v hv)) hn.2)
  have hc1 : ContinuousOn (fun v => logSecants univ f v t) (Ico 0 t) :=
    hL.1.1.comp (f := fun v : ℝ => (v, t)) (by fun_prop) fun v hv => ⟨trivial, trivial, hv.2⟩
  have hc2 : ContinuousOn (fun v => (f v - f t).arg + π) (Ico 0 t) := fun v hv =>
    (((Complex.continuousAt_arg (hsl v hv)).comp (f := fun v => f v - f t) (by fun_prop)).add_const π).continuousWithinAt
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (B := fun v => f t - f v) isPreconnected_Ico ⟨0, le_rfl, ht⟩ hc1 hc2
    (fun v hv => hL.1.2 (v, t) ⟨trivial, trivial, hv.2⟩) fun v hv => by
      have h1 := N27_1Fin.argOf_arg (hne v hv)
      have h2 : ArgOf π (-1) := by
        have := N27_1Fin.argOf_arg (w := (-1:ℂ)) (by norm_num)
        rwa [Complex.arg_neg_one] at this
      have h3 := N27_2.arg_mul h1 h2
      rwa [mul_neg_one, neg_sub] at h3
  have hpi := Real.pi_pos
  have hft : fullTurn = 2 * π := rfl
  have hb : |logSecants univ f 0 t| ≤ π / 2 := N79_1RulCal.start_arg (p := p) (s := false) g ht
  have h1 := hk 0 ⟨le_rfl, ht⟩
  have h2 := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 (hre 0 ⟨le_rfl, ht⟩))
  have h3 := abs_le.1 hb
  rw [h1, hft] at h3
  have k1 : (k:ℝ) < 1 := by nlinarith [h3.2, h2.1]
  have k2 : (-2:ℝ) < k := by nlinarith [h3.1, h2.2]
  have k1' : k < 1 := by exact_mod_cast k1
  have k2' : -2 < k := by exact_mod_cast k2
  have key : ∀ r ∈ Ico a t, (halfPass A).arg r t = (f r - f t).arg + π + 2 * π * k + π / 2 ∧ (f r - f t).arg ∈ Ioo (-(π / 2)) (π / 2) := fun r hr => by
    have hr' : r ∈ Ico 0 t := ⟨ha.le.trans hr.1, hr.2⟩
    refine ⟨?_, ?_⟩
    · show logSecants univ f r t + π / 2 = _
      rw [hk r hr', hft]
    · have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (f r - f t).re by rw [Complex.sub_re, h0, sub_zero]; exact hpos r hr))
      exact abs_lt.1 this
  rcases (by omega : k = -1 ∨ k = 0) with rfl | rfl
  · left; intro r hr
    obtain ⟨e, h4, h5⟩ := key r hr
    rw [e]; push_cast; constructor <;> linarith
  · right; intro r hr
    obtain ⟨e, h4, h5⟩ := key r hr
    rw [e]; push_cast; constructor <;> linarith

end IGBlueprint.Lib.N79_1Fed
