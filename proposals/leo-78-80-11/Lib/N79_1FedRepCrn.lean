import IGBlueprint.Lib.N79_1FedRepHia

/-!
# `follows_edge` of node 79.1: `CornerStep` from two parts

* `ReachStep`: at a landing of a ray of the half-plane, a line of the same field from a near rational point, on the side of the landing point which is given by
  the turn of the ray, meets the last arc of the ray, and it is near the landing point until then.
* `MergeStep`: a line which comes from this side and meets the arc for the first time runs along it for a while.

`cornerStep_of`, `hitStep_of_parts`: the assembly.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fed

open IGBlueprint IGBlueprint.QLines

/-- A landing at `x₀`, at the time `t`, of the ray of `G` from `z`, read by the passage `v` on `[u,t]`, with data `w` near `x₀`. If `e` is the left side the
last secants have their argument in `(-π,0)`, if `e` is the right side in `(π,2π)`. The joining lines start on the side `e` of `x₀`. -/
structure Lands (k : ℝ) (b : Steps) (G : HField) (z : ℂ) (v : Passage) (u t x₀ w : ℝ) (e : Side) : Prop where
  lt : u < t
  sub : Icc u t ⊆ v.I
  cont : ContinuousOn v.pos (Icc u t)
  last : v.pos t = x₀
  lift : liftedSecants (Icc u t) v.pos v.arg
  zero : v.offset = 0
  along : Along k b G z v u t
  turn : ∀ r ∈ Ico u t, v.arg r t ∈ e.select (Ioo (-π) 0) (Ioo π (2 * π))
  data : ∀ᶠ y in 𝓝 x₀, y ∉ b.changes → b.value y = w
  range : |w| < lam k

/-- The curve `L` meets the arc of `v` on `[u,t)` at the time `τ` for the first time, at the point of the time `r`. -/
def FirstMeet (L : Curve) (v : Passage) (u t τ r : ℝ) : Prop :=
  τ ∈ Ioo (0:ℝ) 1 ∧ r ∈ Ioo u t ∧ L.run τ = pt (v.pos r) ∧ ∀ σ ∈ Ico 0 τ, ∀ r' ∈ Ico u t, L.run σ ≠ pt (v.pos r')

/-- **Part: a line from a near point meets the ray near its landing point.** -/
def ReachStep : Prop := ∀ k : ℝ, flowing k → ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ᵐ G ∂b.law,
  ∀ (v : Passage) (u t x₀ w : ℝ) (e : Side), Lands k b G z v u t x₀ w e → ∀ ρ : ℝ, 0 < ρ →
    ∃ (y : ℚ) (τ r : ℝ), (y : ℝ) - x₀ ∈ e.ray ∧ |(y : ℝ) - x₀| < ρ ∧ (b.word k y 0).ready ∧ FirstMeet (b.line k y 0 G) v u t τ r ∧
      ∀ σ ∈ Icc 0 τ, ∃ ζ : ℂ, (b.line k y 0 G).run σ = pt ζ ∧ 0 ≤ ζ.im ∧ ‖ζ - x₀‖ < ρ

/-- **Part: a line which meets the ray from this side runs along it.** -/
def MergeStep : Prop := ∀ k : ℝ, flowing k → ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ᵐ G ∂b.law,
  ∀ (v : Passage) (u t x₀ w : ℝ) (e : Side), Lands k b G z v u t x₀ w e → ∀ (y : ℚ) (τ r c ε : ℝ), (y : ℝ) - x₀ ∈ e.ray → (b.word k y 0).ready →
    FirstMeet (b.line k y 0 G) v u t τ r → (∀ σ ∈ Icc 0 τ, ∃ ζ : ℂ, (b.line k y 0 G).run σ = pt ζ ∧ 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε) →
      ∃ a' b' : ℝ, u < a' ∧ a' < b' ∧ b' < t ∧
        (Curve.ofFun fun s => pt (v.pos (a' + (b' - a') * s))).subarc ((b.line k y 0 G).through (pt '' {ζ : ℂ | 0 ≤ ζ.im ∧ ‖ζ + c‖ < ε})ᶜ)

theorem cornerStep_of (h1 : ReachStep) (h2 : MergeStep) : CornerStep := by
  intro k hk b hb z hz
  filter_upwards [h1 k hk b hb z hz, h2 k hk b hb z hz] with G g1 g2
  intro v u t x₀ w c ε a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ρ hρ
  obtain ⟨e, he⟩ : ∃ e : Side, Lands k b G z v u t x₀ w e := by
    rcases a8 with a8 | a8
    · exact ⟨.left, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
    · exact ⟨.right, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩
  obtain ⟨y, τ, r, b1, b2, b3, b4, b5⟩ := g1 v u t x₀ w e he (min ρ (ε - |x₀ + c|)) (lt_min hρ (by linarith))
  obtain ⟨a', b', c1, c2, c3, c4⟩ := g2 v u t x₀ w e he y τ r c ε b1 b3 b4 fun σ hσ => by
    obtain ⟨ζ, d1, d2, d3⟩ := b5 σ hσ
    refine ⟨ζ, d1, d2, ?_⟩
    have d4 : ζ + c = (ζ - x₀) + ((x₀ + c : ℝ) : ℂ) := by push_cast; ring
    have d5 := norm_add_le (ζ - x₀) ((x₀ + c : ℝ) : ℂ)
    rw [← d4, Complex.norm_real, Real.norm_eq_abs] at d5
    linarith [d3.trans_le (min_le_right _ _)]
  exact ⟨y, a', b', b2.trans_le (min_le_left _ _), b3, c1, c2, c3, c4⟩

/-- **`HitStep` from the three parts.** -/
theorem hitStep_of_parts (h1 : TailStep) (h2 : ReachStep) (h3 : MergeStep) : HitStep := hitStep_of h1 (cornerStep_of h2 h3)

end IGBlueprint.Lib.N79_1Fed
