import MoT.S09B1C

/-!
# Piece 9b1 : thick case, radial coupling

Text: `paper/parts/12-inward.tex`, lines 44 to 52 (and 104 to 121 for the user 9c). `A(x) = m + √v B_x + d x`, `x ≥ 0`, `D` its first hit of
`b > m`; `X` the first-hit chart (`firstHit v d`, text `eq:firstgauge`), `D' = sup {t ≥ 0 : X(-t) = m - b}`. Then `(D, A(· + D) - b)` on
`x ≥ -D` has the law of `(D', X)` on `x ≥ -D'`.

Differences from the plan, all in the direction of more: every `v > 0` (9b2 takes `v = 2`, 9c takes `v = 1`), `d ≥ 0`; and `m`, `b` may be
functions of the observations (text: "also after mixing `b = b_N`").
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper.Williams (hitLevel)
open scoped NNReal ENNReal

namespace MoT.S09B1

variable {v d : ℝ}

/-- **Single paths.** Almost surely, for all `m < b` at once: `X` is continuous; `D'` is the last `t` with `X(-t) = m - b`; the path
`shifted` starts at `m`, is `b + X(· - D')`, and has its first hit of `b` at `D'`. For every `m`, `D' → ∞` as `b → ∞`. -/
theorem radial_path (hv : 0 < v) (hd : 0 ≤ d) : ∀ᵐ β ∂twoSided, Continuous (firstHit v d β) ∧
    (∀ m b : ℝ, m < b →
      IsGreatest {t : ℝ≥0 | firstHit v d β (-(t : ℝ)) = m - b} (S04B1.hitT v d (b - m) β) ∧
      IsLeast {t : ℝ≥0 | shifted v d m b β t = b} (S04B1.hitT v d (b - m) β) ∧
      hitLevel (shifted v d m b β) b = S04B1.hitT v d (b - m) β ∧ shifted v d m b β 0 = m ∧
      ∀ u : ℝ≥0, shifted v d m b β u = b + firstHit v d β ((u : ℝ) - S04B1.hitT v d (b - m) β)) ∧
    ∀ m : ℝ, Tendsto (fun b => S04B1.hitT v d (b - m) β) atTop atTop :=
  radial_path' hv hd

/-- **The law.** For `m < b` the path `b + X(· - D')` has the law of `A`, jointly with its first hit of `b`: `(D', b + X(· - D'))` and
`(D, A)` have the same law. -/
theorem radial_law (hv : 0 < v) (hd : 0 ≤ d) {m b : ℝ} (hmb : m < b) :
    twoSided.map (fun β => (S04B1.hitT v d (b - m) β, shifted v d m b β)) =
      wiener.map (fun w => (hitLevel (S04L1.lin v d m w) b, S04L1.lin v d m w)) :=
  radial_law' hv hd hmb

/-- **The law, with observations.** The observations have any law `μ`, the start `m` and the level `b` are functions of them, `m < b`; `X` is
independent of the observations, and so is the Brownian motion. -/
theorem radial_law_obs {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ] (hv : 0 < v) (hd : 0 ≤ d)
    {m b : E → ℝ} (hm : Measurable m) (hb : Measurable b) (hmb : ∀ᵐ e ∂μ, m e < b e) :
    (μ.prod twoSided).map (fun p => (p.1, shifted v d (m p.1) (b p.1) p.2)) =
      (μ.prod wiener).map (fun p => (p.1, S04L1.lin v d (m p.1) p.2)) :=
  radial_law_obs' μ hv hd hm hb hmb

/-- **The coupling.** Given are observations `O` and an independent Brownian motion `B` on any probability space, and
`A = m(O) + √v B + d x`. On an extension of the space (first projection `P`) there is a first-hit chart `X`, independent of the observations,
such that on `m < b`: `D`, the first hit of `b` by `A`, is `sup {t ≥ 0 : X(-t) = m - b}`, and `A(x + D) - b = X(x)` for all `x ≥ -D`. On `m ≥ b` the
original sample is kept. -/
theorem radial_coupling {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (hv : 0 < v) (hd : 0 ≤ d) {O : Ω → E} (hO : Measurable O) {B : Ω → HalfPath} (hB : Measurable B) (hBl : P.map B = wiener)
    (hOB : IndepFun O B P) {m b : E → ℝ} (hm : Measurable m) (hb : Measurable b) :
    ∃ ρ : Measure (Ω × TwoSided), ρ.map Prod.fst = P ∧ ρ.map (fun q => (O q.1, q.2)) = (P.map O).prod twoSided ∧
      ∀ᵐ q ∂ρ, m (O q.1) < b (O q.1) →
        IsLeast {t : ℝ≥0 | S04L1.lin v d (m (O q.1)) (B q.1) t = b (O q.1)} (hitLevel (S04L1.lin v d (m (O q.1)) (B q.1)) (b (O q.1))) ∧
        IsGreatest {t : ℝ≥0 | firstHit v d q.2 (-(t : ℝ)) = m (O q.1) - b (O q.1)}
          (hitLevel (S04L1.lin v d (m (O q.1)) (B q.1)) (b (O q.1))) ∧
        ∀ x : ℝ, -(hitLevel (S04L1.lin v d (m (O q.1)) (B q.1)) (b (O q.1)) : ℝ) ≤ x →
          S04L1.lin v d (m (O q.1)) (B q.1) (x + hitLevel (S04L1.lin v d (m (O q.1)) (B q.1)) (b (O q.1))).toNNReal - b (O q.1) =
            firstHit v d q.2 x :=
  radial_coupling' P hv hd hO hB hBl hOB hm hb

/-- **`D → ∞`** on the original space: almost surely `A` hits every level `b ≥ m`, for all starts `m` at once, and the first hit of `b` tends to
infinity as `b → ∞`. -/
theorem ae_tendsto_hitLevel (hv : 0 < v) (hd : 0 ≤ d) : ∀ᵐ w ∂wiener, ∀ m : ℝ,
    (∀ b, m ≤ b → IsLeast {t : ℝ≥0 | S04L1.lin v d m w t = b} (hitLevel (S04L1.lin v d m w) b)) ∧
      Tendsto (fun b => hitLevel (S04L1.lin v d m w) b) atTop atTop :=
  ae_tendsto_hitLevel' hv hd

end MoT.S09B1
