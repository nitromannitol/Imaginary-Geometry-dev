import MoT.S04B1M
import MoT.S04L2

/-!
# B1. The Bessel clock (text §4.2, `eq:clockBES`)

(a), (b) `bessel_clock`; (a) for `d ≥ 0`, without additional randomness, `bessel_clock_forward`; (c) `bessel_clock_entrance`.

Remarks on the form.
* In (a) the total clock may be finite (always so for `d < 0`). Then a Brownian motion on all of `[0,∞)` needs additional randomness:
  the space is `Ω × HalfPath` with an independent Wiener path.
* "Up to a stopping time": the equation holds almost surely for every continuous path `X` and every time `T` such that `X` agrees with
  the motion up to `T`, so for every random time `T`, stopping time or not.
* (c) uses Lemma 4.1, first part (`S04L2.last_passage`, another prefix). `bessel_clock_entrance_of` (part M) is the same theorem with the
  statement of that lemma as hypothesis.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S04B1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- **B1 (a), (b).** Let `X = x₀ + √v B + d x` up to a time `T`. In the time of the clock, `U = e^{γX/2}` solves
`dU = dβ + ((δ-1)/(2U)) dτ`, `δ = 2 + 4d/(γv)`, with a Brownian motion `β`. If `d < 0` (and `T = ∞`), the total clock `ζ` is finite, `U → 0`,
`U` in the time of the clock is continuous, positive before `ζ` and zero from `ζ` on, and `∫₀^ζ dτ/U < ∞`; the equation holds up to and
including the time `ζ`. -/
theorem bessel_clock (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t))
    {γ v : ℝ} (hγ : 0 < γ) (hv : 0 < v) (d x₀ : ℝ) :
    ∃ β : ℝ≥0 → Ω × HalfPath → ℝ, IsPreBrownianReal β (P.prod wiener) ∧ (∀ p, Continuous (β · p)) ∧ (∀ t, Measurable (β t)) ∧
      ∀ᵐ p ∂P.prod wiener,
        (∀ (X : ℝ → ℝ) (T : ℝ≥0∞), Continuous X → (∀ x : ℝ≥0, (x : ℝ≥0∞) ≤ T → X x = driftPath v d x₀ (B · p.1) x) →
          ∀ x : ℝ≥0, (x : ℝ≥0∞) ≤ T → SolvesUpTo (coef γ v d) (Real.exp (γ / 2 * x₀)) (β · p) (inClock γ v (Ici 0) X)
            (clock γ v (Ici 0) X x)) ∧
        (d < 0 → ∀ X, X = driftPath v d x₀ (B · p.1) → ∀ ζ, ζ = ∫ y in Ici 0, speed γ v X y →
          IntegrableOn (speed γ v X) (Ici 0) ∧ 0 < ζ ∧ Tendsto (fun x => Real.exp (γ / 2 * X x)) atTop (𝓝 0) ∧
          Continuous (inClock γ v (Ici 0) X) ∧ (∀ s : ℝ≥0, (s : ℝ) < ζ → 0 < inClock γ v (Ici 0) X s) ∧
          (∀ s : ℝ≥0, ζ ≤ s → inClock γ v (Ici 0) X s = 0) ∧
          SolvesUpTo (coef γ v d) (Real.exp (γ / 2 * x₀)) (β · p) (inClock γ v (Ici 0) X) ζ) :=
  bessel_clock_aux hB hBc hBm hγ hv d x₀

/-- **B1 (a), drift `d ≥ 0`.** The total clock is infinite, and `U` is the Bessel path of dimension `δ ≥ 2` from `e^{γx₀/2}`, driven by a
Brownian motion on the given space. -/
theorem bessel_clock_forward (hB : IsPreBrownianReal B P) (hBc : ∀ ω, Continuous (B · ω)) (hBm : ∀ t, Measurable (B t))
    {γ v d : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hd : 0 ≤ d) (x₀ : ℝ) :
    ∃ β : ℝ≥0 → Ω → ℝ, IsPreBrownianReal β P ∧ (∀ ω, Continuous (β · ω)) ∧ (∀ t, Measurable (β t)) ∧
      ∀ᵐ ω ∂P, Tendsto (clock γ v (Ici 0) (driftPath v d x₀ (B · ω))) atTop atTop ∧
        InteractingSLE.Bessel.IsBesselPath (coef γ v d) (Real.exp (γ / 2 * x₀)) (β · ω)
          (inClock γ v (Ici 0) (driftPath v d x₀ (B · ω))) :=
  bessel_clock_forward_aux hB hBc hBm hγ hv hd x₀

/-- **B1 (c).** Drift `d ≥ 0`, first-hit chart: at the left end the clock is finite and starts at zero, `U → 0` there; the total clock is
infinite; and `U` in the time of the clock is the Bessel process of dimension `δ ≥ 2` from zero. -/
theorem bessel_clock_entrance {γ v d : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hd : 0 ≤ d) :
    ∃ β : ℝ≥0 → TwoSided → ℝ, IsPreBrownianReal β twoSided ∧ (∀ b, Continuous (β · b)) ∧ (∀ t, Measurable (β t)) ∧
      ∀ᵐ b ∂twoSided, (∀ x, IntegrableOn (speed γ v (firstHit v d b)) (Iic x)) ∧
        Tendsto (clock γ v univ (firstHit v d b)) atBot (𝓝 0) ∧ Tendsto (clock γ v univ (firstHit v d b)) atTop atTop ∧
        Tendsto (fun x => Real.exp (γ / 2 * firstHit v d b x)) atBot (𝓝 0) ∧
        InteractingSLE.Bessel.IsBesselPath (coef γ v d) 0 (β · b) (inClock γ v univ (firstHit v d b)) ∧
        ∀ t, inClock γ v univ (firstHit v d b) t = InteractingSLE.Bessel.besselProc (coef γ v d) 0 β t b :=
  bessel_clock_entrance_of (fun _ hm => S04L2.last_passage hv hd hm) hγ hv hd

end MoT.S04B1
