import MoT.LevConeDef

/-! # Definitions and lemmas for `LevRecord` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- `𝔘[Φ] = ∫ Φ(ω,T) P(dω) dℓ_*(T)`, as an integral in the label. -/
def potInt (P : Measure Ω) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Φ : Ω → ℝ≥0 → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ ω, ∫⁻ v, Φ ω (invR (path ℓ ω) v) ∂leb ∂P

/-- `E(u) = A(Z_{T-u} - Z_T)`, `0 ≤ u ≤ T`; constant for `u ≥ T`. -/
def backPath (σ ρ : ℝ) (z : ℝ≥0 → ℝ × ℝ) (T u : ℝ≥0) : ℂ := whiten σ ρ (z (T - u) - z T)

/-- `U(y) = ∫_0^∞ f_t(y) dt = (2/π) h(y) / |y|^{2p}`. -/
def potDens (p : ℝ) (y : ℂ) : ℝ := 2 / π * harm p y / ‖y‖ ^ (2 * p)

section Statements

variable {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- What is seen of a path `e` with lifetime `T` and side length `l` through finitely many windows `[a_i,b_i]`: the two numbers, and for
each window with `b_i < T` the path on it (the zero path otherwise; the case is known from `T`). -/
def seen {n : ℕ} (a b : Fin n → ℝ≥0) (l : ℝ) (T : ℝ≥0) (e : ℝ≥0 → ℂ) : ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ)) :=
  (l, T, fun i => if b i < T then window e (a i) (b i - a i) else 0)

/-- The weight `e^{-X} Y 1{Y > R}` of `ℙ°( · | Y > R)`, not normalized. -/
def tilt (R : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ := if R < -z.2 then ENNReal.ofReal (Real.exp z.1 * -z.2) else 0

/-- The unnormalized probability of `A` under `ℙ°( · ; Y > R)` for the scaled data `l = Y/R`, `T' = T/R²`, `E'(u) = E(R²u)/R`. -/
def scaledMass {n : ℕ} (P : Measure Ω) (σ ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (a b : Fin n → ℝ≥0) (R : ℝ≥0)
    (A : Set (ℝ × ℝ≥0 × (Fin n → C(ℝ≥0, ℂ)))) : ℝ≥0∞ :=
  potInt P ℓ fun ω T => tilt R (Z T ω) *
    A.indicator 1 (seen a b (-(Z T ω).2 / R) (T / R ^ 2) fun u => backPath σ ρ (path Z ω) T (R ^ 2 * u) / (R : ℝ))

end Statements

end MoT.Lev
