import MoT.S03A3Def
import MoT.S03A1BDef

/-!
# Words for the pieces of Section 3

`AreaGood γ h`, `EdgeGood γ J h`: the *one event*, as a property of ONE field `h`. It holds for almost every field
of the class (`Sk03.A2a_of`, `Sk03.A2b_of`), and from it follow, without any probability, the rule for all continuous additions at once
(`S03A2M.area_add`, `Sk03.A2d_of`) and the rule for all charts at once (`S03A4.area_chart`, `S03A4.edge_chart`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk03

open MoT.Anc

/-- The uniform test estimate of 3.A3 near each point of `U`: `|(h, ψ)| ≤ C A r^{3/2}` for all bumps `ψ` of size `r` and height `A`
in a small disk around the point. -/
def LocTest {U : Window} (h : Fld U) : Prop :=
  ∀ z ∈ points U, ∃ r > 0, ballW z r ≤ U ∧ S03A3.UnifTest (ballW z r) (restrictField (ballW z r) h)

/-- The same near each point of the flat edge `J`, for bumps with support in the open half-disk; their centers may lie on the edge. -/
def EdgeTest {U : Window} (J : Set ℝ) (h : Fld U) : Prop :=
  ∀ x ∈ J, ∃ r > 0, halfBallW x r ≤ U ∧ S03A3.UnifTest (ballW x r) (restrictField (halfBallW x r) h)

/-- **The good event for the area.** `lim`: the averaged approximants `A_j` converge vaguely on `U`. `bands`: "the contributions from
bands of width `2M` around `n_j, 2n_j` tend locally to zero" (field of the same name in `S03A1B.AreaEvent`). `test`: the uniform test
estimate. -/
structure AreaGood (γ : ℝ) {U : Window} (h : Fld U) : Prop where
  lim : QuantumZipper.IsVagueLimitOn (points U) (areaSeq γ h) (qArea γ h)
  bands : ∀ (M : ℝ) (K : Set ℂ), IsCompact K → K ⊆ points U →
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in S03A1B.ends M (2 ^ j), ∫⁻ z in K, ENNReal.ofReal (areaDens γ h s z)) atTop (𝓝 0)
  test : LocTest h

/-- **The good event for the length** on the flat edge `J` of `U`. -/
structure EdgeGood (γ : ℝ) {U : Window} (J : Set ℝ) (h : Fld U) : Prop where
  lim : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ h) (edgeLen γ J h)
  bands : ∀ (M : ℝ) (K : Set ℝ), IsCompact K → K ⊆ J →
    Tendsto (fun j : ℕ => ((2 : ℝ≥0∞) ^ j)⁻¹ * ∫⁻ s in S03A1B.ends M (2 ^ j), ∫⁻ x in K, ENNReal.ofReal (edgeDens γ h s x)) atTop (𝓝 0)
  test : EdgeTest J h

/-- The exponent of the moment of order `q` of the area of a disk of radius `r`: `d q + (b/2) q (1-q)` with `d = 2`, `b = k`. -/
def areaExp (γ q : ℝ) : ℝ := 2 * q + γ ^ 2 / 2 * q * (1 - q)

/-- The same for the length of an interval: `d = 1`, `b = λ² l = k/2`. -/
def lenExp (γ q : ℝ) : ℝ := q + γ ^ 2 / 4 * q * (1 - q)

/-- The similarity `z ↦ a z + b` of the plane. -/
def simil (a b z : ℂ) : ℂ := a * z + b

/-- The marks `p` in the chart `z ↦ a z + b`. -/
def backMarks {n : ℕ} (a b : ℂ) (p : Fin n → ℂ) (i : Fin n) : ℂ := (p i - b) / a

/-- The area off the marks, together with the marks: the input of the rule of Lemma 3.3 for marked fields. -/
def markedArea (γ : ℝ) {n : ℕ} (p : Fin n → ℂ) (h : PlaneField) : (Fin n → ℂ) × Measure ℂ :=
  (p, qArea γ (restrictField (offMarks p) h))

end MoT.Sk03
