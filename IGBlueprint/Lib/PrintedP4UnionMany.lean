import IGBlueprint.Lib.PrintedP4UnionLaw

/-!
# The law of the union of several flow lines stopped one after another

Definitions for the statement in `PrintedP4UnionManyThm`. `p` boundary flow lines and `q` interior flow lines of one field `h` in the upper
half plane. Stop number `j` belongs to the line `ξ j`: its time is `σ j` if that is a boundary line
(capacity time) and `ρ j` if it is an interior line (ray time). Each stop is a stopping time of the
past of its own line together with the pieces drawn by the earlier stops. A line may be stopped any
number of times. Given all the pieces and the mean, `h` is a zero boundary GFF off the union of the
traces plus a mean which is harmonic there.

The case `p = q = 1` with one stop for each line is `union_law_joint`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

/-- The piece drawn by stop `j`: the stopping time and the stopped line. -/
def stopRec (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (z : Fin q → ℂ)
    (γ : Fin q → Ω → Ray) (k : ℝ) (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q)
    (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) (j : Fin N) (ω : Ω) :
    (ℝ≥0∞ × (ℝ≥0∞ × (ℚ≥0 → ℂ))) ⊕ (ℝ × (ℚ → ℂ)) :=
  Sum.elim (fun i => .inl (σ j ω, linePast (η i) (ζ i) (σ j ω) ω))
    (fun i => .inr (ρ j ω, rayPast (z i) (γ i) k (θ i) (ρ j ω) ω)) (ξ j)

/-- The closed trace of the piece drawn by stop `j`. -/
def stopTrace (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ)
    (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (j : Fin N) (ω : Ω) : Set ℂ :=
  Sum.elim (fun i => closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω}))
    (fun i =>
      let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
      closure (A.pos '' (A.I ∩ Iic (ρ j ω)))) (ξ j)

/-- The complement in the half plane of all the stopped traces. -/
def manyRest (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ)
    (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ)
    (ω : Ω) : Set ℂ :=
  H \ ⋃ j, stopTrace η z γ k θ ξ σ ρ j ω

/-- Each stop is a stopping time of the past of its line together with the earlier pieces. -/
def AdaptedStops (P : Measure Ω) (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞)
    (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ) (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q)
    (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → ℝ) : Prop :=
  (∀ j i, ξ j = .inl i → ∀ t : ℝ≥0∞, Known P
    (observed (fun ω => ((fun l : {l : Fin N // l < j} => stopRec η ζ z γ k θ ξ σ ρ l.1 ω),
      linePast (η i) (ζ i) t ω))) {ω | σ j ω ≤ t}) ∧
  ∀ j i, ξ j = .inr i → ∀ t : ℝ, Known P
    (observed (fun ω => ((fun l : {l : Fin N // l < j} => stopRec η ζ z γ k θ ξ σ ρ l.1 ω),
      rayPast (z i) (γ i) k (θ i) t ω))) {ω | ρ j ω ≤ t}

end IGBlueprint.PrintedIV
