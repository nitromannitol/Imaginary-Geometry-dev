import IGBlueprint.S60ShoreData
import IGBlueprint.Lib.N49_3FinDefs
import IGBlueprint.Lib.N47_2FinDefs

/-!
# Node 60.2: the statement and the steps

`Statement` is 60.2. None of 47.2, 58.1, 60.1 is used. What is used of the random path is `N49_3Fin.Run` and its starting point.

The proof. `γ` is the radial path up to the fusion, `θ` a continuous logarithm of `γ`.
* `ChordStep` (plane): a path without a chord of length `1` and without a chord of length `m` has no chord of length `m+1`.
* `TurnStep` (plane): while no earlier piece of `γ` separates `0` from a far point, `θ` is a function of the point of the path. At the end
  the whole path separates; so the end was visited before, with another value of `θ`. By `ChordStep` the two values differ by one turn.
* `SepStep` (radial flow): the full fusion is the first time at which the path separates `0` from the exterior of the disc.
* `LiftStep`: from the logarithm to the lift in the cover, in the clock of the lift, and to `oneTurn`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N60_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (radialTarget)
export IGBlueprint.Fusion (old birthTimes rPlus rMinus oneTurn)

/-! ### The statement -/

section Rep

/-- **60.2.** -/
def Statement : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K)
    (_hw : w.branching K) (_hu : u ∈ H),
    ∀ᵐ g ∂w.field K, oneTurn (fusedAt K w g u)

end Rep

/-! ### The steps -/

/-- **Chords of a plane path.** -/
def ChordStep : Prop := ∀ (L : ℝ → ℂ) (m : ℤ), ContinuousOn L (Icc 0 1) → 0 < m →
  (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, L s + 1 ≠ L s') → (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, L s + m ≠ L s') →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, L s + (m + 1) ≠ L s'

/-- What the logarithm `θ` does at the closing time of the path `γ`. -/
structure Turn (γ θ : ℝ → ℂ) : Prop where
  same : ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1, γ s = γ s' → θ s = θ s'
  ends : ∃ s ∈ Ico (0 : ℝ) 1, γ s = γ 1 ∧ (θ 1 = θ s + 2 * π * Complex.I ∨ θ 1 = θ s - 2 * π * Complex.I)

/-- **One turn at the first separation.** -/
def TurnStep : Prop := ∀ γ θ : ℝ → ℂ, ContinuousOn θ (Icc 0 1) → (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (θ t) = γ t) →
  (∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 1) → (∀ s ∈ Ico (0 : ℝ) 1, (2 : ℂ) ∈ connectedComponentIn (γ '' Icc 0 s)ᶜ 0) →
  (2 : ℂ) ∉ connectedComponentIn (γ '' Icc 0 1)ᶜ 0 → Turn γ θ

/-- **The full fusion is the first separation.** -/
def SepStep : Prop := ∀ (a : CircleWord) (r : Radial), N49_3Fin.Run a r → 0 < r.firstFull a ∧
  (∀ s < r.firstFull a, (2 : ℂ) ∈ connectedComponentIn (r.tip '' Icc 0 s)ᶜ 0) ∧
  (2 : ℂ) ∉ connectedComponentIn (r.tip '' Icc 0 (r.firstFull a))ᶜ 0

/-- **From the logarithm to the cover.** -/
def LiftStep : Prop := ∀ d : Fusion, d.u ∈ H → N47_2Fin.Whole (Fusion.r d) → (Fusion.r d).tip 0 = cis (2 * d.u.arg) →
  (∀ t, ‖(Fusion.r d).tip t‖ ≤ 1) → (∀ t, (Fusion.r d).tip t ≠ 0) →
  (∀ θ : ℝ → ℂ, ContinuousOn θ (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, Complex.exp (θ t) = (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal) →
      Turn (fun t => (Fusion.r d).tip ((Fusion.time d : ℝ) * t).toNNReal) θ) → oneTurn d

/-- **The random path**, with its starting point. -/
def PathStep : Prop := N49_3Fin.DiskLaw → ∀ (K : ℝ) (w : Word), narrow K → w.branching K → ∀ u ∈ H, ∀ᵐ g ∂w.field K,
  N49_3Fin.Run (w.circular K u) (radialTarget K w u g) ∧ (radialTarget K w u g).W 0 = 2 * u.arg

end IGBlueprint.Lib.N60_2Fin
