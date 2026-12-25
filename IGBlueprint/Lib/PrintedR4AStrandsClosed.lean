import IGBlueprint.Lib.PrintedR4AStrands
import IGBlueprint.Lib.RingStrands

/-!
# The strands of the singular line are lines in discs, with the lemmas on lines in a ring put in
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N28_2Fin (Co)
namespace IGBlueprint.PrintedIV.R4A

/-- The bound on the crossings of a ring, in the form used for the singular line. -/
theorem crossRing_holds : IGBlueprint.Lib.RingStrands.CrossRing :=
  IGBlueprint.Lib.RingStrands.crossRing

/-- The local joining of lines, in the form used for the singular line. -/
theorem localJoin_holds : IGBlueprint.Lib.RingStrands.LocalJoin :=
  IGBlueprint.Lib.RingStrands.localJoin

/-- The strands of the singular line are lines in discs, without a premise on lines in a ring. -/
theorem strands_are_disc_lines_closed (k α β θ : ℝ) (z u : ℂ) (hk : flowing k) (hα : -chi k < α) (hz : 0 < z.im)
    (b : Steps) (hb : b.valid) (hu : Complex.exp u ∈ points (around hWin z)) :
    let moved : Background := .proper (around hWin z) (fun w => mirrorMean b α β z (w + z))
    ∀ᵐ g ∂moved.law,
      let a := offGraph moved (.flow k α β) u (θ * chi k) g
      ∀ (c : ℂ) (r : ℝ), 0 < r → r < ‖c‖ → closedBall c r ⊆ points moved.U →
        ∀ (j : ℤ) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ r →
          ∃ N : ℕ, ∀ (n : ℕ) (s t : Fin n → ℝ),
            (∀ i, 0 ≤ s i ∧ s i < t i ∧ ‖a.pos (s i) - c‖ = r₁ ∧ ‖a.pos (t i) - c‖ = r₂ ∧
              (∀ q ∈ Ioo (s i) (t i), r₁ < ‖a.pos q - c‖ ∧ ‖a.pos q - c‖ < r₂) ∧
              ∀ q ∈ Icc (s i) (t i),
                a.u q = logBranch c (a.pos q) + (j : ℂ) * (2 * π * Complex.I)) →
            (∀ i i', i ≠ i' → ∀ p ∈ Ioo (s i) (t i), ∀ q ∈ Ioo (s i') (t i'),
              ¬ Co a.pos a.pos p q) →
            n ≤ N :=
  strands_are_disc_lines crossRing_holds localJoin_holds k α β θ z u hk hα hz b hb hu

end IGBlueprint.PrintedIV.R4A
