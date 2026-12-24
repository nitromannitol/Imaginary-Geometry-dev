import IGBlueprint.Lib.PrintedP4NarrowGap
import IGBlueprint.Lib.PrintedP4OneSided

/-!
# IG IV, P4: the words of the one-sided finiteness for several lines

`ChartInAt` and `CollarOneSided`, used in the statement `one_sided_ends_many` and in its proof.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real unitInterval NNReal ENNReal

namespace IGBlueprint.PrintedIV

open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N62_8Fin

/-- A side chart as in `ChartIn`, in which the point of the chart at `g ζ` tends to the centre as `ζ` tends to `ξ`
in `D`. -/
def ChartInAt (c : Passage) (T : Set ℝ) (V : Set ℂ) (g : ℂ → ℂ) (D : Set ℂ) (ξ p : ℂ) (W : Set ℂ) : Prop :=
  ∃ e r₀ r Φ L α ρ, SideChart c e r₀ r Φ L α ρ ∧ MapsTo Φ (halfDisk r) V ∧ r₀ ∈ T ∧ c.pos r₀ = p ∧
    W ⊆ Φ '' halfDisk r ∧ Tendsto (fun ζ => Function.invFunOn Φ (halfDisk r) (g ζ)) (𝓝[D] ξ) (𝓝 0)

/-- Off finitely many points of the unit circle, a conformal map onto `W` runs into `V` and ends on the real line away
from `E` and `J`, or on one side of one passage. -/
def CollarOneSided {p q : ℕ} (A : Fin q → Passage) (TA : Fin q → Set ℝ) (B : Fin p → Passage) (TB : Fin p → Set ℝ)
    (E : Set ℂ) (J : Finset ℝ) (V W : Set ℂ) : Prop :=
  ∀ D : Set ℂ, D = ball 0 1 ∨ D = ball 0 1 \ {0} → ∀ g : ℂ → ℂ, IsConformalBijection g D W →
    ∃ Q : Set ℂ, Q.Finite ∧ ∀ ξ ∈ sphere (0 : ℂ) 1, ξ ∉ Q → ∃ w : ℂ, Tendsto g (𝓝[D] ξ) (𝓝 w) ∧
      ∃ δ > 0, g '' (D ∩ ball ξ δ) ⊆ V ∧
        ((∃ y : ℝ, w = y ∧ w ∉ E ∧ y ∉ J) ∨
          (∃ j, ChartInAt (A j) (TA j) V g D ξ w (g '' (D ∩ ball ξ δ))) ∨
          ∃ i, ChartInAt (B i) (TB i) V g D ξ w (g '' (D ∩ ball ξ δ)))

end IGBlueprint.PrintedIV
