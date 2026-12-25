import MoT.Sk06Def

/-!
# Words for the observation times (piece P2, text §6.2, lines 86 to 102 and 156 to 167)

The times themselves (`obs`, `hit`, `wait`) are words of `Sk06Def`. Here: the trial times made from them, and "is almost surely
equal to a stopping time of `𝒢⁺`".
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P2

open Anc6 Sk06

variable {Ω : Type}

/-- `σ` is almost surely equal to a stopping time of `𝒢⁺`. (The σ-algebra of `Ω` need not be complete, and `σ` may be anything on the null
set where a path of the exploration is not as it should be. If `P` is complete then `σ` itself is a stopping time: `StopAE.stop`.) -/
def StopAE [mΩ : MeasurableSpace Ω] (P : Measure Ω) (𝒢 : Filtration ℝ≥0 mΩ) (σ : Ω → WithTop ℝ≥0) : Prop :=
  ∃ τ, IsStoppingTime (plus P 𝒢) τ ∧ ∀ᵐ ω ∂P, σ ω = τ ω

/-- The **trial times** of the level `r` after the cut `σ`: "perform a trial when the radial coordinate is at least `r` (use immediately if so,
otherwise the first hit). Wait three horizontal units after a trial before looking again." `⊤` if there is no further trial in the gap. -/
def trial (D : ℝ≥0 → Ω → ℝ) (S : ℕ → Ω → ℝ≥0) (H : ℝ≥0 → Ω → Fld quantumStrip) (pos : ℝ≥0 → Ω → ℝ) (r : ℝ)
    (σ : Ω → WithTop ℝ≥0) : ℕ → Ω → WithTop ℝ≥0
  | 0 => hit D S H r σ
  | k + 1 => hit D S H r (wait D S pos 3 (trial D S H pos r σ k))

end MoT.S06P2
