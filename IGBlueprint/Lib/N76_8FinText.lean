import IGBlueprint.S76LimitData

/-!
# Node 76.8: failure of whole-plane reversal above eight: the statement

`Corrected76_8` is the text agreed by both groups, over the definitions of this project: in the last two clauses the walls and the chord are read
from the ground field `sectorField p x` (as in 46.1), and the two pairs of walls are compared after projection to the plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_8Fin

open IGBlueprint

/-- **The agreed statement of node 76.8.** -/
def Corrected76_8 : Prop := ∀ (K ρ μ : ℝ) (_hK : 8 < K) (_hρ : K/2-4 ≤ ρ),
    (∀ r > -2, ∀ b : ℝ, (wpTrace K ρ μ).map invertedReverse ≠ wpTrace K r b) ∧
    (∀ r > -2, ∀ b : ℝ, (∀ᵐ A ∂wpTrace K r b, A ∈ properCurves) →
      ∃ N : Measure ℝ, NormalAt N 0 (4*K/(r+2)^2) ∧
        WeakFor dist atTop
          (fun n : ℕ => (wpTrace K r b).map (fun A =>
            (windingReadout A n-(2*n)*2*K*b/(r+2))/Real.sqrt (2*n))) N) ∧
    let p : Seed := ⟨dual K,(ρ+2)*lam K/lam (dual K)-2,-Real.sqrt K*μ⟩
    let P := wpField p.r
    let F := sectorField p
    let Z := fun x : WPField p.r => wallLines p (sectorWalls p (F x))
    let B := fun x => ((Z x).1.packedLine,(Z x).2.packedLine)
    let T := fun x => (logReverse (B x).2,logReverse (B x).1)
    let pr := fun c : Curve × Curve => (c.1.map expPacked,c.2.map expPacked)
    (P.map (pr ∘ T) = P.map (pr ∘ B)) ∧
    Conditional P T (fun x => logReverse (highStrip K p (F x)))
      (fun z J => ∃ f, occupiedBetween f z.1 z.2 ∧ J = inChart f (chordal K .bare))

end IGBlueprint.Lib.N76_8Fin
