import IGBlueprint.HalfRays
import IGBlueprint.S27Arrival
import IGBlueprint.S28Graph

/-! The statement of node 43.2 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 43.2. -/
abbrev n43_2 : Prop :=
  ∀ (k θ : ℝ) (b : Steps) (z : ℂ) (hk : flowing k) (hb : b.valid)
    (hz : z ∈ H),
    let R := halfRay k θ b z
    let c := halfPath k θ b z
    HalfVersion k θ b z R ∧ (∀ᵐ h ∂b.law, Ray.closedAt hWin z (R h) (c h)) ∧
    (∀ U a d f, StripChart f U a d →
      (∀ᵐ h ∂b.law, directedLimit atTop (fun n => (Ray.geometry hWin z (R h) n).map f)
        ((c h).map f)) ∧
      ∀ A : Set ℝ, Disjoint A (b.changes : Set ℝ) → volume A = 0 →
        ∀ᵐ h ∂b.law, f (c h).finish ∉ f '' (realPt '' A)) ∧
    (2 < k → b.level → ∀ᵐ h ∂b.law, (c h).finish ≠ pole)

end IGBlueprint.Lib.Stm
