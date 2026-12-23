import IGBlueprint.S76LimitData
import IGBlueprint.Lib.N75_0FinDefs

/-!
 # Node 76.9 (corrected): sign of the logarithmic singularity

The blueprint has one mark: "Write `v,w` for the continuous force and driver angles, `θ = w - v ∈ [0,2π]`", with `ρ = 2 - κ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_9Fin

open IGBlueprint

/-- **Corrected node 76.9.** The only change to `IGBlueprint.n76_9` is the pair of hypotheses `a.ordered → a.data.length = 1 →` in the third clause. -/
def Corrected : Prop := ∀ (p : Seed), p.good → p.q < 4 →
    (∀ᵐ e ∂p.rayLaw, ∀ θ, e.physicalArg θ →
      Tendsto (fun R => θ (e.firstRadius R)/Real.log R) atTop
        (𝓝 (-(2*Real.sqrt p.q*p.b)/(p.ρ+2))) ∧
      -(2*Real.sqrt p.q*p.b)/(p.ρ+2) = -p.b/(chi p.q+p.A)) ∧
    (p.b ≠ 0 → wpTrace p.q p.ρ p.μ ≠ wpTrace p.q p.ρ (-p.μ)) ∧
    ∀ (a : CircleWord) (z : ℝ≥0),
      a.ordered → a.data.length = 1 → a.total = 2-p.q → 0 < z →
      let R := radial p.q 0 a
      let m := fun (X : Radial) (t : ℝ≥0) =>
        -(X.W t-X.V 0 t)/Real.sqrt p.q - chi p.q*X.V 0 t
      let f := fun X => Real.exp (-p.b*(m X z-m X 0)-p.b^2*z/2)
      HasLawOn (weight R f) (fun X => X.past z)
        ((radial p.q (p.b/Real.sqrt p.q) a).map (fun X => X.past z))

end IGBlueprint.Lib.N76_9Fin
