import IGBlueprint.S54OuterData
import IGBlueprint.Lib.N54_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 54.1. The windows are on the two specified lifts.
The pair may consist of copies. Both orders are allowed. -/
theorem n54_1 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (b : ℝ)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) (hb : 0 < b) :
    ∀ᵐ x ∂P, ∀ (i l : ℤ) (e : Side) (s t v : ℝ × ℝ),
      let a := sheets p (θ 0) (γ x 0) i
      let c := sheets p (θ 1) (γ x 1) l
      let D := e.sign*(c.offset-a.offset)
      let j : PostGate := ⟨a,c,s,t,v⟩
      0 < D → D+b < 2*lp p.q → j.valid → j.reaches p.q b e := by
  exact Lib.N54_1Fin.n54_1 p P θ h γ b hp hk hg hb

end IGBlueprint
