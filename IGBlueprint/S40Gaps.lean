import IGBlueprint.SectorGaps
import IGBlueprint.Lib.N40_4Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 40.4. The lower wall is on the positive real side. Conditional
independence refers to fields in distinct open components, and the
ordinary comparison includes its actual ordered stopping prefixes. -/
theorem n40_4 (K : ℝ) (p : Seed) (C : Set StrictPlan) (hp : p.sector K)
    (hc : C.Countable) (hv : ∀ u ∈ C, u.valid) :
    let k := p.q
    let X := sectorField p
    let W := sectorWalls p ∘ X
    (∀ θ ∈ strictAngles,
      let a := (gapHeights k).word k 0 θ
      a.ready ∧ ∀ e, ∀ v : ℝ, 0 ≤ v → a.cum e v = (gapWeights k θ).cum e v) ∧
    (∀ᵐ h ∂wpField p.r, sectorShape K p (W h) ∧
      ∀ u ∈ C, visitsGaps p (W h) (u.line p (X h)).packedLine) ∧
    Conditional (wpField p.r) W X (gapGraphs p C) := by
  exact Lib.N40_4Fin.n40_4_rep K p C hp hc hv

end IGBlueprint
