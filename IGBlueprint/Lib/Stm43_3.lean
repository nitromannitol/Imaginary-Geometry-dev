import IGBlueprint.S43MatchingData
import IGBlueprint.HighCodes

/-! The statement of node 43.3 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 43.3. -/
abbrev n43_3 : Prop :=
  ∀ (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap) (z : ℂ)
    (extra : Finset ℝ) (hK : 8 ≤ K) (hw : w.twoEnded K) (hz : z ∈ H)
    (hb : Bornology.IsBounded (points U)) (hf : StripChart f (onSphere U) a b),
    let P := w.field K
    let j := w.complement K
    j.twoEnded K ∧ HasLawOn P (exchangeSigned K) (j.field K) ∧
    Recovers P id (matchingPair K w z) ∧
    (∀ s : Side, HalfVersion (dual K) s.θ (w.unsigned K) z
      (halfRay (dual K) s.θ (w.unsigned K) z)) ∧
    ∀ᵐ g ∂P, ∀ s : Side,
      let d := atLabel K w z g
      let c := (d.arm s).path.map f
      d.matchesShore s extra ∧ d.exchangesCode s ∧
        c.Simple ∧ c.start = f (pt z) ∧ c.finish ∈ bank f s

end IGBlueprint.Lib.Stm
