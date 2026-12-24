import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.N77_2FinEnd
import IGBlueprint.Lib.N77_0FinFive
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.Lib.N74_0Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

theorem n74_0 (p : PairParameters) (hp : p.good) (β : ℝ) :
    let M := canonicalPair p β
    let P := wpTrace p.q p.ρ (-β/Real.sqrt p.q)
    Coupling M P P ∧ M.map swapReversed = M ∧
      P.map conjugateCurve = wpTrace p.q p.ρ (β/Real.sqrt p.q) := by
  exact Lib.N74_0Fin.n74_0_of (fun p hp => Lib.N78_Mzk.allNodes.2.2.1 p hp) p hp β

theorem n77_1 (p : PairParameters) (hp : p.good) :
    ProbKernelOn univ (canonicalPair p) ∧
    ∀ P : Measure DirectedPair, OrderedResampling p P ↔
      ∃! η : Measure ℝ, IsProbabilityMeasure η ∧ P = Measure.bind η (canonicalPair p) := by
  exact Lib.N78_Mzk.allNodes.2.2.2.1 p hp

theorem n77_2 (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) :
    ∀ j : Bool, let J := if j then P.map directedReverse else P
      let v := if j then p.swap else p
      (∀ᵐ x ∂J, stubGeometry x.1 ∧ stubGeometry x.2) ∧
      ∀ τ : Curve → ℝ, Measurable τ →
        let N := J.restrict {x | singleTip x.1 (τ x.1)}
        Conditional N Prod.fst Prod.snd (fun A M => prefixProduct v A (τ A) M) := by
  exact Lib.N77_2Fin.corrected p P hp hP

theorem n77_5 (p : PairParameters) (hp : p.good) (P : Measure DirectedPair)
    (hP : OrderedResampling p P) (F : DirectedPair → ℝ) (hf : commonVariable P F) :
    ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
      let R := P.restrict {x | singleEnds x.1 s t}
      Recovers R (fun x => retainedPair x.1 s t) F := by
  exact Lib.N77_0Fin.n77_5_top p hp P hP F hf

end IGBlueprint
