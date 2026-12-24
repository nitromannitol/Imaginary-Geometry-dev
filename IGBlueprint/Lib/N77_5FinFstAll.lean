import IGBlueprint.Lib.N77_5FinFst
import IGBlueprint.Lib.N77_5FinFstCut
import IGBlueprint.Lib.N77_5FinFstChd
import IGBlueprint.Lib.N77_5FinFstRer
import IGBlueprint.Lib.N77_5FinFstLen
import IGBlueprint.Lib.N77_5FinFstKep
import IGBlueprint.Lib.N77_5FinFstRes

/-!
# 77.5: support of the first path given the second one

`support_first`: `support_first_of` with its six steps put in. The three facts about the stubs (geometry, measurability of the retained pair and of the event
`singleEnds`) are hypotheses, because the root of 77.5, which has them, imports this file.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

attribute [-instance] IGBlueprint.curveTopology

namespace IGBlueprint.Lib.N77_5FinFst

open IGBlueprint

/-- **Support of the first path given the second one**, under almost every conditional law. -/
theorem support_first (p : PairParameters) (hp : p.good) (P : Measure DirectedPair) (hP : OrderedResampling p P) (s t : ℝ)
    (hg : ∀ᵐ x ∂P, stubGeometry x.1 ∧ stubGeometry (invertedReverse x.1))
    (hR : AEMeasurable (fun x : DirectedPair => retainedPair x.1 s t) P) (hT : NullMeasurableSet {x : DirectedPair | singleEnds x.1 s t} P)
    (K : Kernel Data DirectedPair) [IsMarkovKernel K]
    (hK : (((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t) ⊗ₘ K) =
      (P.restrict {x | singleEnds x.1 s t}).map fun x => (retainedPair x.1 s t, x)) :
    ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 s t}).map fun x => retainedPair x.1 s t),
      Conditional (K w) Prod.snd Prod.fst fun Y M => ∀ X, keepsStubs w.1 (invertedReverse w.2.1) w.2.2 (X,Y) → supportAt M X :=
  support_first_of cutMeasStep chordStep rerouteStep lensStep keepStep resampleStep p hp P hP s t hg hR hT K hK

end IGBlueprint.Lib.N77_5FinFst
