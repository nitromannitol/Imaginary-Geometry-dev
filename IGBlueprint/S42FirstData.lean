import IGBlueprint.BoundaryTips
import IGBlueprint.CounterBands

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def fixedStart (D : ChordDictionary) (A : Set ℝ) (φ : ℝ) :=
  {u ∈ D.programs A | ∃ t v, u = (φ,t)::v}

def firstExhaustion (K : ℝ) (w : Word) (A : Set ℝ) (φ : ℝ)
    (D : ChordDictionary) (h : HField) :=
  let k := dual K
  let q := (graphPath K w (signedIn k h)).map exchange
  let d := SwitchState.start k (w.outerSteps K) 0 h
  ordinaryRanges d k (fixedStart D A φ) = q.trace ∧
    ordinaryRanges d k (D.programs A) = q.trace

/-- Include exactly the countable extra programs in the
boundary-continued clause of the IG I range theorem. -/
def extraStarts (K : ℝ) (w : Word) (A : Set ℝ) (φ : ℝ) (D : ChordDictionary) :=
  let k := dual K
  let b := w.outerSteps K
  ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (h : Ω → HField) (E : History Ω),
    HasLawOn P h b.law → IGHistories k b P h E →
    ∀ C : Set (List InteractingSLE.Instr), C.Countable →
      (∀ p ∈ C, InteractingSLE.IsBoundaryContinuedProgram p) →
      ∀ᵐ x ∂P,
                let d := SwitchState.start k b 0 (h x)
                let L := ordinaryRanges d k (fixedStart D A φ)
                let q := (graphPath K w (signedIn k (h x))).map exchange
                let add := ⋃ p ∈ C, InteractingSLE.ExplState.physSet k b.value b.changes
                  (0,false,p) (fun n => E (0,false,p) n x)
                closure (L ∪ pt '' add) = q.trace

end IGBlueprint
