import IGBlueprint.BoundaryTips
import IGBlueprint.CounterBands

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 42.2. The fixed target e = ∞ in the initial inward chart and
the unmoved root x = 0 require only legality. In all cases x is
measured from the outward root in the chart with a at infinity. -/
theorem n42_2 (K : ℝ) (w : Word) (U : Region) (a y e : Sph) (f : SphereMap)
    (x : ℝ) (u : BoundaryPlan) (hK : 4 < K) (hw : w.legal)
    (hf : StripChart f U a y) (he : e ∈ frontier half) (hne : e ≠ pt 0)
    (hr : e ≠ pole ∨ x ≠ 0 → w.branching K) (hu : u.strict) :
    tipComparison K w e x u f := by
  sorry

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

/-- 42.3. Only φ is required to be initially admissible. Other
schedules can stop at a threshold, including a threshold at zero. -/
theorem n42_3 (K : ℝ) (w : Word) (A : Set ℝ) (φ : ℝ) (D : ChordDictionary)
    (hK : 4 < K) (hw : w.legal) (ha : A.Countable) (hi : A ⊆ ordinaryAngles)
    (hc : ordinaryAngles ⊆ closure A) (hφ : φ ∈ A)
    (hr : ((w.outerSteps K).word (dual K) 0 φ).ready) (hv : D.valid A)
    (hd : ∀ᵐ h ∂(w.outerSteps K).law,
      D.dense (SwitchState.start (dual K) (w.outerSteps K) 0 h) (dual K) A) :
    (∀ᵐ h ∂(w.outerSteps K).law, firstExhaustion K w A φ D h) ∧
    extraStarts K w A φ D := by
  sorry

end IGBlueprint
