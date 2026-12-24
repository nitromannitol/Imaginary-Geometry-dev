import W2S.StubFaces
import W2S.StubOuter

/-! `stub_lenses` from the statements that are still open: `OuterSuffix`, `SecondFromStub` and the two supplied ones,
`OuterMeasurable` and `FirstGeometry`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

theorem stub_lenses_of_open (hO : OuterSuffix) (hS : SecondFromStub)
    (p : PairParameters) (P : Measure DirectedPair) (hP : OrderedResampling p P) (u : ℝ) (hu : SingleTips P u)
    (n : ℕ) (hM : OuterMeasurable p P u n) (hG : FirstGeometry P) :
    ∃ h : (Curve × Curve) × (ℕ → Curve) → Curve, Measurable h ∧
      ∀ κ : Kernel Curve Curve, IsMarkovKernel κ → Given P Prod.fst Prod.snd (fun A => κ A) →
        ∀ᵐ A ∂P.map Prod.fst, pairComponents p A (κ A) →
          ∃ (lens : ℕ → Lens) (J J' : Set ℕ) (g : (ℕ → Curve) → Curve),
            (∀ m ∈ J ∪ J', (lens m).incident (heldLift A) ((heldLift A).translate 1) ∧ (lens m).scaled) ∧
            InjOn (fun m => (lens m).dom) (J ∪ J') ∧ Disjoint J J' ∧ (J ∪ J').Nonempty ∧ Measurable g ∧
            ∀ᵐ B ∂κ A,
              (stubOuter (u - (n : ℝ)) (A, B)).2
                  = g (J'.piecewise (fun m => lensPart A (lens m) B) (fun _ => default)) ∧
              ∀ ζ : ℕ → Curve, (∀ m ∈ J, ζ m = lensPart A (lens m) B) →
                B = h (stubOuter (u - (n : ℝ)) (A, B), ζ) :=
  stub_lenses_of facesAreLenses (outerFromChords_of hO) hS p P hP u hu n hM hG

end IGBlueprint.E3

#print axioms IGBlueprint.E3.stub_lenses_of_open
