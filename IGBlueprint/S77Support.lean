import IGBlueprint.S77SupportData
import IGBlueprint.Lib.N77_3FinSuh

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- The first two comparisons are in the actual open remaining
component. At a terminal boundary interval use first landing
and require the unchanged real data on the shared flanks. -/
theorem n77_3 (q l r : ℝ) (hq : q ∈ Ioo 0 4) (hl : -2 < l) (hr : -2 < r) :
    let P := chordal q (.adjacent l r)
    (∀ A, A.Simple → IsChord half (pt 0) pole A → supportAt P A) ∧
    (∀ S T : PrefixStop, S.Valid → T.Valid →
      let R := P.restrict {A | A ∈ S.hits ∧ (A.after (S.cut A)).rev ∈ T.hits ∧
        (twoStopped A S T).1.finish ∈ half ∧ (twoStopped A S T).2.finish ∈ half}
      Conditional R (fun A => twoStopped A S T) (fun A => middleChord A S T) fun z M =>
        ∀ B : Ribbon, B.valid → tipFull B (z.1.trace ∪ z.2.trace) → B.entry = z.1.finish → B.exit = z.2.finish →
          B.outer ⊆ half \ (z.1.trace ∪ z.2.trace) →
          supportAt M B.model ∧
            Equivalent (M.restrict {A | B.confined A}) (B.reference q .bare)) ∧
    ∀ (B : Ribbon) (G U I : Region) (f : SphereMap) (w v : Word),
      B.valid → endsFull B → B.sitsIn f G → w.ready → v.ready →
      IsClosed U → Disjoint U G → (∃ O, IsOpen O ∧ I = O ∩ U ∩ frontier G) → trueLanding U I B.model →
      (∀ᶠ r : ℝ in atTop, ∀ s : Side, B.chart (realPt (s.sign * r)) ∈ U ∨ -2 < w.cum s r) →
      (∀ (s : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → B.chart (realPt (s.sign * r)) ∈ B.endFlanks →
        B.access f (realPt (s.sign * r)) (realPt (s.sign * t)) → crit q < w.cum s r ∧ w.cum s r = v.cum s t) →
      supportAt (B.stopped U I B.chart q w) B.model ∧
        Equivalent (B.stopped U I B.chart q w) (B.stopped U I f q v) := by
  exact Lib.N77_3Fin.corrected q l r hq hl hr

theorem n77_4 (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (p : PairParameters)
    (hp : p.good) (hP : IsProbabilityMeasure P)
    (h : twoRibbonSupport P A D j p.q)
    (hS : ∀ᵐ x ∂P, A.Prefix x.1 ∧ D.rev.Prefix x.1.rev ∧
      middleTurns x.1 (x.1.firstTime {A.finish}) (x.1.firstTime {D.start}) = j ∧
      orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x) :
    (∀ F, commonVariable P F → ∃ c, ∀ᵐ x ∂P, F x = c) ∧
      ∀ B C, ribbonsCompatible B C A D j → Positive P {x | inRibbons B C x} := by
  sorry

end IGBlueprint
