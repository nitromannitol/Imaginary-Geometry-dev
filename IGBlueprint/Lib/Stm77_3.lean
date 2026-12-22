import IGBlueprint.S77SupportData

/-! The statement of node 77.3 as a proposition, for the files which the file of that node imports. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.Stm

/-- The statement of node 77.3. -/
abbrev n77_3 : Prop :=
  ∀ (q l r : ℝ) (hq : q ∈ Ioo 0 4) (hl : -2 < l) (hr : -2 < r),
    let P := chordal q (.adjacent l r)
    (∀ A, A.Simple → IsChord half (pt 0) pole A → supportAt P A) ∧
    (∀ S T : PrefixStop, S.Valid → T.Valid →
      let R := P.restrict {A | A ∈ S.hits ∧ (A.after (S.cut A)).rev ∈ T.hits ∧
        (twoStopped A S T).1.finish ∈ half ∧ (twoStopped A S T).2.finish ∈ half}
      Conditional R (fun A => twoStopped A S T) (fun A => middleChord A S T) fun z M =>
        ∀ B : Ribbon, B.valid → B.entry = z.1.finish → B.exit = z.2.finish →
          B.outer ⊆ half \ (z.1.trace ∪ z.2.trace) →
          supportAt M B.model ∧
            Equivalent (M.restrict {A | B.confined A}) (B.reference q .bare)) ∧
    ∀ (B : Ribbon) (U I : Region) (w v : Word),
      B.valid → w.legal → v.legal → IsOpen I → trueLanding U I B.model →
      (∀ s t, B.chart (realPt t) ∈ B.endFlanks →
        w.cum s |t| = v.cum s |t|) →
      let E := fun A => B.confined A ∧ trueLanding U I A
      let J := fun z => (inChart B.chart (chordal q z)).restrict {A | E A}
      supportAt (J w) B.model ∧ Equivalent (J w) (J v)

end IGBlueprint.Lib.Stm
