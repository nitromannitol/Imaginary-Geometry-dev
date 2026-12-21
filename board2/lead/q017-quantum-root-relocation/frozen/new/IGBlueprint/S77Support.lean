import IGBlueprint.S77Ordered

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A ribbon and its buffered enlargement, with the two end
flanks carried in a common marked chart. -/
structure Ribbon where
  inner : Region
  outer : Region
  chart : SphereMap
  entry : Sph
  exit : Sph
  endFlanks : Region
  model : Curve

def Ribbon.valid (B : Ribbon) :=
  ChordChart B.chart B.outer B.entry B.exit ∧
    B.inner ⊆ B.outer ∧ closure B.inner \ B.endFlanks ⊆ B.outer ∧
    B.endFlanks ⊆ frontier B.outer ∧
    B.model.Simple ∧ B.model.start = B.entry ∧ B.model.finish = B.exit ∧
    B.model.openTrace ⊆ B.inner

def Ribbon.confined (B : Ribbon) (A : Curve) :=
  A.start = B.entry ∧ A.finish = B.exit ∧ A.openTrace ⊆ B.inner ∪ B.endFlanks

def Ribbon.reference (B : Ribbon) (q : ℝ) (w : Word) :=
  let M := inChart B.chart (chordal q w)
  M.restrict {A | B.confined A}

def supportAt (P : Measure Curve) (A : Curve) :=
  ∀ ε > 0, Positive P {B | A.fd B < ε}

def middleChord (A : Curve) (S T : PrefixStop) :=
  A.between (S.cut A).finish (T.cut ((A.after (S.cut A)).rev)).finish

def twoStopped (A : Curve) (S T : PrefixStop) :=
  (S.cut A,T.cut ((A.after (S.cut A)).rev))

def trueLanding (B : Region) (I : Region) (A : Curve) :=
  A.finish ∈ I ∧ I ⊆ B ∧ A.firstTime B = 1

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
      supportAt (J w) B.model ∧ Equivalent (J w) (J v) := by
  sorry

def ribbonsCompatible (B C : Ribbon) (A D : Curve) (j : ℤ) :=
  B.valid ∧ C.valid ∧
    Disjoint B.outer C.outer ∧ Disjoint (B.outer ∪ C.outer) (A.trace ∪ D.trace) ∧
    B.entry = A.finish ∧ B.exit = D.start ∧
    middleTurns ((A.join B.model).join D) (A.join B.model |>.firstTime {B.entry})
      ((A.join B.model).join D |>.firstTime {B.exit}) = j

def inRibbons (B C : Ribbon) (x : DirectedPair) :=
  B.confined (x.1.between B.entry B.exit) ∧ C.confined (x.2.between C.entry C.exit)

def twoRibbonSupport (P : Measure DirectedPair) (A D : Curve) (j : ℤ) (q : ℝ) :=
  let admissible := fun (B C : Ribbon) => ribbonsCompatible B C A D j
  (∀ᵐ x ∂P, ∀ B C : Ribbon, admissible B C →
    (x.1.between B.entry B.exit).fd B.model < 1 →
    ∀ ε > 0, Positive P {y | (y.1.between B.entry B.exit).fd B.model < ε ∧
      (y.2.between C.entry C.exit).fd C.model < ε}) ∧
  (∀ B C, admissible B C → Positive P {x | inRibbons B C x} →
    Equivalent ((P.restrict {x | inRibbons B C x}).map
      (fun x => (x.1.between B.entry B.exit,x.2.between C.entry C.exit)))
      ((B.reference q .bare).prod (C.reference q .bare)))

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
