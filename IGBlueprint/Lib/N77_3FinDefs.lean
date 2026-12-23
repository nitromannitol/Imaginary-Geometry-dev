import IGBlueprint.Lib.Stm77_3
import IGBlueprint.S77SupportData

/-!
# Node 77.3: the clauses as separate statements

`First`, `Second`, `Third` are the three clauses of 77.3 exactly as typed (`n77_3_iff`).

* `First` is proved in `N77_3FinFirst.lean` (`first`).
* `Second` is false for all weights at which the chord misses the real line (`N77_3FinFalse.second_false`):
  the ribbons are chosen after the conditional law, and they may be cusps at the tips.
* `SecondFix` is the smallest correction: the inner part is open and contains a full neighbourhood of both tips in
  the domain, and the free flanks belong to the two retained paths.
* `Third` is empty, since no path lands for the first time in a set which is open in the sphere
  (`N77_3FinThird.third`).
* `thirdClause` is the corrected third clause in the form agreed with the other group: the receiving set is relatively
  open in the frontier, the path is stopped at its first visit of `U`, and the ribbon may be read in two disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N77_3Fin

open IGBlueprint

/-- The first clause: support of the chord along every simple path from the start to the target. -/
def First (q l r : ℝ) : Prop :=
  ∀ A : Curve, A.Simple → IsChord half (pt 0) pole A → supportAt (chordal q (.adjacent l r)) A

/-- The chords which both rules cut at interior points. -/
def cutEvent (S T : PrefixStop) : Set Curve :=
  {A | A ∈ S.hits ∧ (A.after (S.cut A)).rev ∈ T.hits ∧
    (twoStopped A S T).1.finish ∈ half ∧ (twoStopped A S T).2.finish ∈ half}

/-- The comparison of the middle law on one ribbon, for the retained pair `z`. -/
def compares (q : ℝ) (M : Measure Curve) (B : Ribbon) : Prop :=
  supportAt M B.model ∧ Equivalent (M.restrict {A | B.confined A}) (B.reference q .bare)

/-- The second clause as typed. -/
def Second (q l r : ℝ) : Prop :=
  ∀ S T : PrefixStop, S.Valid → T.Valid →
    Conditional ((chordal q (.adjacent l r)).restrict (cutEvent S T)) (fun A => twoStopped A S T)
      (fun A => middleChord A S T) fun z M =>
        ∀ B : Ribbon, B.valid → B.entry = z.1.finish → B.exit = z.2.finish →
          B.outer ⊆ half \ (z.1.trace ∪ z.2.trace) → compares q M B

/-- **The ribbon is a full neighbourhood of both tips**, off the retained paths `R`, and it may touch only `R`. -/
def tipFull (B : Ribbon) (R : Region) : Prop :=
  IsOpen B.inner ∧ B.endFlanks ⊆ R ∧
    ∃ ε > 0, ∀ v ∈ ({B.entry, B.exit} : Set Sph), (sBall v ε \ R) ∩ half ⊆ B.inner

/-- The corrected second clause: the typed text with the hypothesis `tipFull`. -/
def SecondFix (q l r : ℝ) : Prop :=
  ∀ S T : PrefixStop, S.Valid → T.Valid →
    Conditional ((chordal q (.adjacent l r)).restrict (cutEvent S T)) (fun A => twoStopped A S T)
      (fun A => middleChord A S T) fun z M =>
        ∀ B : Ribbon, B.valid → tipFull B (z.1.trace ∪ z.2.trace) → B.entry = z.1.finish →
          B.exit = z.2.finish → B.outer ⊆ half \ (z.1.trace ∪ z.2.trace) → compares q M B

/-- The third clause as typed. -/
def Third (q : ℝ) : Prop :=
  ∀ (B : Ribbon) (U I : Region) (w v : Word),
    B.valid → w.legal → v.legal → IsOpen I → trueLanding U I B.model →
    (∀ s t, B.chart (realPt t) ∈ B.endFlanks → w.cum s |t| = v.cum s |t|) →
    let E := fun A => B.confined A ∧ trueLanding U I A
    let J := fun z => (inChart B.chart (chordal q z)).restrict {A | E A}
    supportAt (J w) B.model ∧ Equivalent (J w) (J v)

/-! ### The third clause in the wide form

The same ribbon is compared in two disks. The names are those of the common text of 23 December; the ribbon is written as an
argument, so that they do not clash with the names in the shared file after a merge. -/

/-- **The ribbon is full at both ends of its outer part**: the inner part is open and contains a neighbourhood of
both ends in the chart, and the model goes from the marked access of the entry to the marked access of the exit. -/
def endsFull (B : Ribbon) : Prop :=
  IsOpen B.inner ∧ (∀ᶠ u in 𝓝[half] (pt 0) ⊔ 𝓝[half] pole, B.chart u ∈ B.inner) ∧
    ∃ c : Curve, c.Simple ∧ IsChord half (pt 0) pole c ∧ c.map B.chart = B.model

/-- `z` is the place, in the chart `f` of a larger disk, of the boundary access which `B.chart` reads at `u`. -/
def Ribbon.access (B : Ribbon) (f : SphereMap) (u z : Sph) : Prop :=
  Tendsto (InverseOn f half ∘ B.chart) (𝓝[half] u) (𝓝 z)

/-- The disk `G` with chart `f` contains the disk of the ribbon and has the same two ends. Near the flanks nothing of
`G` is missing in `B.outer`. -/
def Ribbon.sitsIn (B : Ribbon) (f : SphereMap) (G : Region) : Prop :=
  ChordChart f G B.entry B.exit ∧ B.outer ⊆ G ∧
    Ribbon.access B f (pt 0) (pt 0) ∧ Ribbon.access B f pole pole ∧
    ∀ u ∈ closure half \ half, ∀ z, B.chart u ∈ B.endFlanks → Ribbon.access B f u z →
      ∀ᶠ x in 𝓝[half] z, f x ∈ B.outer

/-- The chord of the word `w` in the chart `f` up to its first visit of `U`, confined to the ribbon, with end in `I`. -/
def Ribbon.stopped (B : Ribbon) (U I : Region) (f : SphereMap) (q : ℝ) (w : Word) : Measure Curve :=
  ((inChart f (chordal q w)).map fun A => A.through U).restrict
    {A | A.start = B.entry ∧ A.openTrace ⊆ B.inner ∪ B.endFlanks ∧ trueLanding U I A}

/-- The third clause, corrected, for two disks. -/
def thirdClause (q : ℝ) : Prop :=
  ∀ (B : Ribbon) (G U I : Region) (f : SphereMap) (w v : Word),
    B.valid → endsFull B → Ribbon.sitsIn B f G → w.ready → v.ready →
    IsClosed U → Disjoint U G → (∃ O, IsOpen O ∧ I = O ∩ U ∩ frontier G) → trueLanding U I B.model →
    (∀ᶠ r : ℝ in atTop, ∀ s : Side, B.chart (realPt (s.sign * r)) ∈ U ∨ -2 < w.cum s r) →
    (∀ (s : Side) (r t : ℝ), 0 ≤ r → 0 ≤ t → B.chart (realPt (s.sign * r)) ∈ B.endFlanks →
      Ribbon.access B f (realPt (s.sign * r)) (realPt (s.sign * t)) → crit q < w.cum s r ∧ w.cum s r = v.cum s t) →
    supportAt (Ribbon.stopped B U I B.chart q w) B.model ∧
      Equivalent (Ribbon.stopped B U I B.chart q w) (Ribbon.stopped B U I f q v)

/-- 77.3 is the conjunction of its three clauses. -/
theorem n77_3_iff : IGBlueprint.Lib.Stm.n77_3 ↔
    ∀ (q l r : ℝ), q ∈ Ioo 0 4 → -2 < l → -2 < r → First q l r ∧ Second q l r ∧ Third q := Iff.rfl

end IGBlueprint.Lib.N77_3Fin
