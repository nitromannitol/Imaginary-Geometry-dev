import IGBlueprint.S77OrderedData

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

def ribbonsCompatible (B C : Ribbon) (A D : Curve) (j : ℤ) :=
  B.valid ∧ C.valid ∧
    Disjoint B.outer C.outer ∧ Disjoint (B.outer ∪ C.outer) (A.trace ∪ D.trace) ∧
    B.entry = A.finish ∧ B.exit = D.start ∧
    middleTurns ((A.join B.model).join D) (A.join B.model |>.firstTime {B.entry})
      ((A.join B.model).join D |>.firstTime {B.exit}) = j

def inRibbons (B C : Ribbon) (x : DirectedPair) :=
  B.confined (x.1.between B.entry B.exit) ∧ C.confined (x.2.between C.entry C.exit)

def tipFull (B : Ribbon) (R : Region) : Prop :=
  IsOpen B.inner ∧ B.endFlanks ⊆ R ∧
    ∃ ε > 0, ∀ v ∈ ({B.entry, B.exit} : Set Sph), (sBall v ε \ R) ∩ half ⊆ B.inner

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
    B.access f (pt 0) (pt 0) ∧ B.access f pole pole ∧
    ∀ u ∈ closure half \ half, ∀ z, B.chart u ∈ B.endFlanks → B.access f u z →
      ∀ᶠ x in 𝓝[half] z, f x ∈ B.outer

/-- The chord of the word `w` in the chart `f` up to its first visit of `U`, confined to the ribbon, with end in `I`. -/
def Ribbon.stopped (B : Ribbon) (U I : Region) (f : SphereMap) (q : ℝ) (w : Word) : Measure Curve :=
  ((inChart f (chordal q w)).map fun A => A.through U).restrict
    {A | A.start = B.entry ∧ A.openTrace ⊆ B.inner ∪ B.endFlanks ∧ trueLanding U I A}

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

end IGBlueprint
