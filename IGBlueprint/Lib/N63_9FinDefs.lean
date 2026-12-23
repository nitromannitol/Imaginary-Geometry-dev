import IGBlueprint.LandingCharts
import IGBlueprint.S62CornerData
import IGBlueprint.Lib.N63_7FinDefs

/-!
# Node 63.9: the statement, and the steps

The attempt at one corner is the completion of the same ray with the height lowered by one period (`low`): the integer is one less, so
there is one chord, and it starts at the corner of the attempt. The steps; each stands alone:
* `PosStep`: a landing with a given integer of the window has positive probability;
* `LowStep`: the lowered arrival is a `Twin` of the first one;
* `ChordsStep`: at almost every regular landing the legal chords are simple, avoid the near bank and miss the far corner;
* `MatchStep` (deterministic): the attempt at a corner is the only chord of an arrival;
* `OnceStep`, `TwiceStep` (deterministic): the visits of the landing point by a completed curve with one and with two chords;
* `ApartStep` (deterministic): two chords from the two corners do not give the same curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_9Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Arrival (attempt singleArc singleCompletion)
export IGBlueprint (fiveRootTest)
export IGBlueprint (rootPhysical)
open IGBlueprint.Lib.N62_7Fin (Slit Good nearLen)
open IGBlueprint.Lib.N63_7Fin (Twin)

/-! ### The statement -/

/-- `Arrival.viewed`, `Arrival.chord`, `Arrival.inSlit`, `Arrival.completed`. -/
abbrev viewed := N62_7Fin.viewed N43_3Fin.flip
abbrev chord := N62_7Fin.chord N43_3Fin.flip N47_2Fin.jointGraph
abbrev inSlit := N62_7Fin.inSlit N43_3Fin.flip N47_2Fin.jointGraph
abbrev completed := N62_7Fin.completed N43_3Fin.flip N47_2Fin.jointGraph

/-- **63.9**. -/
def Goal : Prop := ∀ e, 0 < Side.right.rootLaw 5 {h | fiveRootTest e h}

/-! ### The steps -/

/-- An arrival with constant data `c` from `I`, at `K = 5`. -/
abbrev con (c : ℝ) (e : Side) (g : HField) : Arrival := ⟨dual 5, e.θ+π, StepConstant c, Complex.I, g⟩

/-- The constant of the rooted field in the native reading. -/
def c5 : ℝ := Side.right.rootHeight 5 - period (dual 5)

/-- The integer of the event for the color `e`. -/
def ind (e : Side) : ℤ := e.select 2 1

/-- The arrival `con c5 e g` with the height lowered by one period. -/
abbrev low (e : Side) (g : HField) : Arrival := con (c5 - period (dual 5)) e (shift g (-period (dual 5)))

/-- **A landing with the integer of the event has positive probability.** -/
def PosStep : Prop := ∀ e, 0 < (StepConstant c5).law {g | (con c5 e g).marked (ind e)}

/-- What is used about the chords at a landing. -/
structure Chords (a : Arrival) : Prop where
  law : a.jumpLaw
  slit : Slit a.stem a.z a.x a.port a.seam
  good : ∀ j ≤ a.turns, (a.word j).legal → Good (nearLen a j) (chord a j) ∧ realPt (-a.width) ∉ (chord a j).trace

/-- **The chords at almost every regular landing.** -/
def ChordsStep : Prop := ∀ (c : ℝ) (e : Side), ∀ᵐ g ∂(StepConstant c).law, (con c e g).regularHit → Chords (con c e g)

/-- **The lowered arrival** has the same ray, and its field has the law of its data. -/
def LowStep : Prop :=
  HasLawOn (StepConstant c5).law (fun g => shift g (-period (dual 5))) (StepConstant (c5 - period (dual 5))).law ∧
    ∀ e, ∀ᵐ g ∂(StepConstant c5).law, (con c5 e g).regularHit → Twin 1 (con c5 e g) (low e g)

/-- **The attempt at one corner is the only chord** of the twin `b`, whose chosen corner it is. -/
def MatchStep : Prop := ∀ (m : ℤ) (a b : Arrival) (s : Side), Twin m a b → a.b.changes = ∅ → b.b.changes = ∅ →
  a.index = b.index + m → b.index = s.select 1 0 → Slit a.stem a.z a.x a.port a.seam →
    a.singleWord s = b.word 0 ∧ ((b.word 0).legal → singleCompletion a s = completed b)

/-- The completed curve with one chord visits the landing point once. -/
def OnceStep : Prop := ∀ a : Arrival, Slit a.stem a.z a.x a.port a.seam → a.turns = 0 →
  Good (nearLen a 0) (chord a 0) → realPt (-a.width) ∉ (chord a 0).trace → (completed a).visits (realPt a.x) = 1

/-- The completed curve with two chords visits the landing point twice. -/
def TwiceStep : Prop := ∀ a : Arrival, Slit a.stem a.z a.x a.port a.seam → a.turns = 1 →
  (∀ j ≤ 1, Good (nearLen a j) (chord a j)) →
    (inSlit a 0).start = pt 0 ∧ (inSlit a 0).finish = realPt (-a.width) ∧ 2 ≤ (completed a).visits (realPt a.x)

/-- **Chords from the two corners** do not give the same curve. -/
def ApartStep : Prop := ∀ (a : Arrival) (c d : Curve) (r : ℝ), Slit a.stem a.z a.x a.port a.seam →
  Good r c → Good (a.port .right - a.seam) d → realPt (-a.width) ∉ c.trace → realPt (-a.width) ∉ d.trace →
    a.stem.join (c.map (a.place .left)) ≠ a.stem.join (d.map (a.place .right))

end IGBlueprint.Lib.N63_9Fin
