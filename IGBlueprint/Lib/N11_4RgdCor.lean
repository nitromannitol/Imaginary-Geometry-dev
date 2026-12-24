import IGBlueprint.Lib.N11_4RgdDefs

/-! # Node 11.4: the core lemma on Borel families of chords (words)

`ChordFam V g`: the chords `g q`, `q ∈ V`, are good, and word and chart are Borel in `q`, on an analytic set `V` of a standard Borel space.
`Back g z y`: `y` is the path back of the path `z` in the chord `g`: a simple segment of a stage of the word of `g`, with the picture `z`, and after it the chord is good.
`CoreStep`: the pairs `(q, z)` with a path back are an analytic set, the path back is unique and a Borel function of `(q, z)`, and the chords after it are a Borel
family again. So it can be used twice: at the first box (the path `u`), and then at the second box (the arc `m`). -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Rgd
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Rdd2 IGBlueprint.Lib.StrongMarkov

/-- A Borel family of good chords over an analytic set. Outside `V` nothing is asked. -/
structure ChordFam {Q : Type} [MeasurableSpace Q] (V : Set Q) (g : Q → ChordData) : Prop where
  ana : Ana V
  good : ∀ q ∈ V, (g q).good
  word : ∃ v : Q → Word, Measurable v ∧ ∀ q ∈ V, (g q).w = v q
  chart : ∃ f : Q × Sph → Sph, Measurable f ∧ ∀ q ∈ V, EqOn (g q).f (fun x => f (q, x)) (closure half)

/-- `y` is the path back of `z` in the chord `g`. -/
structure Back (g : ChordData) (z y : Curve) : Prop where
  stage : IGBlueprint.Lib.N11_4Gate.StageOf g.w y
  simple : y.Simple
  sub : y.trace ⊆ closure half
  img : N14_4.mapOnTrace (closure half) g.f y = z
  good : (slit g y).good

/-- The points `(q, z)` for which `z` has a path back in `g q`. -/
def backs {Q : Type} (V : Set Q) (g : Q → ChordData) : Set (Q × Curve) := {x | x.1 ∈ V ∧ ∃ y, Back (g x.1) x.2 y}

/-- **The core lemma.** -/
def CoreStep : Prop :=
  ∀ (Q : Type) [MeasurableSpace Q] [StandardBorelSpace Q] (V : Set Q) (g : Q → ChordData), ChordFam V g →
    ∃ b : Q × Curve → Curve, Measurable b ∧ (∀ x ∈ backs V g, ∀ y, Back (g x.1) x.2 y ↔ y = b x) ∧
      ChordFam (backs V g) fun x => slit (g x.1) (b x)

/-- The law of a Borel family is a kernel. -/
def LawStep : Prop :=
  ∀ (k : ℝ), ordinary k → ∀ (Q : Type) [MeasurableSpace Q] [StandardBorelSpace Q] (V : Set Q) (g : Q → ChordData), ChordFam V g →
    ∃ K : Kernel Q Curve, IsFiniteKernel K ∧ ∀ q ∈ V, (g q).law k = K q

/-- The curves which run in the region of a Borel family are an analytic set of pairs. -/
def RunStep : Prop :=
  ∀ (Q : Type) [MeasurableSpace Q] [StandardBorelSpace Q] (V : Set Q) (g : Q → ChordData), ChordFam V g →
    Ana {x : Q × Curve | x.1 ∈ V ∧ x.2.openTrace ⊆ (g x.1).region}

end IGBlueprint.Lib.N11_4Rgd
