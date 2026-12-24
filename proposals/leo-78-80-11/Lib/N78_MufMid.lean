import IGBlueprint.Lib.N78_MufTip
import IGBlueprint.Lib.N78_MufTxt
import IGBlueprint.Lib.N78_MkvTxt

/-!
# Node 78.1, `LawStep`: parts (a) and (b)

`Mid`: the lenses of the held path between the tip of the stub and the entrance of the lens `m`. (If the first path is held, the stub plays no role.)
`PlaneLaw`: the redrawn path has independent chords in these lenses, in the lens of the tip a rest of a chord. `LensStep` (a): this follows from (c).
`ChamberStep` (b): the complete chambers of the strip are some of these lenses, read in another chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Muf
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3

open IGBlueprint.Lib.N78_Mok (full)

attribute [-instance] IGBlueprint.curveTopology

/-- The lenses of `A` between the tip of the stub `S` and the entrance of the lens `m`. -/
def Mid (A : Curve) (m : ℕ) (j : Bool) (S : Curve) : Set ℕ :=
  {n ∈ lensIdx A | (heldLift A).packedLine.precedes (lensAt A n).exit (lensAt A m).entry ∧
    (j = true → TipIn A n S ∨ ∃ m₀ ∈ lensIdx A, TipIn A m₀ S ∧ Later A m₀ n)}

/-- The chord of `B` in the lens `n`; in the lens of the tip only the rest after the tip. -/
def fam (A : Curve) (j : Bool) (S : Curve) (n : ℕ) (B : Curve) : Curve :=
  if j = true ∧ TipIn A n S then restT A n S B else lensPart A (lensAt A n) B

/-- Its law. -/
def famLaw (p : PairParameters) (A : Curve) (j : Bool) (S B : Curve) (n : ℕ) : Measure Curve :=
  if j = true ∧ TipIn A n S then tipLaw p A n S B else chordal p.q (movingWord p j)

/-- The redrawn path has independent chords in the lenses between the tip and the lens `m`. -/
def PlaneLaw : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair) [IsProbabilityMeasure P], p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
  ∀ (j : Bool) (k m : ℕ), ∀ᵐ x ∂P, m ∈ lensIdx (pr x j) →
    let S := orderedPrefix x.1 (u - (k : ℝ))
    let κ := redraw P j (u - (k : ℝ)) m (kept j (u - (k : ℝ)) m x)
    (∀ n ∈ Mid (pr x j) m j S, HasLawOn κ (fun y => fam (pr x j) j S n (pr y (!j))) (famLaw p (pr x j) j S (pr x (!j)) n)) ∧
      iIndepFun (fun (n : Mid (pr x j) m j S) (y : DirectedPair) => fam (pr x j) j S n (pr y (!j))) κ

/-- **Part (a).** -/
def LensStep : Prop := TipStep → KeptMeas → PlaneLaw

/-- **Part (b)** (geometry of the charts, and scaling of the chordal laws). -/
def ChamberStep : Prop := ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling p P → ∀ u : ℝ, SingleTips P u →
  ∀ (j : Bool) (k m : ℕ), ∃ G : Set DirectedPair, (∀ᵐ x ∂P, x ∈ G) ∧ ∀ x ∈ G, ∀ (I : AnnularCut) (B : DirectedPair),
    I.stub = orderedPrefix x.1 (u - (k : ℝ)) → I.time = u - (k : ℝ) → I.marked → I.separated → I.stubMark → crossProp I x B → CutHeld p j (I, pr B j) →
    m ∈ lensIdx (pr x j) → ∀ D₀ ∈ I.disks (pr B j) (!j), (closure D₀.U ∩ I.oneEdge).Nonempty →
      I.logPoint (value D₀.enter) = lensGate (pr x j) m →
        let S := orderedPrefix x.1 (u - (k : ℝ))
        ∃ n : full I (pr B j) (!j) → ℕ, Function.Injective n ∧ (∀ D, n D ∈ Mid (pr x j) m j S) ∧ ∀ D, ∃ ψ : Curve → Curve, Measurable ψ ∧
          (famLaw p (pr x j) j S (pr x (!j)) (n D)).map ψ = inChart D.1.chart (chordal p.q (I.word p (!j) (pr B j) D.1)) ∧
          ∀ y ∈ G, kept j (u - (k : ℝ)) m y = kept j (u - (k : ℝ)) m x → ∀ B' : DirectedPair, crossProp I y B' → pr B' j = pr B j →
            D.1.piece (pr B' (!j)) = ψ (fam (pr x j) j S (n D) (pr y (!j)))

end IGBlueprint.Lib.N78_Muf
