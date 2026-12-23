import IGBlueprint.Lib.N79_1PosPts

/-!
# Step 1a of 79.1: the parts of `IdentStep`

`CodeStep`: the reference chord, up to its exit from the narrow band, is a function `F` of the field in the window.
`StartStep`, `InsideStep`, `OpeningStep`: for the field of the strip, a line of `follows` and the path given by `F` begin together, and
from every end of a common initial piece they go on together; the end is in the open strip or on the inner edge.
`IdentStep` follows from these four, `TubeStep` and `FieldStep` (`N79_1PosIdn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint
open IGBlueprint.Lib.N80_3Fin (RibbonFits)

/-- `F` gives the path of the reference chord, up to its exit from the narrow band, from the field in the window. -/
def Codes (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (T : Tube)
    (F : Fld (bandWin I m η j) → Curve) : Prop :=
  Measurable F ∧ ∀ᵐ x ∂paired p.q T.word, F (T.read p (bandWin I m η j) x.2) = T.path I m η j x.1

/-- The two curves have a common initial piece which ends at time `t` of the first and time `u` of the second, before both ends. -/
def Common (A G : Curve) (t u : ℝ) : Prop := t ∈ Ico (0 : ℝ) 1 ∧ u ∈ Ico (0 : ℝ) 1 ∧ A.part 0 t = G.part 0 u

/-- They have a longer common initial piece. -/
def Further (A G : Curve) (t u : ℝ) : Prop := ∃ t' ∈ Ioc t 1, ∃ u' ∈ Ioc u 1, A.part 0 t' = G.part 0 u'

/-- Part 4.1. The path is a function of the field in the window (4.1, 2.3), it is simple (2.8), and landing is a Borel event of curves. -/
def CodeStep : Prop := ∀ (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ), p.good → I.marked → I.separated →
  I.outer.matched p → 0 < η → RibbonFits I m η → ∀ (j : Bool) (T : Tube), T.fits p I m η j →
    (∃ F, Codes p I m η j T F) ∧ (∀ᵐ x ∂paired p.q T.word, (T.path I m η j x.1).Simple) ∧
      MeasurableSet {A | Lands I m η j A}

/-- The common frame of the next three parts: `Q h A G` for almost every field, every line `A` of the strip and the path `G` in the band. -/
def ForLines (Q : (p : PairParameters) → (I : AnnularCut) → Curve → Curve → Prop) : Prop :=
  ∀ (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ), p.good → I.marked → I.separated →
    I.outer.matched p → 0 < η → RibbonFits I m η → ∀ (j : Bool) (T : Tube), T.fits p I m η j →
      ∀ F, Codes p I m η j T F → ∀ᵐ h ∂I.gaussian p, ∀ A, I.lineBefore p h j A →
        Q p I A (F (stripRead p I j (bandWin I m η j) h))

/-- Part 4.2. They begin together at the mark: `edgeLine` in the half disc against the chord in the chart of the band (4.1). -/
def StartStep : Prop := ForLines fun _ _ A G => Further A G 0 0

/-- Part 4.3. They go on together from a point of the open strip: `localRay` against the chord, after a common piece (4.6, 25.6). -/
def InsideStep : Prop := ForLines fun _ I A G => ∀ t u, 0 < t → 0 < u → Common A G t u → A.run t ∈ I.strip → Further A G t u

/-- Part 4.4. They go on together from a later contact with the inner edge, in the opening of the band: `edgeLine` from a rational height
against the chord, after a common piece (4.6, last clause). For the first line there is no such contact. -/
def OpeningStep : Prop := ForLines fun _ I A G => ∀ t u, 0 < t → 0 < u → Common A G t u → A.run t ∈ I.base → Further A G t u

end IGBlueprint.Lib.N79_1Pos
