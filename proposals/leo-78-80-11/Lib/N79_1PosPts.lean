import IGBlueprint.S79GaussianData
import IGBlueprint.Lib.N80_3FinPts

/-!
# Step 1a of 79.1 (`crossing_positive`): the parts

Two straight bands from the two marks to the two receivers, disjoint in the annulus (`N80_3Fin.RibbonFits`, `N80_3Fin.landing`: the
same data as in `RibbonStep` of 80.3). Band number `j` (`false` first line, `true` second line) of half width `δ * modulus`:
* `2 * η`: the domain of the reference chord (`Tube`);
* `3 / 2 * η`: the window where fields are compared (`bandWin`);
* `η`: where the line has to stay and to land (`Lands`).

The parts are `BandsStep`, `TubeStep`, `FieldStep`, `IdentStep`, `LandStep`, `TopStep`. Each stands alone.
The assembly is in `N79_1PosAll`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Pos

open IGBlueprint
open IGBlueprint.Lib.N80_3Fin (RibbonFits)

/-! ### The bands -/

/-- Height at which line `j` starts. -/
def mark (I : AnnularCut) (j : Bool) : ℝ := if j then I.force else I.driver

/-- Height at which the middle line of band `j` ends. -/
def goal (I : AnnularCut) (m : Bool → ℝ) (j : Bool) : ℝ := N80_3Fin.landing I m j

/-- What the angle of line `j` adds to the field. -/
def turn (p : PairParameters) (j : Bool) : ℝ := if j then p.d else 0

/-- The points at distance less than `δ * modulus`, measured vertically, from the middle line of band `j`. -/
def near (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (δ : ℝ) : Set ℂ :=
  {w | |w.im - (mark I j + m j * w.re)| < δ * I.modulus}

/-- The open band. -/
def band (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (δ : ℝ) : Set ℂ :=
  {w | w.re ∈ Ioo 0 I.modulus} ∩ near I m j δ

/-- The band with its opening on the inner edge. -/
def mouth (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (δ : ℝ) : Set ℂ :=
  {w | w.re ∈ Ico 0 I.modulus} ∩ near I m j δ

def bandWin (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) : Window := win (band I m j (3 / 2 * η))

/-- The curve goes from the mark to the outer edge inside the band. The first line does not touch the inner edge again, the
second one may touch it in the opening. -/
def Lands (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (A : Curve) : Prop :=
  A.start = I.start j ∧ A.openTrace ⊆ pt '' (if j then mouth I m j η else band I m j η) ∧
    ∃ y : ℝ, A.finish = pt ((I.modulus : ℂ) + y * Complex.I) ∧ |y - goal I m j| ≤ η * I.modulus

/-! ### The reference chord in a band -/

/-- A chart of the band of half width `2 * η`, the argument of its derivative, and a word. -/
structure Tube where
  chart : SphereMap
  arg : ℂ → ℝ
  word : Word

/-- The chart sends 0 to the mark and the pole to the end of the middle line. The word has the heights of the strip on both edges, read
with the angle of line `j` and the direction of the edge, and weight 0 beside the band. -/
def Tube.fits (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (T : Tube) : Prop :=
  ChordChart T.chart (pt '' band I m j (2 * η)) (I.start j) (pt ((I.modulus : ℂ) + goal I m j * Complex.I)) ∧
  Lift H (localCoord T.chart) T.arg ∧ Tendsto T.arg (𝓝[H] 0) (𝓝 (-(π / 2))) ∧ T.word.ready ∧
  ∀ x ∉ T.word.breaks,
    (∀ y : ℝ, T.chart (realPt x) = pt (y * Complex.I) →
      T.word.heights p.q x = I.leftHeight p y + turn p j + chi p.q * (π / 2)) ∧
    (∀ y : ℝ, T.chart (realPt x) = pt ((I.modulus : ℂ) + y * Complex.I) →
      y - fullTurn * (⌊y / fullTurn⌋ : ℤ) ∉ I.rightBank.changes →
        T.word.heights p.q x = I.rightHeight p y + turn p j - chi p.q * (if 0 < x then π / 2 else -(3 * π / 2))) ∧
    (T.chart (realPt x) ∈ I.strip → T.word.heights p.q x = if 0 < x then lam p.q else -lam p.q)

/-- The field of the half-plane, read in the band. -/
def Tube.read (p : PairParameters) (T : Tube) (V : Window) (h : HField) : Fld V :=
  let g := localCoord (InverseOn T.chart half)
  pullAdd V g (fun w => chi p.q * T.arg (g w)) h

/-- The chord in the band, up to the first exit from the narrow band. -/
def Tube.path (T : Tube) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (j : Bool) (c : Curve) : Curve :=
  (c.map T.chart).through (pt '' mouth I m j η)ᶜ

/-- The field of the strip, read in a window with the angle of line `j`. -/
def stripRead (p : PairParameters) (I : AnnularCut) (j : Bool) (V : Window) (h : Fld I.window) : Fld V :=
  shift (I.angularField p h V) (turn p j)

/-- Both fields of the strip, in the two windows. -/
def bothRead (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (h : Fld I.window) :
    Fld (bandWin I m η false) × Fld (bandWin I m η true) :=
  (stripRead p I false _ h, stripRead p I true _ h)

/-- Two independent reference fields, in the two windows. -/
def tubesRead (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ) (T : Bool → Tube)
    (x : (Curve × HField) × (Curve × HField)) : Fld (bandWin I m η false) × Fld (bandWin I m η true) :=
  ((T false).read p _ x.1.2, (T true).read p _ x.2.2)

/-! ### The parts -/

/-- Part 1 (deterministic). There are two bands which end in the receivers and are disjoint in the annulus. -/
def BandsStep : Prop := ∀ (p : PairParameters) (I : AnnularCut), I.marked → I.separated → I.outer.matched p →
  ∃ (m : Bool → ℝ) (η : ℝ), 0 < η ∧ RibbonFits I m η

/-- Part 2 (deterministic). Each band has a chart and a word. -/
def TubeStep : Prop := ∀ (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ), p.good → I.marked → I.separated →
  I.outer.matched p → 0 < η → RibbonFits I m η → ∀ j, ∃ T : Tube, T.fits p I m η j

/-- Part 3, called (a) in the task. The fields of the strip in the two windows against two independent reference fields: the same null
sets one way, and the other way a bound with ONE constant for all cuts with the same outer data, bounded modulus and driver. -/
def FieldStep : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
  ∀ (a b K η : ℝ) (m : Bool → ℝ), 0 < a → a ≤ b → 0 < η → ∃ C : ℝ≥0, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
    I.modulus ∈ Icc a b → |I.driver| ≤ K → RibbonFits I m η → ∀ T : Bool → Tube, (∀ j, (T j).fits p I m η j) →
      Measurable (bothRead p I m η) ∧
      ∀ S, MeasurableSet S →
        let R := ((paired p.q (T false).word).prod (paired p.q (T true).word)) (tubesRead p I m η T ⁻¹' S)
        R ^ 2 ≤ C * I.gaussian p (bothRead p I m η ⁻¹' S) ∧ (R = 0 → I.gaussian p (bothRead p I m η ⁻¹' S) = 0)

/-- The second clause of `linesGiven`: the lines exist up to every level. -/
def LinesExist (p : PairParameters) (I : AnnularCut) : Prop :=
  ∀ (s : Bool) (n : ℕ), 1 / ((n : ℝ) + 1) < I.modulus → ∀ᵐ h ∂I.gaussian p, ∃ A, I.lineBefore p h s A ∧
    (∃ w, A.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
    A.firstTime (pt '' {z : ℂ | z.re = I.modulus - 1 / ((n : ℝ) + 1)}) = 1

/-- Part 4, called (b) in the task. The event "the chord stays in the narrow band and lands" is an event `E` of the field in the window, and
when the field of the strip is in `E`, the line of `follows` is this chord: it stays in the band, lands, and is a graph. -/
def IdentStep : Prop := ∀ (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ), p.good → I.marked → I.separated →
  I.outer.matched p → LinesExist p I → 0 < η → RibbonFits I m η → ∀ (j : Bool) (T : Tube), T.fits p I m η j →
    ∃ E : Set (Fld (bandWin I m η j)), MeasurableSet E ∧
      (∀ᵐ x ∂paired p.q T.word, T.read p (bandWin I m η j) x.2 ∈ E ↔ Lands I m η j (T.path I m η j x.1)) ∧
      ∀ᵐ h ∂I.gaussian p, stripRead p I j (bandWin I m η j) h ∈ E → ∃ A, Lands I m η j A ∧ I.graphAt p h j A

/-- Part 5, called (c) in the task. The reference chord stays in the narrow band and lands with positive probability (77.3, third clause). -/
def LandStep : Prop := ∀ (p : PairParameters) (I : AnnularCut) (m : Bool → ℝ) (η : ℝ), p.good → I.marked → I.separated →
  I.outer.matched p → 0 < η → RibbonFits I m η → ∀ (j : Bool) (T : Tube), T.fits p I m η j →
    paired p.q T.word {x | Lands I m η j (T.path I m η j x.1)} ≠ 0

/-- Part 6, called (d) in the task (topology). Two simple curves which stay in the bands and land form an admissible crossing. -/
def TopStep : Prop := ∀ (I : AnnularCut) (m : Bool → ℝ) (η : ℝ), I.marked → I.separated → 0 < η → RibbonFits I m η →
  ∀ A B : Curve, A.Simple → B.Simple → Lands I m η false A → Lands I m η true B → I.crossing (A, B)

end IGBlueprint.Lib.N79_1Pos
