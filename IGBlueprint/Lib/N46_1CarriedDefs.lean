import IGBlueprint.S19
import IGBlueprint.S43Landing
import IGBlueprint.S43Matching
import IGBlueprint.Lib.N46_1BandDefs
import IGBlueprint.Lib.N46_1DiskGood
import IGBlueprint.Lib.N46_1ArmsLoop
import IGBlueprint.Lib.N43_1FinPull

/-!
# 46.1, the words of the transport of the arms

Line codes of the chart field and of the plane field, and what the transport of the two arms has to give. The
pieces are in the sub-root `tasks/46.1/CarriedRoot.lean`; words first drafted by w1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N46_1

open IGBlueprint
open IGBlueprint.Lib.N43_1Fin (codeO Pair Basis)

/-! ### Words -/

/-- The disk field of the lens chart (as in `ChartRoot.lean`). -/
def chartField (K : ℝ) (p : Seed) (h : PlaneField) : HField :=
  signedIn (dual K) (shift ((stripLens p h).field p 0 h) (π * chi (dual K)))

/-- The affine map of the half plane which takes `I` to `z`. -/
def affH (z w : ℂ) : ℂ := (z.im : ℂ) * w + (z.re : ℂ)

/-- The chart code from `z` of the line of `-g` of the side `s`, read in the windows placed at `I`. -/
def chartCode (K : ℝ) (s : Side) (z : ℂ) (W O : Window) (g : HField) : Curve :=
  (codeO (.flow (dual K) 0 0) Complex.I (s.θ * chi (dual K)) W O
    (restrictField O (pullAdd hWin (affH z) (fun _ => 0) (-g)))).map (atInfinity (affH z))

/-- The half plane map of a lens, in the plane of the field. -/
def lensMap (l : Lens) (v : ℂ) : ℂ := l.project (-v⁻¹)

/-- The point of the half plane which the lens map takes to `e^u`. -/
def chartPoint (l : Lens) (u : ℂ) : ℂ := Function.invFunOn (lensMap l) H (Complex.exp u)

/-- The logarithm on the plane image of a lens. -/
def sheetLog (l : Lens) (v : ℂ) : ℂ := l.liftMap (Function.invFunOn l.project H v)

/-- The plane image of a lens. -/
def planeWindow (l : Lens) : Window := win (l.project '' H)

/-- The plane field with its two singular terms, on the plane image of the lens. -/
def planeSide (p : Seed) (l : Lens) (h : PlaneField) : Fld (planeWindow l) :=
  restrictField (planeWindow l) h +
    regular (planeWindow l) (fun v => -p.A * (sheetLog l v).im - p.b * (sheetLog l v).re)

/-- The line code of the plane field from `e^u` of the side `s`. -/
def planeCode (p : Seed) (l : Lens) (u : ℂ) (h : PlaneField) (s : Side) (W O : Window) : Curve :=
  codeO (.flow p.q 0 0) (Complex.exp u) (s.θ * chi p.q) W O (restrictField O (planeSide p l h))

/-- The arm of the side `s` of the matching pair of the critical pair at `z`. -/
def armPath (K : ℝ) (s : Side) (z : ℂ) (g : HField) : Curve :=
  (s.select (matchingPair K (criticalPair K) z g).1 (matchingPair K (criticalPair K) z g).2).path

/-- The disk picture at `z` whose two curves carry all chart codes of the family `U`. -/
def CodedPicture (K : ℝ) (U : ℕ → Window × Window) (z : ℂ) (g : HField) (c : Curve) : Prop :=
  ∃ L R : Curve, ChartPicture z c L R ∧
    ∀ j, (chartCode K .left z (U j).1 (U j).2 g).trace ⊆ L.trace ∧
      (chartCode K .right z (U j).1 (U j).2 g).trace ⊆ R.trace

/-- What the transport gives: the disk picture at the point over `u`, whose curves are the regular arms up to their
first contact with the walls. -/
def DiskArms (K : ℝ) (p : Seed) (u : ℂ) (h : PlaneField) : Prop :=
  ∀ z ∈ H, ((stripLens p h).chart ∘ exchange) (pt z) = packed u →
    ∃ L R : Curve, ChartPicture z (chartChord K p h) L R ∧
      (∃ T : ℝ, ChartSide ((stripLens p h).chart ∘ exchange) p (sectorWalls p h)
        (regularArms p h u).1 (wallLines p (sectorWalls p h)).1 L T) ∧
      (∃ T : ℝ, ChartSide ((stripLens p h).chart ∘ exchange) p (sectorWalls p h)
        (regularArms p h u).2 (wallLines p (sectorWalls p h)).2 R T)

end IGBlueprint.Lib.N46_1
