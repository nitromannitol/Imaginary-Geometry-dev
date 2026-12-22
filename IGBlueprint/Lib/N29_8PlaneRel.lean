import IGBlueprint.Lib.N29_8PlaneFib
import IGBlueprint.Lib.N29_2CanonicalLine
import IGBlueprint.Lib.N27_1Q2Map
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.N29_8GeoRun

/-!
# Node 29.8, from the plane to the fibres: a code for the lenses

`Code`: a map of the half-plane, a lift of its derivative, two log lines, a path and its clock. `Rel n j k a b c`:
the code `c` belongs to the lens of the ray `a` which contains the point `n` of a dense set and whose projection
contains the point `j` of `planeList` as the first one. The integer `k` fixes the lift of the derivative. The marks
of the lens are fixed by the path of the second ray `b`. All conditions are Borel, and they fix the lens
(`N29_8PlaneUniq`), so that no measurable choice of lenses is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N29_8Plane
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N29_5Fin
  IGBlueprint.Lib.N29_7Fin

/-! ### The space of codes -/

/-- The half-plane as a space. -/
abbrev Hs := {z : ℂ // z ∈ H}

theorem isOpen_Hp : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

instance : LocallyCompactSpace Hs := isOpen_Hp.isOpenEmbedding_subtypeVal.locallyCompactSpace
instance : Nonempty Hs := ⟨⟨Complex.I, by show 0 < Complex.I.im; simp⟩⟩
instance : PolishSpace C(Hs, ℂ) := LQGMetric.polishSpace_continuousMap _ _
instance : PolishSpace C(Hs, ℝ) := LQGMetric.polishSpace_continuousMap _ _
instance : PolishSpace C(ℝ, ℂ) := LQGMetric.polishSpace_continuousMap _ _
instance : PolishSpace C(unitInterval, ℝ) := LQGMetric.polishSpace_continuousMap _ _
instance : PolishSpace RawCurve := by
  let _ := CurveBorel.sphMetric
  have := CurveBorel.sph_secondCountable
  exact inferInstance

/-- A map of the half-plane, a lift of its derivative, the two log lines, a path and its clock. -/
structure Code where
  F : C(Hs, ℂ)
  A : C(Hs, ℝ)
  L : C(ℝ, ℂ)
  M : C(ℝ, ℂ)
  r : RawCurve
  χ : C(unitInterval, ℝ)

/-- The space of codes as a product. -/
abbrev Cd := (C(Hs, ℂ) × C(Hs, ℝ)) × (C(ℝ, ℂ) × C(ℝ, ℂ)) × RawCurve × C(unitInterval, ℝ)

def toCode (c : Cd) : Code := ⟨c.1.1, c.1.2, c.2.1.1, c.2.1.2, c.2.2.1, c.2.2.2⟩

/-- The map on the plane, zero off the half-plane. -/
def ext0 {E : Type} [Zero E] (f : Hs → E) (z : ℂ) : E := open Classical in if h : z ∈ H then f ⟨z, h⟩ else 0

theorem ext0_eq {E : Type} [Zero E] (f : Hs → E) {z : ℂ} (h : z ∈ H) : ext0 f z = f ⟨z, h⟩ := dite_eq_left h

/-- The point with imaginary part one. -/
def base : Hs := ⟨Complex.I, by show 0 < Complex.I.im; simp⟩

/-- The point `z` moved to the right. -/
def right (z : Hs) (n : ℕ) : Hs := ⟨z.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ), by
  show 0 < (z.1 + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).im
  rw [Complex.add_im, Complex.ofReal_im, add_zero]; exact z.2⟩

/-! ### The conditions -/

/-- The map `F` is a conformal map onto the component of the complement of the line `L` and of its next sheet
which contains the point `n`; and the first point `j` in the projection is the image of a point of norm one. -/
structure ChartOK (n j : ℕ) (L : ℝ → ℂ) (F : C(Hs, ℂ)) : Prop where
  diff : DifferentiableOn ℂ (ext0 F) H
  inj : ∀ z w : Hs, z ≠ w → Complex.exp (F z) ≠ Complex.exp (F w)
  off : ∀ (z : Hs) (t : ℝ), F z ≠ L t ∧ F z ≠ deck 1 (L t)
  prop : ∀ R m : ℕ, ∃ N : ℕ, ∀ i : ℕ, denseSeq Hs i ∈ CompactExhaustion.choice Hs N ∨ (R : ℝ) ≤ ‖F (denseSeq Hs i)‖ ∨
    ∃ t : ℚ, ‖F (denseSeq Hs i) - L t‖ < 1 / ((m : ℝ) + 1) ∨ ‖F (denseSeq Hs i) - deck 1 (L t)‖ < 1 / ((m : ℝ) + 1)
  base : ∃ z : Hs, F z = denseSeq ℂ n
  first : ∀ i < j, ∀ z : Hs, Complex.exp (F z) ≠ planeList i
  scale : ∃ z : Hs, ‖z.1‖ = 1 ∧ Complex.exp (F z) = planeList j

/-- `A` is the continuous argument of the derivative of `F` with value between `2πk` and `2π(k+1)` at `i`. -/
structure ArgOK (k : ℤ) (F : C(Hs, ℂ)) (A : C(Hs, ℝ)) : Prop where
  lift : ∀ i : ℕ, Tendsto (fun m : ℕ => (F (right (denseSeq Hs i) m) - F (denseSeq Hs i)) /
    (‖F (right (denseSeq Hs i) m) - F (denseSeq Hs i)‖ : ℂ)) atTop (𝓝 (cis (A (denseSeq Hs i))))
  norm : A base ∈ Ico (2 * π * k) (2 * π * (k + 1))

/-- The tip in log coordinates at time zero, as a measurable function. -/
def log0 : PlaneRay → ℂ := Classical.choose (N29_2.exists_measurable_tipLog_at 0)

theorem measurable_log0 : Measurable log0 := (Classical.choose_spec (N29_2.exists_measurable_tipLog_at 0)).1

theorem log0_eq {e : PlaneRay} (hg : e.generated) (h : e.η 0 ≠ 0) : log0 e = e.tipLog 0 :=
  (Classical.choose_spec (N29_2.exists_measurable_tipLog_at 0)).2 e hg h

/-- `L` is the log line of the ray with the code `a`. -/
structure LineOK (a : RayPath) (L : C(ℝ, ℂ)) : Prop where
  lift : ∀ t : ℝ, Complex.exp (L t) = a.2.2 t
  zero : L 0 = log0 (rayDecode a)

/-- `r` is a path from `0` to `∞` which `F` maps into the line `M`, at the times `χ`; every time at which `M` is in
the image of `F` is between the two ends of the clock. -/
structure PathOK (M : ℝ → ℂ) (F : C(Hs, ℂ)) (r : RawCurve) (χ : C(unitInterval, ℝ)) : Prop where
  start : r 0 = pt 0
  fin : r 1 = pole
  mono : ∀ p : unitInterval × unitInterval, p.1 ≤ p.2 → χ p.1 ≤ χ p.2
  dense : ∀ B ∈ countableBasis unitInterval, ∃ i : ℕ, denseSeq unitInterval i ∈ B ∧ r (denseSeq unitInterval i) ∈ half
  on : ∀ i : ℕ, r (denseSeq unitInterval i) ∈ half → χ (denseSeq unitInterval i) ∈ Ioo (0 : ℝ) 1 ∧
    ext0 F (value (r (denseSeq unitInterval i))) = M (lt (χ (denseSeq unitInterval i)))
  cover : ∀ (t : ℝ) (z : Hs), F z = M t → N29_8Geo.il t ∈ Ioo (χ 0) (χ 1)

/-- **The relation between two rays and a code.** -/
structure Rel (n j : ℕ) (k : ℤ) (a b : RayPath) (c : Code) : Prop where
  lineA : LineOK a c.L
  lineB : LineOK b c.M
  chart : ChartOK n j c.L c.F
  arg : ArgOK k c.F c.A
  path : PathOK c.M c.F c.r c.χ

/-- The field `g` pulled back by a code, for the seed `p` and the angle `φ`. -/
def fld (p : Seed) (φ : ℝ) (c : Code) (g : PlaneField) : HField :=
  pullAdd hWin (fun z => Complex.exp (ext0 c.F z)) (fun z => φ * p.σ - (p.A + p.σ) * (ext0 c.F z).im -
    p.b * (ext0 c.F z).re - p.σ * ext0 c.A z) g

/-- The points `(a, y)` for which some code in the relation has a path different from the value of `G` at its field. -/
def bad (p : Seed) (φ : ℝ) (G : HField → Curve) (n j : ℕ) (k : ℤ) : Set (RayPath × Fib) :=
  {x | ∃ c : Cd, Rel n j k x.1 x.2.1 (toCode c) ∧ Curve.ofRaw (toCode c).r ≠ G (fld p φ (toCode c) x.2.2.1)}

/-- **The bad sets are measurable up to null sets** (statement, proved in `N29_8PlaneMeas.lean`). -/
def BadNull : Prop := ∀ (p : Seed) (φ : ℝ) (G : HField → Curve), Measurable G → ∀ (n j : ℕ) (k : ℤ)
  (Q : Measure (RayPath × Fib)) [IsFiniteMeasure Q], NullMeasurableSet (bad p φ G n j k) Q

end IGBlueprint.Lib.N29_8Plane
