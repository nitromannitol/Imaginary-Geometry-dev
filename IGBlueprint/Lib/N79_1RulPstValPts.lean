import IGBlueprint.Lib.N79_1RulPstPts
import IGBlueprint.Lib.N79_1RulRaiPts
import IGBlueprint.Lib.N79_1RulLevPts
import IGBlueprint.Lib.N79_1RulEgzRng
import IGBlueprint.Lib.N29_8FinLog

/-!
# `ValueStep` (part of `PastRun`, step 1b of node 79.1): the parts

The held line is `A`, the moving line up to a level is `L = mover ..`, and `C = stopAt ..` is `L` up to its first visit of a ball. In the disk `D` the
piece of `C` is the image of the path `X` up to the time `t`. `Fi X t` is the hydrodynamic inverse; the driving value `d t` is the image of the tip.
The mean off both lines, read at `Fi X t y`, has these limits at real `y`:
* between the edges of the path `y` is on the path: `MoveLevel` (fields), with the turn of `DiskTurn` and `PathTurn` (plane topology);
* outside the edges `y` is on the old wall of `D`: `FreeWall` (the mean off the held line alone has the same values).

`HeldTurn`: the turn `a` for which the field has the law of the word is the turn which fits the held line, with no further whole turn.
`InsideTwo`: the exterior of the path, read in `D`, does not meet the two lines. `GrowTwo`: logarithmic growth. `PathOrder`: the two sides of the path.
The assembly is in `N79_1RulPstVal`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPstVal

open IGBlueprint IGBlueprint.Lib.N79_1Rul N79_1RulMov N79_1RulPst
open IGBlueprint.Lib.N79_1Rul.Law (line)
open IGBlueprint.Lib.N79_1Rul.Rai (look Fit)
open IGBlueprint.Lib.N79_1RulWst (runTo)
open IGBlueprint.Lib.N29_8Fin (Fi SecArg)

/-- The strip without all lifts of the two curves. -/
def clearTwo (I : AnnularCut) (A C : Curve) : Set ℂ := {w ∈ I.openStrip | look I w ∈ points (offTwo I A C)}

/-- A chart of a half disk in `S` on the side `e` of the line `L`, over the times in `(0,u)`. `Rai.Bank` with another domain. -/
def Shore (L : Curve) (S : Set ℂ) (e : Side) (u r : ℝ) (f : ℂ → ℂ) : Prop :=
  0 < r ∧ ContinuousOn f (closure (halfDisk r)) ∧ InjOn f (closure (halfDisk r)) ∧ DifferentiableOn ℂ f (halfDisk r) ∧
    MapsTo f (halfDisk r) S ∧
    (∀ x ∈ Icc (-r) r, ∃ s ∈ Ioo 0 u, f (x : ℝ) = value (L.run s)) ∧
    ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, x < y → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      f (x : ℝ) = value (L.run s) → f (y : ℝ) = value (L.run t) → e.select (s < t) (t < s)

/-- The place on the moving line of the stop at the ball `i`. -/
def stopPlace (p : PairParameters) (I : AnnularCut) (second : Bool) (n i : ℕ) (h : Fld I.window) : ℝ := (mover p I second n h).firstTime (ball i)

/-- **Part 1, fields: the heights on the moving line.** The mean off both lines has on both sides of the moving line, before the stop, the heights of a
flow line. The turn is the one of the secants of the moving line, with whole number 0. -/
def MoveLevel : Prop := InAll fun p I second => ∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∀ (E : Set (Curve × Curve)) (M : Fld I.window → Fld I.window),
  MeasurableSet E → PairMean p I second n i E M → ∀ᵐ h ∂I.gaussian p,
    (line p I second h, stopAt p I second n i h) ∈ E → line p I second h ∈ Law.lands I second → Reach p I second n h (mover p I second n h) →
      ∀ (e : Side) (r : ℝ) (f : ℂ → ℂ) (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ),
        Shore (mover p I second n h) (clearTwo I (line p I second h) (stopAt p I second n i h)) e (stopPlace p I second n i h) r f →
        Fit I (mover p I second n h) e r f T a →
          Tendsto (fun w => Rai.turned p I (hvalue (M h)) (f w) - chi p.q * a w) (𝓝[H] (0 : ℂ)) (𝓝 (Rai.level p second e))

/-- **Part 2, fields: the old walls.** Near a point of the wall of `D` which is off the moving line, the mean off both lines has the values of the mean of
the word, up to finitely many corners. -/
def FreeWall : Prop := InAll fun p I second => ∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∀ (E : Set (Curve × Curve)) (M : Fld I.window → Fld I.window),
  MeasurableSet E → PairMean p I second n i E M → ∀ K, Version p I second K →
    ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
      ∀ D, D ∈ complete I A second ∨ IsLast I A second D → ∀ (a : ℂ → ℝ) (w : Word),
        Lift H (localCoord D.chart) a → rightWord p I A second D w → HasLawOn (K A) (readDisk p I second D a) (w.field p.q) →
          ∀ᵐ h ∂K A, (A, stopAt p I second n i h) ∈ E → ∃ F : Finset ℝ, ∀ x : ℝ, x ∉ F →
            (∀ᶠ z in 𝓝[H] (x : ℂ), place I D z ∈ points (offTwo I A (stopAt p I second n i h))) →
              Tendsto (fun z => hvalue (M h) (place I D z) + Rdg.add p I second D a z - w.mean p.q z) (𝓝[H] (x : ℂ)) (𝓝 0)

/-- **Part 3, fields: growth.** The mean off both lines without the mean of the cut, read on the ring, grows at most like a logarithm. -/
def GrowTwo : Prop := InAll fun p I second => ∀ n i : ℕ, ∀ (E : Set (Curve × Curve)) (M : Fld I.window → Fld I.window),
  PairMean p I second n i E M → ∀ᵐ h ∂I.gaussian p,
    (line p I second h, stopAt p I second n i h) ∈ E → line p I second h ∈ Law.lands I second →
      let V := offTwo I (line p I second h) (stopAt p I second n i h)
      Harmonic (points V) (hvalue (M h)) ∧
        N26_2.logBound (Egz.rest p I (hvalue (M h))) (points (Egz.ringOf I V)) (points (Egz.ringOf I V))ᶜ

/-- **Part 4, held line: the turn is the true one.** If the field read with the turn `a` has the law of the word, then `a` fits the held line. -/
def HeldTurn : Prop := InAll fun p I second => ∀ K, Version p I second K →
  ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
    ∀ D, D ∈ complete I A second ∨ IsLast I A second D → ∀ (a : ℂ → ℝ) (w : Word),
      Lift H (localCoord D.chart) a → rightWord p I A second D w → HasLawOn (K A) (readDisk p I second D a) (w.field p.q) →
        (∃ T, Fits I A second D T a) ∧ N79_1Rul.Walls I A second D a

/-- `S` is the argument of the secants of the path up to the time `t`; from the start on it is the principal argument. -/
def PathSec (X : HalfPath) (t : ℝ≥0) (S : ℝ≥0 → ℝ≥0 → ℝ) : Prop :=
  ContinuousOn (Function.uncurry S) {q | q.1 < q.2 ∧ q.2 ≤ t} ∧ (∀ s u : ℝ≥0, s < u → u ≤ t → ArgOf (S s u) (X.η u - X.η s)) ∧
    ∀ u : ℝ≥0, 0 < u → u ≤ t → S 0 u = (X.η u).arg

/-- `σ s` is the place on `L` of the point of the path at the time `s`, before the place `u`. -/
def Placed (L : Curve) (D : Chamber) (X : HalfPath) (t : ℝ≥0) (u : ℝ) (σ : ℝ≥0 → ℝ) : Prop :=
  (∀ s ∈ Ioo 0 t, σ s ∈ Ioo 0 u ∧ L.run (σ s) = D.chart (pt (X.η s))) ∧ StrictMonoOn σ (Ioo 0 t)

/-- **Part 5, plane topology: the turn of the moving line in the disk.** The secants of the moving line in `D` have the argument of the chart plus the
argument of the secants of the path, with no further whole turn. -/
def DiskTurn : Prop := InAll fun p I second => ∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∀ᵐ h ∂onHeld p I second,
  let A := line p I second h
  let L := mover p I second n h
  let C := stopAt p I second n i h
  Reach p I second n h L → ∀ D, D ∈ complete I A second ∨ IsLast I A second D → C ∈ Live I D n i →
    ∀ (T : ℂ → ℂ → ℝ) (a : ℂ → ℝ), Fits I A second D T a → N79_1Rul.Walls I A second D a →
      ∀ (X : HalfPath) (t : ℝ≥0), X.valid → Function.Injective X.η → onward D C = (runTo X t).map D.chart →
        ∀ S, PathSec X t S → ∀ σ, Placed L D X t (stopPlace p I second n i h) σ → ∀ s ∈ Ioo 0 t, ∀ u ∈ Ioo 0 t, s < u →
          logSecants univ (I.extendedLine L).pos (σ s) (σ u) = T (X.η s) (X.η u) + S s u

/-- **Part 6, plane topology: the exterior is off both lines**, and the piece of the path has its places on the line in the right order. -/
def InsideTwo : Prop := InAll fun p I second => ∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∀ᵐ h ∂onHeld p I second,
  let A := line p I second h
  let L := mover p I second n h
  let C := stopAt p I second n i h
  Reach p I second n h L → ∀ D, D ∈ complete I A second ∨ IsLast I A second D → C ∈ Live I D n i →
    ∀ (X : HalfPath) (t : ℝ≥0), X.valid → Function.Injective X.η → onward D C = (runTo X t).map D.chart →
      0 < t ∧ (∃ σ, Placed L D X t (stopPlace p I second n i h) σ) ∧ ∀ z ∈ X.exterior t, place I D z ∈ points (offTwo I A C)

/-- **Part 7, half-plane: the two sides of a simple path.** Between the edges and off the tip each real point is on the path at a time in `(0,t)`; left of the
tip the time grows, right of the tip it falls. -/
def PathOrder : Prop := ∀ (X : HalfPath) (d : ℝ≥0 → ℝ) (t : ℝ≥0), X.valid → Function.Injective X.η → X.driven d → 0 < t →
  (∀ y ∈ Ioo (X.edge .left t) (X.edge .right t), y ≠ d t → ∃ s ∈ Ioo 0 t, Fi X t y = X.η s) ∧
  ∀ y y' : ℝ, X.edge .left t < y → y < y' → y' < X.edge .right t → ∀ s ∈ Ioo 0 t, ∀ u ∈ Ioo 0 t, Fi X t y = X.η s → Fi X t y' = X.η u →
    (y' < d t → s < u) ∧ (d t < y → u < s)

/-- **Part 8, half-plane: the turn of the path.** The normalized argument `Λ` of the hydrodynamic inverse gives on the path the secants of the path. -/
def PathTurn : Prop := ∀ (X : HalfPath) (t : ℝ≥0), X.valid → Function.Injective X.η → ∃ S, PathSec X t S ∧
  ∀ Λ : ℂ × ℂ → ℝ, SecArg (Fi X t) Λ → ∀ (y y' : ℝ) (s u : ℝ≥0), s < u → u ≤ t → Fi X t y = X.η s → Fi X t y' = X.η u →
    Λ ((y : ℂ), (y' : ℂ)) = S s u - ((y' : ℂ) - y).arg

end IGBlueprint.Lib.N79_1RulPstVal
