import IGBlueprint.Lib.N79_1RulWstPts
import IGBlueprint.Lib.N79_1RulWllGeo
import IGBlueprint.Lib.N44_2FinStg
import IGBlueprint.Lib.N79_1RulLawPts
import IGBlueprint.Lib.N79_1RulRdgFin

/-!
# Step 1b of 79.1, `PastStep`: the parts

The moving line is observed at its first visits of the closed balls `ball i`. Such a stop is a Borel function of the line, and the stops are
dense on the line.

* `MoverStep`: the line up to a level is a measurable function of the field.
* `ClockStep` (half-plane, no law): a clock which is read from the initial pieces of a path.
* `PairLocStep`: the held line together with the stopped moving line is a local set of the field of the cut (25.3). Compare `Law.LocStep`.
* `ValueStep`: in a disk of the held line the harmonic mean off both lines is the mean of the chord, `HalfPath.forceMean`.
* `CondStep`: from the last two to the conditional law in the disk, given the held line and the stop (`StopLaw`). Compare `Law.OffStep`, `Law.ReadStep`.

The assembly is in `N79_1RulPstTop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulPst

open IGBlueprint N79_1Rul N79_1RulMov N79_1RulWll
open IGBlueprint.Lib.N79_1Rul.Law (line bg)
open IGBlueprint.Lib.N29_8Fin (hcurve bR)
open IGBlueprint.Lib.N44_2Fin (Fm Prj)
open IGBlueprint.Lib.N29_4Fin
open LQGMetric.MarkovZB (zsSub)
open InteractingSLE.LocalSets (lapTest)
open InteractingSLE.Coupling (projFactor)
open IGBlueprint.Lib.N79_1RulWst (runTo)

/-- `L` is the line up to its first visit of the level `M - 1/(n+1)`. -/
def Reach (p : PairParameters) (I : AnnularCut) (second : Bool) (n : ℕ) (h : Fld I.window) (L : Curve) : Prop :=
  I.lineBefore p h second L ∧ (∃ w, L.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
    ∀ t ∈ Ico (0 : ℝ) 1, (value (L.run t)).re < I.modulus - 1 / ((n : ℝ) + 1)

/-- The moving line up to its first visit of the level `n`, and the constant curve if there is none. -/
def mover (p : PairParameters) (I : AnnularCut) (second : Bool) (n : ℕ) (h : Fld I.window) : Curve :=
  if H : ∃ L, Reach p I second n h L then H.choose else Curve.const (I.start second)

/-- **Part 1.** The line up to a level is a measurable function of the field. -/
def MoverStep : Prop := InAll fun p I second => ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → AEMeasurable (mover p I second n) (I.gaussian p)

/-- Countably many closed balls, a base of the topology. -/
def ball (i : ℕ) : Set Sph := pt '' Metric.closedBall (TopologicalSpace.denseSeq ℂ i.unpair.1) (1 / ((i.unpair.2 : ℝ) + 1))

/-- The level `n`. -/
def level (I : AnnularCut) (n : ℕ) : Set Sph := pt '' {z : ℂ | z.re = I.modulus - 1 / ((n : ℝ) + 1)}

/-- The stops which count for the disk `D` and the ball `i`: the stopped line has passed the entrance of `D`, but not the exit after it. It is
at the ball and not yet at the level. Each stop is counted for one ball only. -/
def Live (I : AnnularCut) (D : Chamber) (n i : ℕ) : Set Curve :=
  {C | D.enter ∈ C.trace ∧ C.finish ≠ D.enter ∧ D.leave ∉ (onward D C).trace ∧ C.finish ∈ ball i ∧ C.finish ∉ level I n ∧
    ∀ j < i, C.finish ∈ ball j → C.through (ball j) ≠ C}

/-- **Part 2: a clock.** `κ` is the time and `η` the path, both read from an initial piece of the path. Each simple path has a parametrization
by this clock. -/
def ClockStep : Prop := ∃ (κ : Curve → ℝ≥0) (η : Curve → ℝ≥0 → ℂ), Measurable κ ∧ (∀ t, Measurable fun C => η C t) ∧
  ∀ X : HalfPath, X.valid → Function.Injective X.η → ∃ (X' : HalfPath) (θ : ℝ≥0 ≃o ℝ≥0), X'.valid ∧ Function.Injective X'.η ∧
    hcurve X' = hcurve X ∧ (∀ s : ℝ≥0, runTo X' (θ s) = upTo X s) ∧ ∀ s t : ℝ≥0, κ (runTo X' s) = s ∧ η (runTo X' s) t = X'.η (min t s)

/-- The part of the physical window off the images of two curves. -/
def offTwo (I : AnnularCut) (A C : Curve) : Window := win (pt ⁻¹' (I.region \ (I.logPoint ∘ value) '' (A.trace ∪ C.trace)))

/-- The window off both curves, on the event `E` and if the first one lands. -/
def seenTwo (I : AnnularCut) (second : Bool) (E : Set (Curve × Curve)) (A C : Curve) : Window :=
  if (A, C) ∈ E ∧ A ∈ Law.lands I second then offTwo I A C else ⊥

/-- The moving line stopped at the ball `i`. -/
def stopAt (p : PairParameters) (I : AnnularCut) (second : Bool) (n i : ℕ) (h : Fld I.window) : Curve := (mover p I second n h).through (ball i)

/-- `M` is a harmonic mean off the held line and the stopped line, recorded on the event `E`. -/
def PairMean (p : PairParameters) (I : AnnularCut) (second : Bool) (n i : ℕ) (E : Set (Curve × Curve)) (M : Fld I.window → Fld I.window) : Prop :=
  LocalMean (bg p I) (I.gaussian p) (fun h => h) (fun h => seenTwo I second E (line p I second h) (stopAt p I second n i h)) M

/-- **Part 3: the two lines are a local set.** -/
def PairLocStep : Prop := InAll fun p I second => ∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → ∀ E : Set (Curve × Curve), MeasurableSet E →
  ∃ M, PairMean p I second n i E M

/-- The place in the physical window which is read at the point `z` of the half-plane by `readDisk`. -/
def place (I : AnnularCut) (D : Chamber) (z : ℂ) : ℂ := localCoord (I.logPoint ∘ value) (localCoord D.chart z)

/-- **Part 4: the values.** For given means `M k` on events `E k`, and in a disk of the held line which carries the law of the word `w`: the mean off
both lines, read in the chart, is the mean of the chord with a driving value `W` which is a function of the stop. It is the image of the tip,
that is the value of the driving function of the path (`HalfPath.driven`). -/
def ValueStep : Prop := InAll fun p I second => ∀ n i : ℕ, 1 / ((n : ℝ) + 1) < I.modulus →
  ∀ (E : ℕ → Set (Curve × Curve)) (M : ℕ → Fld I.window → Fld I.window), (∀ k, MeasurableSet (E k)) → (∀ k, PairMean p I second n i (E k) (M k)) →
    ∀ K, Version p I second K → ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
      ∀ D, D ∈ complete I A second ∨ IsLast I A second D → ∀ (a : ℂ → ℝ) (w : Word),
        Lift H (localCoord D.chart) a → rightWord p I A second D w → HasLawOn (K A) (readDisk p I second D a) (w.field p.q) →
          ∃ W : Curve → ℝ, ∀ᵐ h ∂K A, stopAt p I second n i h ∈ Live I D n i →
            ∀ (X : HalfPath) (t : ℝ≥0), X.valid → Function.Injective X.η → onward D (stopAt p I second n i h) = (runTo X t).map D.chart →
              W (stopAt p I second n i h) ∈ Icc (X.edge .left t) (X.edge .right t) ∧
              (∀ d : ℝ≥0 → ℝ, X.driven d → W (stopAt p I second n i h) = d t) ∧
              ∀ k, (A, stopAt p I second n i h) ∈ E k → ∀ z ∈ X.exterior t,
                hvalue (M k h) (place I D z) + Rdg.add p I second D a z = X.forceMean p.q w (bR p.q w) t (W (stopAt p I second n i h)) 0 z

/-- `Tracks` with `runTo`: `X` is the path up to the time `c`, not up to a place on the clock of its curve. -/
def RunTracks (p : PairParameters) (I : AnnularCut) (second : Bool) (D : Chamber) (n : ℕ) (h : Fld I.window) (X : HalfPath) (c : ℝ≥0∞) : Prop :=
  (∀ L, Comes p I second D n h L → 0 < c ∧ ∃ t ∈ Ioc (0 : ℝ) 1, (t = 1 ∨ c = ⊤) ∧ (onward D L).part 0 t = (runTo X c).map D.chart) ∧
    ((¬ ∃ L, Comes p I second D n h L) → c = 0)

/-- **The conditional law at one stop.** `L` is a measurable version of the line and `τ` the time of the stop in the chart. -/
def StopLaw : Prop := InDisk fun p I second D w f n Q => ∀ (X : Fld I.window → HalfPath) (c : Fld I.window → ℝ≥0∞),
  (∀ h, (X h).valid ∧ Function.Injective (X h).η) → (∀ᵐ h ∂Q, RunTracks p I second D n h (X h) (c h)) →
    ∀ L : Fld I.window → Curve, Measurable L → L =ᵐ[Q] mover p I second n → ∀ (i : ℕ) (τ : Fld I.window → ℝ≥0),
      (∀ᵐ h ∂Q, (L h).through (ball i) ∈ Live I D n i →
        (τ h : ℝ≥0∞) < c h ∧ onward D ((L h).through (ball i)) = (runTo (X h) (τ h)).map D.chart) →
      ∃ W : Fld I.window → ℝ, Measurable[readSigma Q fun h => (L h).through (ball i)] W ∧
        (∀ᵐ h ∂Q, (L h).through (ball i) ∈ Live I D n i → W h ∈ Icc ((X h).edge .left (τ h)) ((X h).edge .right (τ h)) ∧
          ∀ d : ℝ≥0 → ℝ, (X h).driven d → W h = d (τ h)) ∧
        (∀ φ : HTest, ∀ᵐ h ∂Q, (L h).through (ball i) ∈ Live I D n i → (X h).survives φ (τ h) →
          condExp (readSigma Q fun h => (L h).through (ball i)) Q (fun h => cis (f h φ)) h =
            charGaussian (Fm (X h) p.q w (bR p.q w) (τ h) (W h) φ) (greenCov ((X h).exterior (τ h)) φ φ)) ∧
        ∀ (V : Window) (_ : (V : Set ℂ) ⊆ H) (g : zsSub (V : Set ℂ)) (Ξ : HTest) (S : Set (Fld I.window)),
          MeasurableSet[readSigma Q fun h => (L h).through (ball i)] S →
          (∀ h ∈ S, (L h).through (ball i) ∈ Live I D n i ∧ (V : Set ℂ) ⊆ (X h).exterior (τ h)) →
          ∫ h in S, cis (f h (lapTest V g + Ξ)) ∂Q = projFactor V g Ξ * ∫ h in S, cis (f h Ξ) ∂Q

/-- **Part 5: from the local set and its values to the conditional law.** -/
def CondStep : Prop := MoverStep → PairLocStep → ValueStep → StopLaw

end IGBlueprint.Lib.N79_1RulPst
