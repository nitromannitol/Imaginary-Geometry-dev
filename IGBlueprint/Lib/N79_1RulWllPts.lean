import IGBlueprint.Lib.N79_1RulMovEnt
import IGBlueprint.Lib.N44_2FinStg
import IGBlueprint.Lib.N29_8FinGraph

/-!
# Step 1b of 79.1, `WallStep` and `EnterPinch`: the parts

One disk `D`, given the held line. The moving line, from the entrance of `D` on, is read in the chart of `D`. There it is a path in the half-plane
which is observed up to a random end, and the field given its past has the mean of the chord. Such a path is an initial piece of the chord, from the
entrance on. So no contact with a wall and no pinch needs an argument of its own.

* `StopStep` (half-plane only, no annulus): a path observed up to a random end, with the conditional laws of a word, is an initial piece of the
  graph of the word. Without an end and for a legal word this is `N44_2Fin.Law.graph`.
* `TrackStep` (geometry): the rest of the line, up to its end or up to the exit of the disk, is a piece of a simple half path.
* `PastStep` (conditional law): the field read in `D` has the conditional laws of the word given the past of the line.

The assembly is in `N79_1RulWllTop`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1RulWll

open IGBlueprint N79_1Rul N79_1RulMov
open IGBlueprint.Lib.N29_8Fin (hcurve bR)
open IGBlueprint.Lib.N44_2Fin (Fm Prj)
open IGBlueprint.Lib.N29_4Fin

/-- The place of the time `c` of a half path on its curve. -/
def ending (c : ℝ≥0∞) : ℝ := if c = ⊤ then 1 else c.toReal / (1 + c.toReal)

/-- The curve of a half path up to the time `c`. -/
def upTo (X : HalfPath) (c : ℝ≥0∞) : Curve := (hcurve X).part 0 (ending c)

/-- **A path observed up to the end `c`.** `τ i` are the observed times, all before `c` and dense there, `B i` the event that the `i`-th time occurs,
`𝒢 i` the information at this time, and `W i` the driving value. Given `𝒢 i` the field `f` has in the exterior the law with the mean of the word
`w`. These are the conditions `N44_2Fin.Lab`, `Law` and `Prj`; only the times are dense not everywhere but before `c`. -/
structure Past {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0)
    (X : Ω → HalfPath) (c : Ω → ℝ≥0∞) (q : ℝ) (w : Word) (f : Ω → HField) (W : ℕ → Ω → ℝ) : Prop where
  le : ∀ i, 𝒢 i ≤ mΩ
  null : ∀ i s, MeasurableSet s → P s = 0 → MeasurableSet[𝒢 i] s
  here : ∀ i, MeasurableSet[𝒢 i] (B i)
  time : ∀ i, Measurable[𝒢 i] ((B i).indicator (τ i))
  path : ∀ i (t : ℝ≥0), Measurable[𝒢 i] ((B i).indicator fun ω => (X ω).η (min t (τ i ω)))
  nest : ∀ i j A, MeasurableSet[𝒢 i] A → MeasurableSet[𝒢 j] (A ∩ B i ∩ (B j ∩ {ω | τ i ω < τ j ω}))
  inj : ∀ᵐ ω ∂P, ∀ i j, ω ∈ B i → ω ∈ B j → τ i ω = τ j ω → i = j
  early : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → (τ i ω : ℝ≥0∞) < c ω
  dense : ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ c ω → ∃ i, ω ∈ B i ∧ s < τ i ω ∧ τ i ω < t
  drive : ∀ i, Measurable[𝒢 i] ((B i).indicator (W i))
  mem : ∀ᵐ ω ∂P, ∀ i, ω ∈ B i → W i ω ∈ Icc ((X ω).edge .left (τ i ω)) ((X ω).edge .right (τ i ω))
  law : ∀ i (φ : HTest), ∀ᵐ ω ∂P, ω ∈ B i → (X ω).survives φ (τ i ω) →
    condExp (𝒢 i) P (fun ω => cis (f ω φ)) ω =
      charGaussian (Fm (X ω) q w (bR q w) (τ i ω) (W i ω) φ) (greenCov ((X ω).exterior (τ i ω)) φ φ)
  proj : Prj P 𝒢 B τ X f

/-- **Part 1: a stopped path is a piece of the graph.** The word need not be legal, but the path stays off the points of the real line at which the
sum of the weights is at most `-2`. -/
def StopStep : Prop := ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (q : ℝ) (w : Word)
  (f : Ω → HField) (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (c : Ω → ℝ≥0∞) (W : ℕ → Ω → ℝ),
  flowing q → w.ready → HasLawOn P f (w.field q) → (∀ ω, (X ω).valid ∧ Function.Injective (X ω).η) → Past P 𝒢 B τ X c q w f W →
    (∀ᵐ ω ∂P, 0 < c ω → ∀ (s : Side) (r : ℝ), 0 ≤ r → realPt (s.sign * r) ∈ (upTo (X ω) (c ω)).trace → -2 < w.cum s r) →
    ∀ᵐ ω ∂P, 0 < c ω → ∃ u ∈ Ioc (0 : ℝ) 1, (c ω = ⊤ → u = 1) ∧ upTo (X ω) (c ω) = (graphPath q w (f ω)).part 0 u

/-- The moving line up to its first visit of the level `M - 1/(n+1)`, if it enters `D` before. -/
def Comes (p : PairParameters) (I : AnnularCut) (second : Bool) (D : Chamber) (n : ℕ) (h : Fld I.window) (L : Curve) : Prop :=
  I.lineBefore p h second L ∧ (∃ w, L.finish = pt w ∧ w.re = I.modulus - 1 / ((n : ℝ) + 1)) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, (value (L.run t)).re < I.modulus - 1 / ((n : ℝ) + 1)) ∧ D.enter ∈ L.trace ∧ L.finish ≠ D.enter

/-- In the chart of `D` the line which comes to the level `n` is, from the entrance on, the half path `X` up to the time `c`. This is the
whole rest of the line, or `c = ∞` and the line goes through `D`. If no line comes then `c = 0`. -/
def Tracks (p : PairParameters) (I : AnnularCut) (second : Bool) (D : Chamber) (n : ℕ) (h : Fld I.window) (X : HalfPath) (c : ℝ≥0∞) : Prop :=
  (∀ L, Comes p I second D n h L → 0 < c ∧ ∃ t ∈ Ioc (0 : ℝ) 1, (t = 1 ∨ c = ⊤) ∧ (onward D L).part 0 t = (upTo X c).map D.chart) ∧
    ((¬ ∃ L, Comes p I second D n h L) → c = 0)

/-- The frame: a good situation, a version of the conditional law, almost every held line, a complete or last disk with a word and a turn of its
chart for which the field in the disk has the law of the word, and a level. -/
def InDisk (T : (p : PairParameters) → (I : AnnularCut) → Bool → Chamber → Word → (Fld I.window → HField) → ℕ → Measure (Fld I.window) → Prop) : Prop :=
  InAll fun p I second => ∀ K, Version p I second K →
    ∀ᵐ A ∂(onHeld p I second).map (fun h => held second (I.experiment p h)),
      ∀ D, D ∈ complete I A second ∨ IsLast I A second D → ∀ (a : ℂ → ℝ) (w : Word),
        Lift H (localCoord D.chart) a → rightWord p I A second D w → HasLawOn (K A) (readDisk p I second D a) (w.field p.q) →
          ∀ n : ℕ, 1 / ((n : ℝ) + 1) < I.modulus → T p I second D w (readDisk p I second D a) n (K A)

/-- **Part 2: the track.** No law, only curves in the plane. -/
def TrackStep : Prop := InDisk fun p I second D _ _ n Q => ∃ (X : Fld I.window → HalfPath) (c : Fld I.window → ℝ≥0∞),
  (∀ h, (X h).valid ∧ Function.Injective (X h).η) ∧ ∀ᵐ h ∂Q, Tracks p I second D n h (X h) (c h)

/-- **Part 3: the conditional law.** For each track there is a clock in which the field, given the held line and the past of the moving line, has the
conditional laws of the word of the disk. -/
def PastStep : Prop := InDisk fun p I second D w f n Q => ∀ (X : Fld I.window → HalfPath) (c : Fld I.window → ℝ≥0∞),
  (∀ h, (X h).valid ∧ Function.Injective (X h).η) → (∀ᵐ h ∂Q, Tracks p I second D n h (X h) (c h)) →
    ∃ (X' : Fld I.window → HalfPath) (c' : Fld I.window → ℝ≥0∞) (𝒢 : ℕ → MeasurableSpace (Fld I.window)) (B : ℕ → Set (Fld I.window))
      (τ : ℕ → Fld I.window → ℝ≥0) (W : ℕ → Fld I.window → ℝ),
      (∀ h, (X' h).valid ∧ Function.Injective (X' h).η) ∧
      (∀ᵐ h ∂Q, (c h = ⊤ ↔ c' h = ⊤) ∧ (c h = 0 ↔ c' h = 0) ∧ upTo (X' h) (c' h) = upTo (X h) (c h)) ∧ Past Q 𝒢 B τ X' c' p.q w f W

end IGBlueprint.Lib.N79_1RulWll
