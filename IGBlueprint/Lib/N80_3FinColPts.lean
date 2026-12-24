import IGBlueprint.Lib.N80_3FinPts
import IGBlueprint.Lib.N23_1CoverTip

/-!
# `CollarStep` of node 80.3: its parts

The first line of a cut is read in the disk `D` through the ray `e` of the stub (`e.inv I.time : D → outside of the stub`). The parts are
`ChartStep`, `FieldStep`, `LocalStep`, `FollowStep`, `UniqueStep`, `MarkStep`, `GrowStep`. Each stands alone.
`CollarStep` follows from them (`N80_3FinColAsm`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_3Fin.Col

open IGBlueprint

/-! ### The reading of the field in the disk -/

/-- Radius of the hole of the collar. A hull of capacity at most 1 stays outside twice this radius (Koebe). -/
def hole : ℝ := Real.exp (-1) / 8

/-- The collar of the unit circle inside the disk. -/
def collar : Window := win {z : ℂ | hole < ‖z‖ ∧ ‖z‖ < 1}

/-- Logarithm of the disk coordinate along the strip. At the driver it is `i w`, `w` the driver of the ray `e`. -/
def armLift (I : AnnularCut) (e : PlaneRay) : ℂ → ℂ :=
  Classical.epsilon fun L => DifferentiableOn ℂ L I.openStrip ∧
    (∀ w ∈ I.openStrip, Complex.exp (L w) = value (e.j I.time (I.logPoint w))) ∧
    Tendsto L (𝓝[I.openStrip] (I.driver*Complex.I)) (𝓝 (e.w I.time*Complex.I))

/-- Argument of its derivative. It is `π` on the inner edge, which the disk reads in the opposite direction. -/
def armTurn (I : AnnularCut) (e : PlaneRay) : ℂ → ℝ :=
  Classical.epsilon fun a => Lift I.openStrip (armLift I e) a ∧
    Tendsto a (𝓝[I.openStrip] (I.driver*Complex.I)) (𝓝 π)

/-- The change of the regular field from the outer disk chart to the disk of `e`. It has the period of the strip. -/
def corr (p : PairParameters) (I : AnnularCut) (e : PlaneRay) (w : ℂ) : ℝ :=
  chi p.q*(armTurn I e w - I.diskTurn w) - AnnularCut.γ p*((I.diskLift w).im + (armLift I e w).im)

/-- A point of the strip over the point `z` of the disk. -/
def stripPoint (I : AnnularCut) (e : PlaneRay) (z : ℂ) : ℂ :=
  Classical.epsilon fun w => w ∈ I.openStrip ∧ I.logPoint w = e.inv I.time (pt z)

/-- The field of the cut, read in the collar as a regular field of the disk. -/
def collarRead (p : PairParameters) (I : AnnularCut) (e : PlaneRay) (h : Fld I.window) : Fld collar :=
  pullAdd collar (localCoord (e.inv I.time)) (fun z => corr p I e (stripPoint I e z)) h

/-- The constant of the disk coupling for which the driven path is the line of angle 0. -/
def refC (q ρ : ℝ) : ℝ := (⟨q, ρ, 0⟩ : Seed).C

/-- The one-force word: driver `w`, force `x` below it. -/
def refWord (ρ w x : ℝ) : CircleWord := .reciprocal w (w - x) ρ

/-- The law of the reference field in the collar. -/
def refCollar (q ρ w x : ℝ) : Measure (Fld collar) :=
  (gffLaw dWin ((refWord ρ w x).harmonic q (refC q ρ))).map (restrictField collar)

/-! ### Part 1: the ray of the stub and the room around it (deterministic) -/

/-- `e` is a ray through the stub which reads the tip at its driver and the force mark at the distance `x` below it. -/
def Rides (I : AnnularCut) (e : PlaneRay) (x : ℝ) : Prop :=
  e.generated ∧ I.stub = e.prefixTo I.time ∧ I.readsTip e ∧ x ∈ Ioo 0 fullTurn ∧ readsForce I e x

/-- The collar with half the hole lies inside the outer region. -/
def Wide (I : AnnularCut) (e : PlaneRay) : Prop := ∀ z : ℂ, hole / 2 ≤ ‖z‖ → ‖z‖ < 1 → e.inv I.time (pt z) ∈ I.region

def ChartStep : Prop := ∀ M : OuterObservation, M.good → ∃ s₁ : ℝ, ∀ I : AnnularCut, I.marked → I.separated → I.outer = M →
  s₁ ≤ I.modulus → ∃ (e : PlaneRay) (x : ℝ), Rides I e x ∧ Wide I e

/-! ### Part 2: the fields in the collar (uniform) -/

/-- The two laws of the field in the collar compare in both directions. The constant does not see the position of the marks. -/
def FieldStep : Prop := ∀ (p : PairParameters), p.good → ∀ (M : OuterObservation), M.good → M.matched p →
  ∃ s₁ : ℝ, ∀ a b C : ℝ, s₁ ≤ a → a ≤ b → 0 ≤ C → ∀ θ > (0 : ℝ≥0∞), ∃ ε > (0 : ℝ≥0∞), ∀ (I : AnnularCut) (e : PlaneRay) (x : ℝ),
    I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b → |I.slope p| ≤ C → Rides I e x → Wide I e →
    AEMeasurable (collarRead p I e) (I.gaussian p) ∧
      ∀ B : Set (Fld collar), MeasurableSet B →
        (θ ≤ refCollar p.q p.ρ (e.w I.time) x B → ε ≤ (I.gaussian p).map (collarRead p I e) B) ∧
        (θ ≤ (I.gaussian p).map (collarRead p I e) B → ε ≤ refCollar p.q p.ρ (e.w I.time) x B)

/-! ### Part 3: the radial line up to time 1 is a function of the field in the collar (disk only) -/

/-- The path up to time 1, constant afterwards. -/
def freeze (r : Radial) : Radial :=
  if Continuous r.W ∧ ∀ i, Continuous (r.V i) then ⟨fun t => r.W (min t 1), fun i t => r.V i (min t 1), ⊤⟩
  else ⟨fun _ => 0, fun _ _ => 0, ⊤⟩

/-- `F` reads the frozen radial pair from the field in the collar. -/
def ReadsLine (q ρ w x : ℝ) (F : Fld collar → Radial) : Prop :=
  Measurable F ∧ ∀ᵐ z ∂diskK q 0 (refC q ρ) (refWord ρ w x), F (restrictField collar z.2) = freeze z.1

def LocalStep : Prop := ∀ q ρ w x : ℝ, 0 < q → q < 4 → -2 < ρ → x ∈ Ioo 0 fullTurn → ∃ F, ReadsLine q ρ w x F

/-! ### Part 4: that line is a line of the field of the cut -/

/-- `P` is the lift to the strip of the tip of `r`, up to time 1. It is injective and leaves the inner edge in every interval of time. -/
def LiftsTip (I : AnnularCut) (e : PlaneRay) (r : Radial) (P : ℝ≥0 → ℂ) : Prop :=
  ContinuousOn P (Icc 0 1) ∧ InjOn P (Icc 0 1) ∧ P 0 = I.driver*Complex.I ∧
    (∀ u ≤ 1, (P u).re ∈ Ico 0 I.modulus ∧ I.logPoint (P u) = e.inv I.time (pt (r.tip u))) ∧
    ∀ a b : ℝ≥0, a < b → b ≤ 1 → ∃ u ∈ Ioo a b, 0 < (P u).re

/-- The driven path `r` starts at the driver of the cut, and its lift is a line of the field `h` as long as it is in the strip. -/
def Runs (p : PairParameters) (I : AnnularCut) (e : PlaneRay) (h : Fld I.window) (r : Radial) : Prop :=
  r.W 0 = e.w I.time ∧ (∀ u ≤ 1, diskGenerated r.W u) ∧ ∃ P : ℝ≥0 → ℂ, LiftsTip I e r P ∧
    ∀ u ∈ Ioc (0 : ℝ≥0) 1, 0 < (P u).re → I.lineBefore p h false (Curve.ofFun fun s => pt (P (s.toNNReal*u)))

def FollowStep : Prop := ∀ (p : PairParameters) (I : AnnularCut) (e : PlaneRay) (x : ℝ) (F : Fld collar → Radial),
  p.good → I.marked → I.separated → I.outer.matched p → Rides I e x → Wide I e → ReadsLine p.q p.ρ (e.w I.time) x F →
  AEMeasurable (collarRead p I e) (I.gaussian p) →
  (I.gaussian p).map (collarRead p I e) ≪ refCollar p.q p.ρ (e.w I.time) x →
    ∀ᵐ h ∂I.gaussian p, Runs p I e h (F (collarRead p I e h))

/-! ### Part 5: a field has only one line from the driver -/

/-- Two stopped lines of the field: one is an initial piece of the other. -/
def OneLine (p : PairParameters) (I : AnnularCut) (h : Fld I.window) : Prop :=
  ∀ A B : Curve, I.lineBefore p h false A → I.lineBefore p h false B → A.Prefix B ∨ B.Prefix A

def UniqueStep : Prop := ∀ (p : PairParameters) (I : AnnularCut), p.good → I.marked → I.separated → I.outer.matched p →
  ∀ᵐ h ∂I.gaussian p, OneLine p I h

/-! ### Part 6: what the force reads in the radial process (disk only) -/

/-- At every time up to 1 the lifted inverse map sends the arc from the force to the driver into the lifted path and the first arc between the
marks, and the arc from the driver to the next force into the path and the second arc. -/
def Marks (w x : ℝ) (r : Radial) : Prop :=
  Continuous r.W ∧ Continuous (r.V 0) ∧ r.W 0 = w ∧ r.V 0 0 = w - x ∧ ∀ t : ℝ≥0, t ≤ 1 →
    -r.oneGap t ∈ Icc 0 fullTurn ∧
    (∀ u ∈ Icc (r.V 0 t) (r.W t), N23_1.radialCoverInv r.W t u ∈
      N23_1.radialCoverTip r.W '' Icc 0 t ∪ Complex.ofReal '' Icc (w - x) w) ∧
    ∀ u ∈ Icc (r.W t) (r.V 0 t + fullTurn), N23_1.radialCoverInv r.W t u ∈
      N23_1.radialCoverTip r.W '' Icc 0 t ∪ Complex.ofReal '' Icc w (w - x + fullTurn)

def MarkStep : Prop := ∀ q ρ w x : ℝ, 0 < q → q < 4 → -2 < ρ → x ∈ Ioo 0 fullTurn →
  ∀ᵐ r ∂(radial q 0 (refWord ρ w x)).map freeze, Marks w x r

/-! ### Part 7: the grown cuts run along the line (deterministic) -/

/-- The last clause of `Drives` for two grown cuts, the first at the lower or equal level. -/
def Together (I : AnnularCut) (w : ℝ) (r : Radial) (J J' : AnnularCut) : Prop :=
  let t := J.time - I.time
  ∃ e : PlaneRay, e.generated ∧ I.stub = e.prefixTo I.time ∧ e.w I.time = w ∧ J.stub = e.prefixTo J.time ∧
    J'.stub = e.prefixTo J'.time ∧ (J.modulus < J'.modulus → J'.time < J.time) ∧
    (t ≤ 1 → (∀ v : ℝ≥0, (v : ℝ) ≤ t → (e.inward I.time).W v = r.W v) ∧
      J.readsTip e ∧ readsForce J e (-r.oneGap t.toNNReal))

def GrowStep : Prop := ∀ (p : PairParameters) (I : AnnularCut) (e : PlaneRay) (x : ℝ) (h : Fld I.window) (r : Radial) (J J' : AnnularCut),
  p.good → I.marked → I.separated → Rides I e x → Runs p I e h r → Marks (e.w I.time) x r → OneLine p I h →
  I.grownIn p h J.modulus J → I.grownIn p h J'.modulus J' → J.modulus ≤ J'.modulus → Together I (e.w I.time) r J J'

end IGBlueprint.Lib.N80_3Fin.Col
