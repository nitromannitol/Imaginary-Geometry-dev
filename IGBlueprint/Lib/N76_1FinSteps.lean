import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1Readings
import IGBlueprint.Lib.N76_1ZeroWidth
import IGBlueprint.Lib.N76_1ChartIndex
import IGBlueprint.Lib.N76_1CirclePatch
import IGBlueprint.Lib.N76_1FreeWindowCore

/-!
# Node 76.1: the steps of the proof and their assembly

The field is read on image circles `u ↦ F (z + r u)`, `|u| = 1`, through the canonical zero-width
value `rawRead`.

* `ChartGood h`: on every class of holomorphic image circles of scale `2 ^ (-n)`, `h` has a uniformly
  continuous reading, and curves at distance `O(4 ^ (-n))` have readings at distance `O(q ^ n)`.
* `StepChart`: almost every zero-boundary field is chart-good.
* `StepRead`: on a chart-good field the pullback through any chart has all circle averages, they are
  continuous, and they are the readings of the image circles.
* `StepLinear`: image circles and their linearizations have the same reading up to `o(1)`.
* `StepAreaWindow`, `StepLineWindow`: the window limits of the circle averages of the field itself.
* `StepAreaEnd`, `StepLineEnd`: the area and the length clause for one good field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1CircleIndex N76_1ZeroWidth N76_1CirclePatch N76_1FreeWindowCore N76_1FreeTransferLength

/-- The image of the unit circle under `u ↦ F (z + r u)`. -/
def curve (F : ℂ → ℂ) (z : ℂ) (r : ℝ) : CurveIndex :=
  if h : Continuous fun u : UnitCircle => F (z + r • u.val) then
    BoundedContinuousFunction.mkOfCompact ⟨_, h⟩ else 0

def rr (i : ℕ) : ℝ := 1 + ((i : ℝ) + 1)⁻¹
def aa (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
def mm (l : ℕ) : ℝ := (2 * ((l : ℝ) + 4))⁻¹
def qq : ℝ := √√√(1 / 2)

theorem aa_pos (k : ℕ) : 0 < aa k := by unfold aa; positivity

/-- Uniform control of the readings on the classes of holomorphic image circles. -/
def ChartGood {U : Window} (h : Fld U) : Prop :=
  ∀ i B k l : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
    ∃ G : closure (good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) n) → ℝ,
      UniformContinuous G ∧
      (∀ x : good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) n,
        G ⟨x.val, subset_closure x.property⟩ = h (test (aa_pos k) x)) ∧
      ∀ x y, dist x y ≤ ((l : ℝ) + 2) * (1 / 2 : ℝ) ^ (2 * n) → dist (G x) (G y) ≤ M * qq ^ n

/-- Step 1. -/
def StepChart : Prop := ∀ U : Window, Bornology.IsBounded (points U) →
  ∀ᵐ h ∂gffLaw U 0, ChartGood h

/-- Step 2. -/
def StepRead : Prop := ∀ (U V : Window) (F : ℂ → ℂ) (b : ℂ → ℝ) (h : Fld U), ChartGood h →
  DifferentiableOn ℂ F (points V) → InjOn F (points V) → MapsTo F (points V) (points U) →
  ContinuousOn b (points V) →
  ContinuousOn (fun p : ℂ × ℝ => rawRead h (curve F p.1 p.2)) (circleDomain V) ∧
  ∀ z r, (z, r) ∈ circleDomain V →
    Tendsto (fun n => pullAdd V F b h (circleTest (U := V) z r n)) atTop
      (𝓝 (rawRead h (curve F z r) + Real.circleAverage b z r))

/-- Step 3. -/
def StepLinear : Prop := ∀ (U V : Window) (F : ℂ → ℂ) (h : Fld U), ChartGood h →
  DifferentiableOn ℂ F (points V) → InjOn F (points V) → MapsTo F (points V) (points U) →
  ∀ K ⊆ points V, IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 δ,
    |rawRead h (curve F z r) - rawRead h (curve id (F z) (r * ‖deriv F z‖))| ≤ ε

/-- The circle averages of the field, stopped at a coarse radius. -/
def areaProc {U : Window} (h : Fld U) (z : ℂ) (r : ℝ) : ℝ :=
  quantumCircle h z (min r (coarseRad (points U) z))

/-- The same on the diameter of the disk, for the doubled even part. -/
def lineProc (h : Fld dWin) (x r : ℝ) : ℝ :=
  √2 * quantumCircle h (x : ℂ) (min r (coarseRad unitI x))

/-- Step 4. -/
def StepAreaWindow : Prop := ∀ γ ∈ Ioo (0 : ℝ) 2, ∃ c c' : ℕ → ℝ,
  Tendsto c atTop (𝓝 1) ∧ Tendsto c' atTop (𝓝 1) ∧
  ∀ U : Window, Bornology.IsBounded (points U) → ∀ᵐ h ∂gffLaw U 0,
    ∃ μ, HasWindowProperty volume (points U) γ (γ ^ 2 / 2) c c' (areaProc h) μ

/-- Step 5. -/
def StepLineWindow : Prop := ∀ γ ∈ Ioo (0 : ℝ) 2, ∃ c c' : ℕ → ℝ,
  Tendsto c atTop (𝓝 1) ∧ Tendsto c' atTop (𝓝 1) ∧
  ∀ᵐ h ∂gffLaw dWin 0,
    ∃ μ, HasWindowProperty volume unitI (γ / 2) (γ ^ 2 / 4) c c' (lineProc h) μ

/-- The area clause for one field. -/
def AreaClause (γ : ℝ) {U : Window} (h : Fld U) : Prop :=
  let μ := areaLimit γ h
  CirclePatch h (points U) ∧ AreaLimit γ h μ ∧ diffuseSupport (points U) μ ∧
  ∀ (V : Window) (F : ℂ → ℂ) (v : ℂ → ℝ),
    DifferentiableOn ℂ F (points V) → InjOn F (points V) →
    F '' points V ⊆ points U → ContinuousOn v (points U) →
    let g := pullAdd V F
      (fun z => v (F z)+quantumQ γ*Real.log ‖deriv F z‖) h
    let ν := areaLimit γ g
    CirclePatch g (points V) ∧ AreaLimit γ g ν ∧ diffuseSupport (points V) ν ∧
    ν.map F = (weight μ (fun z => Real.exp (γ*v z))).restrict
      (F '' points V)

/-- The length clause for one field. -/
def LineClause (γ : ℝ) (h : Fld dWin) : Prop :=
  let G := reflectedDisk h
  let I := Ioo (-1 : ℝ) 1
  let ν := lengthLimit γ I G
  CirclePatch G (Complex.ofReal '' I) ∧ LengthLimit γ I G ν ∧ diffuseSupport I ν ∧
    ∀ (J : Set ℝ) (f : ℝ → ℝ) (F : ℂ → ℂ) (W : Window),
      IsOpen J → (∀ t ∈ J, (t : ℂ) ∈ points W ∧ F (t : ℂ) = (f t : ℂ)) →
      DifferentiableOn ℂ F (points W) → InjOn F (points W) →
      f '' J ⊆ I →
      let V := win (points W ∩ F ⁻¹' points dWin)
      let h' := pullAdd V F (fun z => quantumQ γ*Real.log ‖deriv F z‖) G
      let ν' := lengthLimit γ J h'
      CirclePatch h' (Complex.ofReal '' J) ∧ LengthLimit γ J h' ν' ∧ diffuseSupport J ν' ∧
      ν'.map f = ν.restrict (f '' J)

/-- Step 6. -/
def StepAreaEnd : Prop := ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ (c c' : ℕ → ℝ),
  Tendsto c atTop (𝓝 1) → Tendsto c' atTop (𝓝 1) →
  ∀ U : Window, Bornology.IsBounded (points U) → ∀ h : Fld U, ChartGood h → ∀ μ,
    HasWindowProperty volume (points U) γ (γ ^ 2 / 2) c c' (areaProc h) μ → AreaClause γ h

/-- Step 7. -/
def StepLineEnd : Prop := ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ (c c' : ℕ → ℝ),
  Tendsto c atTop (𝓝 1) → Tendsto c' atTop (𝓝 1) →
  ∀ h : Fld dWin, ChartGood h → ∀ μ,
    HasWindowProperty volume unitI (γ / 2) (γ ^ 2 / 4) c c' (lineProc h) μ → LineClause γ h

theorem isBounded_dWin : Bornology.IsBounded (points dWin) := by
  change Bornology.IsBounded (interior D)
  exact Metric.isBounded_ball.subset interior_subset

/-- The repaired node 76.1 from the steps. -/
theorem statement_of_steps (h1 : StepChart) (h4 : StepAreaWindow) (h5 : StepLineWindow)
    (h6 : StepAreaEnd) (h7 : StepLineEnd) : Statement := by
  intro γ hγ
  refine ⟨N76_1Readings.quantumReadingsMeasurable γ, fun U _ hU => ?_, ?_⟩
  · obtain ⟨c, c', hc, hc', h4⟩ := h4 γ hγ
    filter_upwards [h1 U hU, h4 U hU] with h hg ⟨μ, hμ⟩
    exact h6 γ hγ c c' hc hc' U hU h hg μ hμ
  · obtain ⟨c, c', hc, hc', h5⟩ := h5 γ hγ
    filter_upwards [h1 dWin isBounded_dWin, h5] with h hg ⟨μ, hμ⟩
    exact h7 γ hγ c c' hc hc' h hg μ hμ

end IGBlueprint.Lib.N76_1Fin
