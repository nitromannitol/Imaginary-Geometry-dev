import IGBlueprint.S32ContourData
import IGBlueprint.Lib.N32_1FinDefs
import IGBlueprint.Lib.N31_7FinDefs

/-!
# Node 32.2: definitions and steps

`S` is a countable set of seeds which contains the dyadic points, `e`, `e'` are the rays of the two angles `±π/2` from these
seeds (`World` of node 32.1) and `Lt e` is their order.

* `Thru S r T η`: the curve `η` passes through each `u ∈ S` at the time `T u`, and the times have the order `r` and are dense.
* `Filled e e' S T η`: the topological properties of this curve.
* `Full e e' S c T`: the contour `c` parametrized by area, with all properties used for the frozen statement.

The steps, each a `def … : Prop`.
* `GapStep` (deterministic): finitely many seeds separate all pairs of seeds of a disc which are not close to each other.
* `LineStep` (order and topology only): the extension to a continuous curve.
* `FillStep` (deterministic): the properties `Filled`, from the winding of the walks.
* `ClockStep` (measure theory only): the parametrization by area.
* `OrderStep`, `NullStep`, `AreaStep` (almost sure): the order is measurable, the rays have area zero, and both sides of the
  origin have infinite area.
* `ReadStep`, `LawStep`, `ExtStep` (no probability): the contour is a measurable function of the order, the set of the frozen
  second clause is measurable, and the uniqueness clause.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N32_2Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N31_2Fin (Nets)
open IGBlueprint.Lib.N31_7Fin (Fork tr)

/-- The curve `η` passes through the points of `S` at the times `T`, which are dense and have the order `r`. -/
structure Thru (S : Set ℂ) (r : ℂ → ℂ → Prop) (T : ℂ → ℝ) (η : ℝ → ℂ) : Prop where
  cont : Continuous η
  dense : Dense (T '' S)
  lt : ∀ u ∈ S, ∀ v ∈ S, r u v ↔ T u < T v
  val : ∀ u ∈ S, η (T u) = u

/-- The set `B` is the closure of its interior and is the region about which `W` has nonzero winding. -/
def Cell (W : Curve) (B : Set ℂ) : Prop :=
  B = closure (interior B) ∧ frontier B ⊆ W.finiteTrace ∧
    ∀ w ∉ W.finiteTrace, W.winds w (W.indexAt w) ∧ (w ∈ B ↔ W.indexAt w ≠ 0)

/-- The topological properties of the curve through the seeds. -/
structure Filled (e e' : ℂ → PlaneRay) (S : Set ℂ) (T : ℂ → ℝ) (η : ℝ → ℂ) : Prop where
  bot : Tendsto η atBot (Bornology.cobounded ℂ)
  top : Tendsto η atTop (Bornology.cobounded ℂ)
  surj : Function.Surjective η
  once : ∀ u ∈ S, ∀ t, η t = u → t = T u
  cell : ∀ u ∈ S, ∀ v ∈ S, Lt e u v → Cell (wlk e e' u v) (η '' Icc (T u) (T v))
  solid : ∀ s t, s < t → (interior (η '' Icc s t)).Nonempty
  twice : ∀ s t, s ≠ t → η s = η t → ∃ u ∈ S, ∃ v ∈ S, Lt e u v ∧ η s ∈ (wlk e e' u v).finiteTrace

/-- The contour parametrized by area, with its visits to the points of `S`. -/
structure Full (e e' : ℂ → PlaneRay) (S : Set ℂ) (c : Contour) (T : ℂ → ℝ) : Prop where
  thru : Thru S (Lt e) T c.η
  area : c.atArea
  zero : T 0 = 0
  once : ∀ u ∈ S, ∀ t, c.η t = u → t = T u
  cell : ∀ u ∈ S, ∀ v ∈ S, Lt e u v → Cell (wlk e e' u v) (c.η '' Icc (T u) (T v))

section Steps

/-- **Step 1: finitely many seeds separate the pairs which are not close.** -/
def GapStep : Prop := ∀ k e e' S, World k e e' S → dyadicSeeds ⊤ ⊆ S → Nets (pth e) →
  (∀ v ∈ S, Fork (pth e v) (pth e)) → ∀ R ε : ℝ, 0 < ε → ∃ Z ⊆ S, Z.Finite ∧
    ∀ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ R → ‖y‖ ≤ R → ε ≤ dist x y → Lt e x y → ∃ z ∈ Z, Lt e x z ∧ Lt e z y

/-- **Step 2: the extension to the line.** No rays: `r` is a dense order without ends on a countable set of points. -/
def LineStep : Prop := ∀ (S : Set ℂ) (r : ℂ → ℂ → Prop), S.Countable → S.Nonempty →
  (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (r u v ↔ ¬ r v u)) → (∀ u ∈ S, ¬ r u u) →
  (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, r u v → r v w → r u w) →
  (∀ u ∈ S, ∀ v ∈ S, r u v → ∃ w ∈ S, r u w ∧ r w v) → (∀ v ∈ S, ∃ u ∈ S, ∃ w ∈ S, r u v ∧ r v w) →
  (∀ u ∈ S, ∀ v ∈ S, r u v → Bornology.IsBounded {a ∈ S | r u a ∧ r a v}) →
  (∀ R ε : ℝ, 0 < ε → ∃ Z ⊆ S, Z.Finite ∧
    ∀ x ∈ S, ∀ y ∈ S, ‖x‖ ≤ R → ‖y‖ ≤ R → ε ≤ dist x y → r x y → ∃ z ∈ Z, r x z ∧ r z y) →
  ∃ (T : ℂ → ℝ) (η : ℝ → ℂ), Thru S r T η

/-- **Step 3: the topological properties, from the winding of the walks.** -/
def FillStep : Prop := ∀ k e e' S, World k e e' S → dyadicSeeds ⊤ ⊆ S → Nets (pth e) → Nets (pth e') →
  ∀ T η, Thru S (Lt e) T η → Filled e e' S T η

/-- **Step 4: the clock.** -/
def ClockStep : Prop := ∀ η : ℝ → ℂ, Continuous η → (∀ s t, s < t → (interior (η '' Icc s t)).Nonempty) →
  volume {p | ∃ s t, s ≠ t ∧ η s = p ∧ η t = p} = 0 →
  ∀ t₀, volume (η '' Iic t₀) = ⊤ → volume (η '' Ici t₀) = ⊤ →
    ∃ G : ℝ ≃o ℝ, G t₀ = 0 ∧ ∀ s t, s ≤ t → volume (η '' Icc s t) = ENNReal.ofReal (G t - G s)

/-- **Step 5: the order of two dyadic points is a measurable event.** -/
def OrderStep : Prop := ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
  ∀ u ∈ dyadicSeeds ⊤, ∀ v ∈ dyadicSeeds ⊤, NullMeasurableSet {h | Lt (rays F (π / 2) h) u v} (plaw (sd k))

/-- **Step 6: a ray has area zero.** -/
def NullStep : Prop := ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
  ∀ (θ : ℝ) (u : ℂ), ∀ᵐ h ∂plaw (sd k), volume (tr (pth (rays F θ h) u) u) = 0

/-- **Step 7: both sides of the origin have infinite area**, by the invariance of the law under dilations. -/
def AreaStep : Prop := ∀ {k : ℝ}, flowing k → ∀ {F : WPField (sd k).r → PlaneRay}, PlaneVersion (sd k) F →
  ∀ᵐ h ∂plaw (sd k), volume (closure {u ∈ dyadicSeeds ⊤ | Lt (rays F (π / 2) h) u 0}) = ⊤ ∧
    volume (closure {u ∈ dyadicSeeds ⊤ | Lt (rays F (π / 2) h) 0 u}) = ⊤

/-- **Step 8: the contour is read from the order of its marks.** -/
def ReadStep : Prop := ∀ (q : ℕ → ℂ) (i₀ : ℕ), ∃ Θ : (ℕ → ℕ → Bool) → ℝ → ℂ, (∀ t, Measurable fun C => Θ C t) ∧
  ∀ (C : ℕ → ℕ → Bool) (c : Contour) (T : ℕ → ℝ), Continuous c.η → c.areaTime → DenseRange T →
    (∀ i j, C i j = true ↔ T i < T j) → (∀ i, c.η (T i) = q i) → T i₀ = 0 → Θ C = c.η

/-- **Step 9: the set of the second clause is measurable.** -/
def LawStep : Prop := MeasurableSet {c : Contour | c.atArea ∧ c.centered}

/-- **Step 10: the clause on uniqueness.** -/
def ExtStep : Prop := ∀ (c : Contour) (z : SeedList) (r : LeafOrder), c.areaTime → c.ordered z r → c.uniqueExtension z r

end Steps

end IGBlueprint.Lib.N32_2Fin
