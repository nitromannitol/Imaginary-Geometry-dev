import IGBlueprint.Lib.N72_3FinDefs

/-!
# Node 72.3: `OldStep` in three parts

* `DenseStep`: before the collision the lifted path has bands at a dense set of times (the comparisons of 72.2, lifted to the cover; `WalkStep` of 72.5
  contains the first two clauses of `Dense`).
* `BandStep`: so the lifted path has a band at the collision, and the lap is the beginning of its right bank.
* `NullStep`: the points of the lap which lie on the left bank have length zero, seen from the target, in a measurable way.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib

/-- `X` is the lift from the opening of the path up to the time `t`. -/
structure LiftAt (r : Radial) (t : ℝ≥0) (X : Curve) : Prop where
  start : X.start = pole
  sub : X.trace ⊆ closure half
  zero : pt 0 ∉ X.trace
  map : X.map coneProjection = r.arc t

/-- **Lifted bands at a dense set of times before the collision.** -/
def Dense (p : ConeProfile) (r : Radial) : Prop := ∀ s t : ℝ≥0, s < t → t ≤ T p r → ∃ v ∈ Ioo s t, ∃ (X : Curve) (W : BankPair), LiftAt r v X ∧ W.encloses X ∧
  pt 0 ∉ W.closed ∧ InjOn coneProjection W.closed

/-- The comparisons of 72.2, lifted. -/
def DenseStep : Prop := ∀ p, Fit p → ∀ᵐ r ∂rad p, Dense p r

/-- **The band at the collision.** -/
def BandStep : Prop := SoundStep → DenseStep → ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → ∃ E W X R, Old r (T p r) E W X R

/-- **The contacts of the lap with the left bank are null.** -/
def NullStep : Prop := ∀ p, Fit p → ∃ D : Set (Rec × ℝ), MeasurableSet D ∧ ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) →
  volume {y | (r.record (markedWord p) (T p r), y) ∈ D} = 0 ∧ ∀ E W X R, Old r (T p r) E W X R →
    ∀ y ∈ Icc (-1 : ℝ) 0, E (realPt y) ∈ (W .left).trace → (r.record (markedWord p) (T p r), y) ∈ D

/-- **`OldStep` from its parts.** -/
theorem oldStep_of (s : SoundStep) (h1 : DenseStep) (h2 : BandStep) (h3 : NullStep) : OldStep := by
  intro p hp
  obtain ⟨D, hD, h4⟩ := h3 p hp
  refine ⟨D, hD, ?_⟩
  filter_upwards [h2 s h1 p hp, h4] with r h5 h6 hf
  obtain ⟨E, W, X, R, h7⟩ := h5 hf
  obtain ⟨h8, h9⟩ := h6 hf
  exact ⟨h8, E, W, X, R, h7, h9 E W X R h7⟩

end IGBlueprint.Lib.N72_3Fin
