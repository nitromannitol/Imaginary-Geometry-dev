import IGBlueprint.PlaneSwitches
import IGBlueprint.Lib.N40_3FinDefs
import IGBlueprint.Lib.N40_2RepTurnA
import IGBlueprint.SectorGaps

/-!
# Node 40.4: the switched graph in each occupied component: the statement and its steps

`Stm40_4` is the statement of node 40.4 in the wording of the shared repository.

The steps; each of them stands alone:
* `WordStep`: the words in a gap.
* `ShiftStep`: the run of a field shifted by a multiple of the period is the run, with the index of the ray changed.
* `ShapeStep`: the gaps between the two walls.
* `VisitStep`: a switched ray runs through each gap, in order.
* `FieldStep`: given the walls, the fields in the gaps are independent, with the stated law.
* `EntryStep`: the field in a gap is independent of the switched ray up to its entry.
* `FollowStep`: given the entry, the piece in the gap is the ordinary switched path of the field of the gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N40_4Fin

export IGBlueprint.StrictPlan (line beforeGap follows throughGap)
export IGBlueprint (gapGraphs)

open IGBlueprint
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N40_2Rep (tw)

/-! ### The statement -/

/-- The shared statement of node 40.4. -/
def Stm40_4 : Prop :=
  ∀ (K : ℝ) (p : Seed) (C : Set StrictPlan), p.sector K → C.Countable → (∀ u ∈ C, u.valid) →
    let k := p.q
    let X := sectorField p
    let W := sectorWalls p ∘ X
    (∀ θ ∈ strictAngles,
      let a := (gapHeights k).word k 0 θ
      a.ready ∧ ∀ e, ∀ v : ℝ, 0 ≤ v → a.cum e v = (gapWeights k θ).cum e v) ∧
    (∀ᵐ h ∂wpField p.r, sectorShape K p (W h) ∧
      ∀ u ∈ C, visitsGaps p (W h) (line u p (X h)).packedLine) ∧
    Conditional (wpField p.r) W X (gapGraphs p C)

/-! ### The steps -/

/-- The walls, as a function of the field. -/
abbrev walls (p : Seed) : WPField p.r → Walls := sectorWalls p ∘ sectorField p

/-- The words in a gap. -/
def WordStep : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → ∀ θ ∈ strictAngles,
  let a := (gapHeights p.q).word p.q 0 θ
  a.ready ∧ ∀ e, ∀ v : ℝ, 0 ≤ v → a.cum e v = (gapWeights p.q θ).cum e v

/-- The held ray with another index. -/
def turned (m : ℤ) (c : HeldRay) : HeldRay :=
  ⟨c.e.addIndex m, c.stages, fun t => tw (-(2 * π * m)) (c.marks t), c.angle, c.done⟩

/-- **Another section of the field.** The run of the field shifted by `m` periods is the run with the index changed by `m`. -/
def ShiftStep : Prop := ∀ (K : ℝ) (p : Seed) (u : StrictPlan), p.sector K → u.valid →
  ∀ᵐ h ∂wpField p.r, ∀ m : ℤ, run u p (shift h.rep (m * p.r)) = turned m (run u p h.rep)

/-- **The gaps between the two walls.** -/
def ShapeStep : Prop := ∀ (K : ℝ) (p : Seed), p.sector K → ∀ᵐ h ∂wpField p.r, sectorShape K p (walls p h)

/-- **A switched ray runs through each gap, in order.** -/
def VisitStep : Prop := ∀ (K : ℝ) (p : Seed) (u : StrictPlan), p.sector K → u.valid →
  ∀ᵐ h ∂wpField p.r, visitsGaps p (walls p h) (line u p (sectorField p h)).packedLine

/-- **The fields in the gaps, given the walls.** -/
def FieldStep : Prop := ∀ (K : ℝ) (p : Seed), p.sector K →
  Conditional (wpField p.r) (walls p) (sectorField p) fun d J =>
    AcrossLenses J (fun l => l.occupied p d) (fun l => l.field p 0) ∧
      ∀ l : Lens, l.occupied p d → HasLawOn J (l.field p 0) (gapHeights p.q).law

/-- **The field in a gap, given the walls and the switched ray up to the entry.** -/
def EntryStep : Prop := ∀ (K : ℝ) (p : Seed) (u : StrictPlan), p.sector K → u.valid →
  Conditional (wpField p.r) (walls p) (sectorField p) fun d J => ∀ l : Lens, l.occupied p d →
    Conditional J (beforeGap u p l) id fun _ μ => HasLawOn μ (l.field p 0) (gapHeights p.q).law

/-- **The switched path in a gap.** -/
def FollowStep : Prop := ∀ (K : ℝ) (p : Seed) (u : StrictPlan), p.sector K → u.valid →
  Conditional (wpField p.r) (walls p) (sectorField p) fun d J => ∀ l : Lens, l.occupied p d →
    Conditional J (beforeGap u p l) id fun _ μ =>
      ∃ T : ℕ → OwnTest, (∀ n, (T n).valid) ∧ ∀ᵐ h ∂μ, follows u p l h T

end IGBlueprint.Lib.N40_4Fin
