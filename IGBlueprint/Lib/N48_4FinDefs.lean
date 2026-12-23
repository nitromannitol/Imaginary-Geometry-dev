import IGBlueprint.Lib.Stm48_4
import IGBlueprint.Lib.N48_4FinMes
import IGBlueprint.S48ConcatData

/-!
# Node 48.4: the statement and the steps

The text is the same in both repositories. The filling enters only through 48.1 and 48.3: `Inp K G` (in `N48_4FinCae`) lists what is used of
them, for a filling `G`, so both forms of the filling are covered.

* `CatStep`: almost every field has an inward ray with the entrance law, one lift of which is the only concatenation in each section.
* `OccStep`: hence `occupiedLow` (measurable strip path, conditional law of the gaps).
* `EntStep`: the canonical version at the inverted field is that ray.

`N48_4FinAsm.cells_from` is the assembly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real

namespace IGBlueprint.Lib.N48_4Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin
open IGBlueprint.Lib.N34_5Fin (Open34_4)
open IGBlueprint.Lib.N36_2Fin (Open34_5)

/-- The statement of 48.4. -/
def Cells : Prop := ∀ (K : ℝ) (u : ℂ), narrow K → ordinaryCells K u

/-- The text of the frozen node. -/
theorem cells_frozen (H : Cells) : IGBlueprint.Lib.Stm.n48_4 := H

/-- The ray `X`, read from the field `g`, has the entrance law with the inverted field. -/
def RayLaw (K : ℝ) (X : PlaneField → PlaneRay) : Prop :=
  HasLawOn (plaw (sd (dual K))) (fun g => (X g, invertedField (ordinaryInversion (dual K))
    (reduceField (ordinaryInversion (dual K)).r (moveField ⊤ 0 0 g)))) (entrance (ordinaryInversion (dual K))) ∧
  Recovers (plaw (sd (dual K))) (fun g => reduceField (ordinaryInversion (dual K)).r (moveField ⊤ 0 0 g)) X

/-- **The concatenation for almost every field.** -/
def CatStep : Prop := Open34_4 → Open34_5 → ∀ (K : ℝ) (G : HGraph), narrow K → Inp K G →
  ∃ X, RayLaw K X ∧ ∀ᵐ h ∂wpField (sd (dual K)).r, Cat K h (X h.rep) ∧ Fac (X h.rep)

/-- **`occupiedLow`** from the sheet of the strip path. -/
def OccStep : Prop := ∀ (K : ℝ) (X : WPField (sd (dual K)).r → PlaneRay), narrow K → AEMeasurable X (wpField (sd (dual K)).r) →
  (∀ᵐ h ∂wpField (sd (dual K)).r, Fac (X h)) → (∀ᵐ h ∂wpField (sd (dual K)).r, ∃ n, Low K h (X h) n) → occupiedLow K (sd (dual K))

/-- **The canonical version is the ray.** -/
def EntStep : Prop := ∀ (K : ℝ) (X : PlaneField → PlaneRay), narrow K → RayLaw K X → ∀ q : Seed, q = ordinaryInversion (dual K) →
  HasLawOn (wpField (sd (dual K)).r) (fun h => (planeVersion q (invertedField q (reduceField q.r h.rep)), invertedField q (reduceField q.r h.rep)))
    (entrance q) ∧
  ∀ᵐ h ∂wpField (sd (dual K)).r, planeVersion q (invertedField q (reduceField q.r h.rep)) = X h.rep

end IGBlueprint.Lib.N48_4Fin
