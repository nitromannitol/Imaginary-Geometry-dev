import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.S74ReversalData
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.PlaneGrowth
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.RadialMarkov
import IGBlueprintAudit.IV1_20.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Radial
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_20.Defs.IGBlueprint.S73ChangesData
import Mathlib
import Batteries.Tactic.OpenPrivate

/-! # Imaginary Geometry IV, Theorem 1.20: reversibility of whole-plane SLE.

This file and the files under `Defs/` and `../Common/` import Mathlib only. Each of those holds the declarations which the statement uses
from one file of the library, under their own names, and imports the same parts of Mathlib as that file. The comparator checks that each of them is identical to the
one the proof is checked against. The theorem is at the end.
-/

/-! ## The statement -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

open IGBlueprint

/-! ## Statement definitions -/

namespace IGBlueprintAudit.IV1_20

/-- The two chosen laws exist and are unique, the whole-plane path ends at infinity,
and the map along which `wpTrace` pushes the law forward is a.e. measurable. -/
def LawsExist (q ρ μ : ℝ) : Prop :=
  (∀ (ν : ℝ) (a : CircleWord), a.ordered → ∃! P, RadialLaw q ν a P) ∧
  (∃! P, PlaneLaw q ρ μ P) ∧
  (∀ᵐ e ∂wpLaw q ρ μ, Tendsto (pt ∘ e.η) atTop (𝓝 pole)) ∧
  AEMeasurable PlaneRay.path (wpLaw q ρ μ)

/-- `Curve.rep`, which `Curve.run` and the maps of curves read, is picked by `Classical.epsilon`: every curve has
one and only one representative of constant clock speed. -/
def RepExists : Prop :=
  ∀ c : Curve, ∃! p : RawCurve, Curve.ofRaw p = c ∧ ∀ t : unitInterval, Curve.clock p t = (t : ℝ) * Curve.clock p 1

end IGBlueprintAudit.IV1_20

theorem IGBlueprintAudit.iv_1_20 (q ρ μ : ℝ)
    (h : (0 < q ∧ q < 4 ∧ -2 < ρ) ∨ (4 < q ∧ q ≤ 8 ∧ q/2-4 ≤ ρ)) :
    IGBlueprintAudit.IV1_20.LawsExist q ρ μ ∧ IGBlueprintAudit.IV1_20.LawsExist q ρ (-μ) ∧
    Measurable invertedReverse ∧ Measurable (conjugateCurve ∘ invertedReverse) ∧
    IGBlueprintAudit.IV1_20.RepExists ∧
    ordinaryReverse q ρ μ := by
  sorry
