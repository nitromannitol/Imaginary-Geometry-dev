import IGBlueprintAudit.III1_3.Defs.IGBlueprint.Derivatives
import IGBlueprintAudit.Common.QuantumZipper.Common.Basic
import IGBlueprintAudit.Common.QuantumZipper.Loewner.Forward
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.AdaptedBefore
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsOrderedForceWord
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsGeneratingTrace
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsFilling
import IGBlueprintAudit.III1_3.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.III1_3.Defs.IGBlueprint.Laws
import IGBlueprintAudit.III1_3.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.III1_3.Defs.IGBlueprint.Curves
import Mathlib
import Batteries.Tactic.OpenPrivate

/-! # Imaginary Geometry III, Theorem 1.3: below the threshold the reversal is no SLE_κ′(ρ).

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

/-! ## Statement definitions

Mathlib's `Measure.map` of a map which is not a.e. measurable is not `0`, and `Classical.epsilon` returns something
even when nothing has the property. So the theorems also say that what the definitions above choose exists, and that
what they push forward is a.e. measurable. -/

namespace IGBlueprintAudit.III1_3

/-- For the word `w`: there is exactly one stage law, so `stageLaw q w` is it; almost every stage has a path which is a
curve, and `Stage.path` is a.e. measurable. -/
def LawExists (q : ℝ) (w : Word) : Prop :=
  (∃! μ, IsStageLaw q w μ) ∧
  (∀ᵐ a ∂stageLaw q w, ∃ p : RawCurve, ∀ u : unitInterval, p u = a.fromTime u) ∧
  AEMeasurable Stage.path (stageLaw q w)

/-- Reading the curves of `μ` through `f`: almost every image is a curve, and the map is a.e. measurable. -/
def Reads (f : SphereMap) (μ : Measure Curve) : Prop :=
  (∀ᵐ c ∂μ, ∃ p : RawCurve, ∀ u : unitInterval, p u = f (c.run u)) ∧
  AEMeasurable (fun c : Curve => c.map f) μ

/-- Every curve has a representative of constant clock speed (chosen by `Curve.rep`), the distance does not depend on
the representative, and reversal is a curve and is measurable. -/
def CurveChoices : Prop :=
  (∀ c : Curve, ∃ p : RawCurve, Curve.ofRaw p = c ∧ ∀ t, Curve.clock p t = (t : ℝ) * Curve.clock p 1) ∧
  (∀ p q : RawCurve, Curve.fd (Curve.ofRaw p) (Curve.ofRaw q) = matchCost p q) ∧
  (∀ c : Curve, ∃ p : RawCurve, ∀ u : unitInterval, p u = c.run (1 + (0 - 1) * (u : ℝ))) ∧
  Measurable (fun c : Curve => c.rev)

end IGBlueprintAudit.III1_3

open IGBlueprintAudit.III1_3

theorem IGBlueprintAudit.iii_1_3 (K a b : ℝ) (hK : narrow K) (ha : -2 < a) (hb : -2 < b)
    (h : min a b < crit K) :
    (∀ w : Word, w.ordered → reverseLaw (adjLaw K a b) ≠ chordal K w) ∧
      CurveChoices ∧ Measurable changeEnds ∧
      LawExists K (.adjacent a b) ∧ ∀ w : Word, w.ordered → LawExists K w := by
  sorry
