import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.S19Data
import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.Laws
import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.Curves
import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.IV1_18.Defs.QuantumZipper.Loewner.Forward
import IGBlueprintAudit.IV1_18.Defs.QuantumZipper.Common.Basic
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.IsGeneratingTrace
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.IsFilling
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import IGBlueprintAudit.IV1_18.Defs.InteractingSLE.Frozen.Spec.AdaptedBefore
import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.Geometry
import Mathlib
import IGBlueprintAudit.IV1_18.Defs.IGBlueprint.S03Data
import Batteries.Tactic.OpenPrivate

/-! # Imaginary Geometry IV, Theorem 1.18: reversibility above κ′ = 8.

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

namespace IGBlueprintAudit.IV1_18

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

end IGBlueprintAudit.IV1_18

open IGBlueprintAudit.IV1_18

theorem IGBlueprintAudit.iv_1_18 (K a b : ℝ) (hK : 8 < K) (ha : -2 < a) (hb : -2 < b) :
    (antiSymmetric (adjLaw K a b) ↔ a = K/4-2 ∧ b = K/4-2) ∧
      CurveChoices ∧ LawExists K (.adjacent a b) ∧
      ∀ s : ℝ, 0 < s → Reads (dilation s ∘ antiExchange) (backwards (adjLaw K a b)) := by
  sorry
