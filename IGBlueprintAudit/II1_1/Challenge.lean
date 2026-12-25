import IGBlueprintAudit.II1_1.Defs.IGBlueprint.Chordal
import IGBlueprintAudit.II1_1.Defs.IGBlueprint.Geometry
import IGBlueprintAudit.II1_1.Defs.IGBlueprint.Derivatives
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsIntegratedSLEPath
import IGBlueprintAudit.Common.QuantumZipper.Loewner.Forward
import IGBlueprintAudit.Common.QuantumZipper.Common.Basic
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsOrderedForceWord
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsIntegratedSLEEvolution
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.AdaptedBefore
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsFilteredBrownianReal
import Std.Tactic.BVDecide.Normalize.Prop
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.ForceWord_ThresholdCondition
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsGeneratingTrace
import IGBlueprintAudit.Common.InteractingSLE.Frozen.Spec.IsFilling
import IGBlueprintAudit.II1_1.Defs.IGBlueprint.Curves
import IGBlueprintAudit.II1_1.Defs.IGBlueprint.Laws
import Mathlib
import IGBlueprintAudit.II1_1.Defs.IGBlueprint.S03Data
import Batteries.Tactic.OpenPrivate

/-! # Imaginary Geometry II, Theorem 1.1: reversibility of SLE_κ(ρ₁;ρ₂), for 0 < κ < 4 and for κ = 4.

This file and the files under `Defs/` and `../Common/` import Mathlib only. Each of those holds the declarations which the statement uses
from one file of the library, under their own names, and imports the same parts of Mathlib as that file. The comparator checks that each of them is identical to the
one the proof is checked against. The theorems are at the end.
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

namespace IGBlueprintAudit.II1_1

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

/-- The same for everything which `AdjacentReversal k a b` uses. -/
def Certified (k a b : ℝ) : Prop :=
  LawExists k (.adjacent a b) ∧ LawExists k (.adjacent b a) ∧
  Reads exchange (adjLaw k b a) ∧
  Reads antiExchange (backwards (adjLaw k a b)) ∧
  ∀ U x y f, ChordChart f U x y → Reads f (adjLaw k a b) ∧ Reads (f ∘ exchange) (adjLaw k b a)

end IGBlueprintAudit.II1_1

open IGBlueprintAudit.II1_1

theorem IGBlueprintAudit.ii_1_1_below_four (k a b : ℝ) (hk : flowing k) (ha : -2 < a) (hb : -2 < b) :
    AdjacentReversal k a b ∧ CurveChoices ∧ Certified k a b := by
  sorry

theorem IGBlueprintAudit.ii_1_1_at_four :
    CurveChoices ∧
    (∀ a b : ℝ, -2 < a → -2 < b → AdjacentReversal 4 a b ∧ Certified 4 a b) ∧
    ∀ w : Word, w.legal → w.atMostOne →
      reverseLaw (chordal 4 w) = chordal 4 w.check ∧
      LawExists 4 w ∧ LawExists 4 w.check ∧
      Reads exchange (backwards (chordal 4 w)) ∧ Measurable changeEnds := by
  sorry
