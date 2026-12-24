import IGBlueprint.S39Trial
import IGBlueprint.S26Inverse
import IGBlueprint.S35Fusion
import IGBlueprint.Lib.P6cDefs
import IGBlueprint.Lib.P6cCross
import IGBlueprint.Lib.P6cLines
import IGBlueprint.Lib.P6cThick
import IGBlueprint.Lib.P6cZero

/-!
# Imaginary Geometry IV, Theorem 1.10 at kappa = 2: further cases

Printed: D is any domain with harmonically non-trivial boundary, h the field on D with some boundary
data, (z_n) dense, eta_n the flow line from z_n at one angle. The lines determine h.

The steps of a written argument for the cases in which the point at infinity is a single component
of the sphere complement, or there are punctures. The theorems here are proved. Condition
`boundedAtPunctures` (the mean is bounded near every one-point component in the plane) is not in the
print.

* `p6c_lines`, `p6c_thickAtInfinity`: a line which does not tend to infinity has divergent capacity;
  hence the case where the component through infinity has more than one point.
* `p6c_crossing`, `p6c_notThin_lines`, `p6c_notThin`: the complement is not thin at infinity.
* `p6c_nonEscaping`: a step for a complement which is compact in the
  plane and of any kind. It does not give the theorem in that case.

Not stated: the polar part of a complement (not yet read), the complement which is thin and not
polar near infinity, and a mean which is unbounded at a one-point component in the plane, or at
infinity when the complement is compact or thin there (both open).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib.P6b

/-! ### Lines which do not tend to infinity -/

/-- A line has divergent capacity, unless it tends to infinity and infinity is a one-point component
of the sphere complement. -/
theorem p6c_lines {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hu : properMean U m) (hM : boundedAtPunctures U m) :
    ∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, divergent U (Ray.geometry U z (γ x)) ∨
        (goesToInfinity U z (γ x) ∧ IsComp (onSphere U)ᶜ {pole}) :=
  IGBlueprint.Lib.P6c.lines P U m θ h hu hM

/-- The component through infinity has more than one point; punctures are allowed elsewhere. -/
theorem p6c_thickAtInfinity {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hi : p6cThickAtInfinity U) (hu : properMean U m) (hM : boundedAtPunctures U m) :
    (∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, divergent U (Ray.geometry U z (γ x))) ∧
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h :=
  IGBlueprint.Lib.P6c.thickAtInfinity P U m θ h hi hu hM

/-! ### A complement which is not thin at infinity -/

/-- Connected compact sets through one point which reach arbitrarily far have divergent capacity. -/
theorem p6c_crossing (U : Window) (ht : notThinAtInfinity U) (z : ℂ) (K : ℕ → Set ℂ)
    (hK : ∀ n, IsCompact (K n) ∧ IsPreconnected (K n) ∧ K n ⊆ points U)
    (hz : ∀ n, z ∈ K n) (hmono : Monotone K)
    (hfar : ∀ R : ℝ, ∃ n, ∃ v ∈ K n, R < ‖v‖) :
    Tendsto (fun n => capacity U (K n)) atTop atTop :=
  IGBlueprint.PrintedIV.Crossing.crossing U ht z K hK hz hmono hfar

/-- A line which tends to infinity has divergent capacity. No bound on the mean. -/
theorem p6c_notThin_lines {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hu : properMean U m) (ht : notThinAtInfinity U) :
    ∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, goesToInfinity U z (γ x) → divergent U (Ray.geometry U z (γ x)) :=
  IGBlueprint.Lib.P6c.notThin_lines_of p6c_crossing P U m θ h hu ht

/-- The lines determine the field when the complement is not thin at infinity. -/
theorem p6c_notThin {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Window) (m : ℂ → ℝ) (θ : ℝ) (h : Ω → Fld U)
    (hu : properMean U m) (hM : boundedAtPunctures U m) (ht : notThinAtInfinity U) :
    (∀ z γ, ordinarySample P (.proper U m) 2 z θ h γ →
      ∀ᵐ x ∂P, divergent U (Ray.geometry U z (γ x))) ∧
    ∀ z γ, denseRays P m 2 θ z h γ →
      Recovers P (fun x => geometries U z (γ x)) h :=
  IGBlueprint.Lib.P6c.notThin_of p6c_crossing P U m θ h hu hM ht

/-! ### A complement which is compact in the plane, of any kind -/

/-- A label whose line does not escape carries the same integer in both samples. Here the mean is
also bounded near the punctures. -/
theorem p6c_nonEscaping {Ω : Type} [MeasurableSpace Ω] {U : Window} {a : ℂ} {m : ℂ → ℝ} {θ : ℝ}
    {P : Measure Ω} {z w : ℕ → ℂ} {A B : TreeSample U Ω} (d : P6cPair a P m θ z w A B)
    (hM : boundedAtPunctures U m) :
    ∀ᵐ x ∂P, ∀ i, ¬Esc U a (A.additional w x) i →
      (A.bankIndex w x - B.bankIndex w x) i = 0 :=
  IGBlueprint.Lib.P6c.nonEscaping d hM

end IGBlueprint.PrintedIV
