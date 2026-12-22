import IGBlueprint.S35FusionData

/-!
# Node 35.4: the steps, and the assembly

The four clauses of the statement as separate propositions; each of them stands alone and is proved
in `N35_4FinCho` (chordal) and `N35_4FinRad` (radial) without an open input.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_4FinDefs

open IGBlueprint

/-- The path of an ordered word misses a fixed interior point. -/
def ChordalPoint (q : ℝ) : Prop :=
  ∀ w : Word, w.ordered → ∀ z ∈ H, ∀ᵐ c ∂chordal q w, pt z ∉ c.trace

/-- The path of an ordered word has area zero. -/
def ChordalArea (q : ℝ) : Prop :=
  ∀ w : Word, w.ordered → ∀ᵐ c ∂chordal q w, volume c.finiteTrace = 0

/-- The radial path of a legal word misses a fixed point other than its target. -/
def RadialPoint (q : ℝ) : Prop :=
  ∀ (a : CircleWord) (μ : ℝ), a.legal → -2 < a.total →
    ∀ z ∈ D, z ≠ 0 → ∀ᵐ r ∂radial q μ a, pt z ∉ r.path.trace

/-- The radial path of a legal word has area zero. -/
def RadialArea (q : ℝ) : Prop :=
  ∀ (a : CircleWord) (μ : ℝ), a.legal → -2 < a.total →
    ∀ᵐ r ∂radial q μ a, volume r.path.finiteTrace = 0

theorem assemble (q : ℝ) (h1 : ChordalPoint q) (h2 : ChordalArea q) (h3 : RadialPoint q)
    (h4 : RadialArea q) :
    (∀ w : Word, w.ordered →
      (∀ z ∈ H, ∀ᵐ c ∂chordal q w, pt z ∉ c.trace) ∧
      ∀ᵐ c ∂chordal q w, volume c.finiteTrace = 0) ∧
    ∀ (a : CircleWord) (b : ℝ), a.legal → -2 < a.total →
      let P := radial q (b/Real.sqrt q) a
      (∀ z ∈ D, z ≠ 0 → ∀ᵐ r ∂P, pt z ∉ r.path.trace) ∧
      ∀ᵐ r ∂P, volume r.path.finiteTrace = 0 :=
  ⟨fun w hw => ⟨h1 w hw,h2 w hw⟩,fun a b ha hc => ⟨h3 a _ ha hc,h4 a _ ha hc⟩⟩

end IGBlueprint.Lib.N35_4FinDefs
