import IGBlueprint.Lib.N28_2FinPerDef

/-!
# Node 28.2, piece P7: the first landing after a cut

`GateFirst k`: in a reference gate `a`, `b` with the root of `b` on the side `e`, look at the first contact of `b`
with the arc of `a` up to a time a little after the contact. If `b` arrives from the side `e` and lands there, on
whatever side `E`, then the gate is ordered and `E` is the side opposite to `e`. There is no hypothesis on the heights.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N28_2P7

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N28_2FinPer

/-- **A first arrival from the side `e` which lands is ordered and lands on the opposite side.** -/
def GateFirst (k : ℝ) : Prop :=
  ∀ (α β : ℝ) (e : Side), ∀ᵐ h ∂(gateOf k 0 e.sign α β).steps.law,
    let a := (gateOf k 0 e.sign α β).first k h; let b := (gateOf k 0 e.sign α β).second k h
    ∀ t ∈ Ioo (0 : ℝ) 1, ∀ τ ∈ Ioo (0 : ℝ) 1, a.pos t = b.pos τ →
      (∃ S ∈ Ioo t 1, ∀ v ∈ Ico 0 τ, ∀ s ∈ Icc 0 S, a.pos s ≠ b.pos v) →
      (∃ f : Flattening, f.straight a t ∧ f.fromSide e b τ) →
      ∀ (D : Set ℂ) (u : ℂ) (N : Nest) (E : Side) (χ : ℂ → ℂ), IsOpen D → D ⊆ H → N.valid →
        Lands D (a.earlier 1 ∪ b.earlier τ) u N E b.pos τ χ →
          (gateOf k 0 e.sign α β).ordered k e ∧ E = e.opp

end IGBlueprint.Lib.N28_2P7
