import MoT.S15A22

/-!
# Section 15: the pieces 15.A1 to 15.A6 (`P_w = W_w` for `w < k/2`)

The route is that 2.1, confirmed 1: the contact is chosen by the local time of the driver.
Letters: `k = γ²`, `0 < w < k/2`, `p = 2w/k`, `T_s = cT ℓ a s`, `x_s = cX ℓ a s`, `f_v = contactChart ℓ a v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.GermZeroOne (IsTrivialSigma)
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

open MoT.Anc

/-- **15.A2**, put together. -/
theorem n15_A2 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    AEMeasurable (fun x => chordal (γ ^ 2) (pointWord w x)) (volume.restrict (Ioi 0)) ∧
    (∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), IsProbabilityMeasure (chordal (γ ^ 2) (pointWord w x)) ∧
      ∀ᵐ c ∂chordal (γ ^ 2) (pointWord w x), c.Simple ∧ c.start = pt 0 ∧ c.finish = realPt x ∧ c.trace ⊆ closure half) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ, ContactClock γ w ℓ → ∀ F : ℝ × Curve → ℝ≥0∞, Measurable F →
      ∫⁻ a, ∫⁻ s, F (cX ℓ a s, a.segment (cT ℓ a s)) ∂Lev.leb ∂fwdLaw γ w =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (C * x ^ (-(2 * w / γ ^ 2))) * ∫⁻ c, F (x, c) ∂chordal (γ ^ 2) (pointWord w x) :=
  ⟨(MoT.S15A21.n15_A21 hγ hw hw').1, (MoT.S15A21.n15_A21 hγ hw hw').2, MoT.S15A22.n15_A22 hγ hw hw'⟩

end MoT.Sk15
