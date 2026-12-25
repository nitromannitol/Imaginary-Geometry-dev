import MoT.S15A22M
import MoT.S15A1

/-!
# 15.A22: the path up to the contact chosen by the local time

Prefix `S15A22`. The proof is `S15A22.main` (part M), which takes
the facts of 15.A1 about the clock as hypotheses; here they come from `S15A1.n15_A1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A22

open MoT.Anc MoT.Sk15

/-- **15.A22, the path up to the contact** (`20-incoming` 26-131). Let `k = γ²`, `0 < w < k/2`, `p = 2w/k`. Under the product
of the label measure `ds` and the law of `SLE_k(w-2)`, let `x_s` be the contact at the local time `s` and `T_s` its time. Then `x_s` has the density
`C x^{-p} dx`, and given `x_s = x` the path up to `T_s` is the chordal path with the forces `w-2` at `0+` and `-4` at `x`. -/
theorem n15_A22 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ ℓ, ContactClock γ w ℓ → ∀ F : ℝ × Curve → ℝ≥0∞, Measurable F →
      ∫⁻ a, ∫⁻ s, F (cX ℓ a s, a.segment (cT ℓ a s)) ∂Lev.leb ∂fwdLaw γ w =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (C * x ^ (-(2 * w / γ ^ 2))) * ∫⁻ c, F (x, c) ∂chordal (γ ^ 2) (pointWord w x) := by
  obtain ⟨-, C, hC, h⟩ := MoT.S15A1.n15_A1 hγ hw hw'
  exact ⟨C, hC, fun ℓ hℓ F hF => main hγ hw hw' hC hℓ (h ℓ hℓ).1 (h ℓ hℓ).2.2 hF⟩

end MoT.S15A22
