import IGBlueprint.Lib.N26_2R
import IGBlueprint.Lib.N26_6Base
import IGBlueprint.S24WindowData

/-!
# Node 26.6, first part: the reduction and the transverse profile

* Reduction. By the weak reflection of 26.2 (`removable_of_weak_chart`), `oddAcross r f`
  follows once `∫ Δψ · oddExt f = 0` for every smooth odd test `ψ` in `B(0, r)`
  (`n26_6_of_odd`, through the smooth form `weak_of_odd_smooth` of `weak_of_odd`).
* The profile. For a bump `β` in `(1/2, 1)` with `∫ β = 1` put `B(t) = ∫₀ᵗ s β(s) ds`,
  `G = B / t²` and `θ(t) = ∫₀ᵗ G`. Then `θ` is `C²`, vanishes on `t ≤ 1/2`, and
  `2 θ' + t θ'' = β` (`two_Gp_add`). For `t ≥ 1`: `θ(t) = 1 - B(1)/t`, `t θ'(t) = B(1)/t`,
  `t² θ''(t) = -2 B(1)/t`, and `t θ'` and `t² θ''` are bounded. With `Θ_ε(z) = θ(Im z / ε)` the
  cutoff error of an odd test `ψ` then reads, to leading order, as the transverse test
  `∂_y ψ(x, 0) · ε⁻¹ β(Im z / ε)`. This is the dyadic test of `weakZero` at `ε = 2⁻ⁿ`.
* `bumpIn_spec`: the fixed bump of §24 exists.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Laplacian
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N26_6

open IGBlueprint IGBlueprint.Lib.N26_2

/-- **Reduction of 26.6** to smooth odd tests. -/
theorem n26_6_of_odd {r : ℝ} {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f) (hb : chartBound f r)
    (hodd : ∀ ψ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Metric.ball (0 : ℂ) r → (∀ z, ψ (conj z) = -ψ z) →
      ∫ z, Δ ψ z * oddExt f z = 0) :
    oddAcross r f :=
  (removable_of_weak_chart hf hb fun _ hφ =>
    weak_of_odd_smooth (locallyIntegrableOn_oddExt hf hb) (oddExt_conj f) hodd hφ).1


end IGBlueprint.Lib.N26_6
