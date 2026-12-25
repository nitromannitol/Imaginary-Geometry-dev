import MoT.S03A3E

/-!
# A3.

The text: "On compact subsets the field evaluated on any smooth test of scale `r` with rescaled `C⁴` norm
bounded by one (including the factor `r⁻²` in the original density) is `O(r^{-1/2})` almost surely,
uniformly in its location and shape. [...] Near the edge use reflection."

Differences from the plan, all in the direction of more strength:
* only the rescaled `C¹` norm of the test is used (`IsBump`), not the `C⁴` norm;
* no compact set `K`: the constant is good for all `z`, `r` with `B(z, 2r) ⊆ U`;
* `U` is any bounded open set, not only the disk; all `r > 0`, not only `r < 1/2`.
The literal forms are `UnifTest.scaled` and `UnifTest.density`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A3

open MoT.S03F1 MoT.S03F2

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- **A3, zero boundary field** `Z` on a bounded open set `U`: almost surely there is `C` with
`|(Z, ψ)| ≤ C A r^{3/2}` for all bumps `ψ` of size `r` and height `A` at all `z` with `B(z, 2r) ⊆ U`. -/
theorem uniform_test {U : Window} (hU : Bornology.IsBounded (points U)) {Z : Ω → Fld U}
    (hZ : LQGMetric.IsZeroBoundaryGFF U Z P) : ∀ᵐ ω ∂P, UnifTest U (Z ω) :=
  uniform_test_aux hU hZ

/-- **A3 for the local field of a cell**: the zero boundary field of a disk, and the mixed field of a
half-disk. For the half-disk the tests have support in the open half-disk, and `z` is any point with
`B(z, 2r)` in the whole disk; so `z` may lie on the flat side. -/
theorem uniform_test_cell (C : Cell) {Z : Ω → Fld C.dom} (hZ : C.IsLocal P Z) :
    ∀ᵐ ω ∂P, UnifTest C.full (Z ω) :=
  uniform_test_cell_aux C hZ

/-- **A3, literal form**: `ψ(w) = g((w - z)/r)` with `g` supported in the unit disk, `‖g‖_{C⁴} ≤ 1`. -/
theorem UnifTest.scaled {V U : Window} {h : Fld V} (H : UnifTest U h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (r : ℝ) (g : ℂ → ℝ), 0 < r → Metric.ball z (2 * r) ⊆ points U →
      ContDiff ℝ 4 g → tsupport g ⊆ Metric.ball 0 1 →
      (∀ n ≤ 4, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ 1) →
      ∀ ψ : Test V, (∀ w, ψ w = g ((w - z) / r)) → |h ψ| ≤ C * r ^ (3 / 2 : ℝ) := by
  obtain ⟨C, hC, h1⟩ := scaled_aux H
  refine ⟨C, hC, fun z r g hr hb hg hs hn ψ hψ => ?_⟩
  simpa using h1 z r 1 g hr zero_le_one hb hg hs hn ψ (by simpa using hψ)

/-- **A3, form of the text**: the density `r⁻² g((w - z)/r)` has pairing at most `C r^{-1/2}`. -/
theorem UnifTest.density {V U : Window} {h : Fld V} (H : UnifTest U h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : ℂ) (r : ℝ) (g : ℂ → ℝ), 0 < r → Metric.ball z (2 * r) ⊆ points U →
      ContDiff ℝ 4 g → tsupport g ⊆ Metric.ball 0 1 →
      (∀ n ≤ 4, ∀ x, ‖iteratedFDeriv ℝ n g x‖ ≤ 1) →
      ∀ ψ : Test V, (∀ w, ψ w = (r ^ 2)⁻¹ * g ((w - z) / r)) → |h ψ| ≤ C * r ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC, h1⟩ := scaled_aux H
  refine ⟨C, hC, fun z r g hr hb hg hs hn ψ hψ => ?_⟩
  refine (h1 z r (r ^ 2)⁻¹ g hr (by positivity) hb hg hs hn ψ hψ).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
  norm_num

end MoT.S03A3
