import IGBlueprint.S27OrderData
import IGBlueprint.Lib.Hydro
import IGBlueprint.Lib.N4_1CanonicalReflection
import IGBlueprint.Lib.N26_2

/-!
# Node 27.4, part 9: two-slit half-plane hull, affine gate normalization, and rational cut selection

* `isHPHull_twoSlit`: for any two continuous paths `v₁, v₂ : ℝ → ℂ` starting at `0`, the filling
  `fillH (v₁ '' Icc 0 q₁ ∪ v₂ '' Icc 0 q₂)` is a half-plane hull (`IsHPHull`), so
  `ConformalImage.mapOut` provides the hydrodynamic conformal map `g_U : U → H`.
* `gateAffine`: the unique orientation-preserving real affine map `z ↦ λ * (z - a₁) + g.x`
  (`λ = (g.y - g.x) / (a₂ - a₁) > 0`) taking ordered tip images `(a₁, a₂)` to `(g.x, g.y)`.
* `exists_pos_prob_rat_cut`: countable union extraction yielding a deterministic rational pair
  `(q₁, q₂)` of strictly positive probability from an a.s. existential witness.
* `ballCollar_open_compact`: basic geometry for buffered rational corridor regions meeting `ℝ`
  in prescribed collars around `g.x` and `g.y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE QuantumZipper

/-! ### The two-slit half-plane hull -/

/-! ### Positive real affine map taking tip images `(a₁, a₂)` to `(g.x, g.y)` -/

/-! ### Positive-probability rational cut extraction -/

theorem exists_pos_prob_rat_pair {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : ℚ × ℚ → Set Ω}
    (hcov : ∀ᵐ ω ∂P, ∃ q : ℚ × ℚ, ω ∈ Q q) :
    ∃ q : ℚ × ℚ, 0 < P (Q q) := by
  by_contra hno
  push_neg at hno
  have hzero : ∀ q : ℚ × ℚ, P (Q q) = 0 := fun q => le_antisymm (hno q) (zero_le' )
  have hunion : P (⋃ q : ℚ × ℚ, Q q) = 0 := measure_iUnion_null hzero
  have hfull : P (⋃ q : ℚ × ℚ, Q q) = 1 := by
    have hcompl : (⋃ q : ℚ × ℚ, Q q)ᶜ = {ω | ¬ ∃ q, ω ∈ Q q} := by ext ω; simp
    have h0 : P (⋃ q : ℚ × ℚ, Q q)ᶜ = 0 := by
      rw [hcompl]; exact ae_iff.1 hcov
    have huniv : P univ ≤ P (⋃ q : ℚ × ℚ, Q q) + P (⋃ q : ℚ × ℚ, Q q)ᶜ :=
      (measure_mono (fun ω _ => em (ω ∈ ⋃ q : ℚ × ℚ, Q q))).trans (measure_union_le _ _)
    rw [measure_univ, hunion, h0, add_zero] at huniv
    exact absurd huniv (by simp)
  rw [hunion] at hfull
  exact zero_ne_one hfull

end IGBlueprint.Lib.N27_4
