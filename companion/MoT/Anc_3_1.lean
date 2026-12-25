import MoT.Sk03JoinB

/-!
# Lemma 3.1 of the text (`l:gmc`, `05-field.tex` lines 197 to 222): quantum area and quantum length
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Anc

/-- **Lemma 3.1.** `0 < γ < 2`, `k = γ²`; `λ = γ` for area, `λ = γ/2` for length.

*Rules.* For every law `μ` of fields on an open set `U` which are locally a GFF plus a continuous function (up to a flat free edge `J` for
the length), `μ`-almost every field has this property, on ONE event for all continuous additions (also random ones, chosen from the
field) and all conformal charts at once: area and length exist as limits, are diffuse with full support, an addition `u` multiplies them by
`e^{λu}`, and a chart carries them along (`AreaRule`, `EdgeRule`). The choice of the measures is Borel.

*Circles.* In each fixed chart the area is the limit along dyadic circle averages, DMS (1.1), and the length of the mixed field of a
half-disk is the limit along dyadic semicircle averages, DMS (1.2) (a semicircle average of the mixed field is the circle average of its
even extension).

*Mean.* If the covariance is `-log|z-w| + g` (`-log|z-w| - log|z-w̄| + g` at the edge), `g` continuous, the mean is `e^{λ²R/2}` times Lebesgue
measure, `R(z) = g(z,z)`.

*Moments.* `0 < q < min(1, 2/k)`: the area of a compact set which reaches a free edge has a finite `q`-moment; the same on the unit bands of
the lateral field of the strip, uniformly in the position; on the cylinder for `0 < q ≤ 1`; the length of the lateral field on unit
intervals of either bank has a finite mean, uniformly.

Repairs: G1 (the class of fields is `LocGFF`, `LocGFFEdge`), G2 (one event, then all `u`), G3 (the measures are those of the
averaged rule, the circles enter in a fixed chart only). Stronger than the text: `μ` may be infinite; compact sets instead of rectangles;
the cylinder also with `q = 1` (used in Sections 4, 22, 24). -/
theorem anc_3_1 {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    -- rules
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ᵐ h ∂μ, AreaRule γ U h) ∧
    (∀ (U : Window) (J : Set ℝ) (μ : Measure (Fld U)), FlatEdge U J → LocGFFEdge U J μ → ∀ᵐ h ∂μ, EdgeRule γ U J h) ∧
    -- the choice is Borel
    (∀ U : Window, Measurable (qArea γ : Fld U → Measure ℂ)) ∧
    (∀ (U : Window) (J : Set ℝ), FlatEdge U J → Measurable (edgeLen γ J : Fld U → Measure ℝ)) ∧
    -- circles
    (∀ (U : Window) (μ : Measure (Fld U)), LocGFF U μ → ∀ᵐ h ∂μ, qArea γ h = areaLimit γ h) ∧
    (∀ (x r : ℝ), 0 < r → ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : Ω → Fld (ballW x r)),
      GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, edgeLen γ (Ioo (x - r) (x + r)) (S03F1.evenFld (halfBallW x r) (Z ω)) =
        lengthLimit γ (Ioo (x - r) (x + r)) (S03F1.evenFld (ballW x r) (Z ω))) ∧
    -- mean
    (∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), Cont2 g (points U) → IsGaussField U (bulkKer g) μ → LocGFF U μ →
      ∀ B ⊆ points U, MeasurableSet B →
        ∫⁻ h, qArea γ h B ∂μ = ∫⁻ z in B, ENNReal.ofReal (Real.exp (γ ^ 2 * g z z / 2))) ∧
    (∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
      IsGaussField U (edgeKer g) μ → LocGFFEdge U J μ → ∀ B ⊆ J, MeasurableSet B →
        ∫⁻ h, edgeLen γ J h B ∂μ = ∫⁻ x in B, ENNReal.ofReal (Real.exp ((γ / 2) ^ 2 * g x x / 2))) ∧
    -- moments
    (∀ q : ℝ, 0 < q → q < min 1 (2 / γ ^ 2) →
      (∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), FlatEdge U J → Cont2 g (points U ∪ onLine J) →
        IsGaussField U (edgeKer g) μ → LocGFF U μ → ∀ K ⊆ points U ∪ onLine J, IsCompact K →
          ∫⁻ h, qArea γ h K ^ q ∂μ < ⊤) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ, ∫⁻ Y, qArea γ (latField γ Y) (band x) ^ q ∂gaussField hWin latH ≤ C) ∧
    (∀ q : ℝ, 0 < q → q ≤ 1 → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
      ∫⁻ Y, planeArea γ (latField γ Y) (band x) ^ q ∂gaussField ⊤ latC ≤ C) ∧
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (s : Side) (x : ℝ),
      ∫⁻ Y, bankLen γ (latField γ Y) s (Icc (Real.exp x) (Real.exp (x + 1))) ∂gaussField hWin latH ≤ C :=
  MoT.Sk03.lem3_1 hγ

end MoT.Anc
