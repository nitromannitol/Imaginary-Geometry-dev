import MoT.S03A9BG

/-!
# A9b.

Kahane's inequality compares the field on `B_r(z)` with the zero boundary field of a fixed disk plus an independent constant of
variance `b log (1/r) + C`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03A9B

/-- **A9b** (05-field 375-383, 416-424): for every `p > 0` there are `C, D < ∞` with `E μ(B_r(z))^{-p} ≤ C r^{-D}` for all small `r`, uniformly for
the centre `z` in a compact set; the same for the length of short intervals on a flat edge. -/
theorem neg_moments : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {p : ℝ} (hp : 0 < p),
    (∀ (U : Window) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), MoT.Anc.Cont2 g (points U) → IsGaussField U (MoT.Anc.bulkKer g) μ → MoT.Anc.LocGFF U μ →
      ∀ K ⊆ points U, IsCompact K → ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ z ∈ K, ∀ r ∈ Ioo 0 r₀,
        ∫⁻ h, qArea γ h (Metric.ball z r) ^ (-p) ∂μ ≤ ENNReal.ofReal (C * r ^ (-D))) ∧
    ∀ (U : Window) (J : Set ℝ) (g : ℂ → ℂ → ℝ) (μ : Measure (Fld U)), MoT.Anc.FlatEdge U J → MoT.Anc.Cont2 g (points U ∪ MoT.Anc.onLine J) →
      IsGaussField U (MoT.Anc.edgeKer g) μ → MoT.Anc.LocGFFEdge U J μ → ∀ K ⊆ J, IsCompact K → ∃ C D r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ K, ∀ r ∈ Ioo 0 r₀,
        ∫⁻ h, MoT.Anc.edgeLen γ J h (Ioo (x - r) (x + r)) ^ (-p) ∂μ ≤ ENNReal.ofReal (C * r ^ (-D)) := by
  intro γ hγ p hp
  exact ⟨fun U g μ hg hG hμ K hK hc => area_part hγ hp U g μ hg hG hμ K hK hc,
    fun U J g μ hJ hg hG hμ K hK hc => edge_part hγ hp U J g μ hJ hg hG hμ K hK hc⟩

end MoT.S03A9B
