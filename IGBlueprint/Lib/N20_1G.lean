import IGBlueprint.Lib.N20_1Z
import IGBlueprint.Lib.ChartFinC

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # Node 20.1: the one-force radial law is a probability law of good paths

* `prob`: `OneRadial q ρ μ w x` is a probability measure (the image of Wiener measure).
* `good`: almost surely the lifetime is `⊤`, the path is valid, the driver is continuous and the
  gap stays in `[0, 2π]`.
These are the inputs (PROB) and (GOOD) of `N20_1Z.ae_tendsto_tip` and `N20_1Z.ae_compact`.
-/

namespace IGBlueprint.Lib.N20_1G

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.OneRad IGBlueprint.Lib.OneLaw
open IGBlueprint.Lib.RadTransfer

variable {q ρ μ w x : ℝ}

/-- **(PROB)**: the one-force radial law is a probability measure. -/
theorem prob (hρ : -2 < ρ) (hx : x ∈ Icc (0 : ℝ) (2 * π)) :
    IsProbabilityMeasure (OneRadial q ρ μ w x) := by
  obtain ⟨P, hP, hB, -⟩ := exists_wiener
  haveI := hP
  unfold OneRadial
  rw [OneUnique.radial_eq_map hρ hx hB measurable_canonBM0 continuous_canonBM0 canonBM0_zero]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_radProc measurable_canonBM0 continuous_canonBM0 hρ).aemeasurable).2 hP

theorem oneGap_build (G : Angle) (t : ℝ≥0) : (build w x G).oneGap t = G t := by
  simp [Radial.oneGap, build]

/-- **(GOOD)**: almost surely the path is good. -/
theorem good (hq : 0 < q) (hρ : -2 < ρ) (hx : x ∈ Icc (0 : ℝ) (2 * π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x,
      r.life = ⊤ ∧ r.valid ∧ Continuous r.W ∧ ∀ t, r.oneGap t ∈ Icc (0 : ℝ) (2 * π) := by
  obtain ⟨P, hP, hB, hP0⟩ := exists_wiener
  have h2 : ∀ᵐ r ∂OneRadial q ρ μ w x,
      Continuous r.W ∧ ∀ t, r.oneGap t ∈ Icc (0 : ℝ) (2 * π) := by
    refine ae_radial_of_ae hq hρ hx hB hP0
      (p := fun r => Continuous r.W ∧ ∀ t, r.oneGap t ∈ Icc (0 : ℝ) (2 * π)) ?_
    filter_upwards [ae_fin_eq (q := q) (μ := μ) hB measurable_canonBM0 continuous_canonBM0 hρ hx]
      with f ⟨hfin, heq⟩
    refine ⟨(continuous_radProc continuous_canonBM0 hρ f).1, fun t => ?_⟩
    have hgood := goodGap_gapPath continuous_canonBM0 hρ hfin heq
    have hr : radProc q ρ μ w x canonBM0 f = build w x (gapPath q ρ μ x canonBM0 f) := by
      unfold radProc; rw [if_pos hfin]
    rw [hr, oneGap_build]
    exact hgood.2.1 t
  filter_upwards [ChartInst.ae_valid_radial (μ := μ) (w := w) hq hρ hx, h2] with r h1 h2
  exact ⟨h1.1, h1.2, h2⟩

end IGBlueprint.Lib.N20_1G
