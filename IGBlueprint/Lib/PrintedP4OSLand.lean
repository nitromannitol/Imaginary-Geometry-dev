import IGBlueprint.Lib.PrintedP4OSRayArcs
import IGBlueprint.Lib.N31_7FinHeRay
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.N43_1FinCut
import IGBlueprint.S43Landing

/-!
# Every ray lands on the real line or at infinity

The sample of a ray is the ray of node 43.2, which lands on the frontier of the half-plane.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.PrintedIV.OneSidedLife

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib

/-- **A ray lands**, whether its life is bounded or not.  `Landing` follows. -/
theorem ae_landing {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (k : ℝ) (hk : flowing k) (b : Steps)
    (hb : b.valid) (h : Ω → HField) (hlaw : HasLawOn P h b.law) (z : ℂ) (hz : z ∈ H) (θ : ℝ) (γ : Ω → Ray)
    (hγ : RaySample (.proper hWin b.mean) (.flow k 0 0) P z θ h γ) :
    ∀ᵐ ω ∂P, (∃ w : ℝ, Tendsto (rpos (γ ω) z) (late (life (γ ω) z)) (𝓝 (w : ℂ))) ∨
      Tendsto (rpos (γ ω) z) (late (life (γ ω) z)) (Bornology.cobounded ℂ) := by
  obtain ⟨hv, hcl, -, -⟩ := n43_2 k θ b z hk hb hz
  obtain ⟨g1, g2, g3, -⟩ := N43_1Fin.half_greenian
  have hm : properMean hWin b.mean := ⟨g1, g2, g3, (N42_1WordField.steps_mean_spec hb).1⟩
  have heq := N31_7Fin.ray_eq hk hm hv.1 hv.2 hlaw hγ
  have hcl' : ∀ᵐ ω ∂P, Ray.closedAt hWin z (halfRay k θ b z (h ω)) (halfPath k θ b z (h ω)) :=
    ae_of_ae_map hlaw.1 (by rw [hlaw.2]; exact hcl)
  filter_upwards [heq, hcl'] with ω h1 h2
  have h3 := N25_6Fin.tendsto_of_lands h2.2.1
  rw [← h1] at h3
  have h4 := h2.2.2.2
  change Tendsto (fun t => pt (rpos (γ ω) z t)) (late (life (γ ω) z)) (𝓝 (halfPath k θ b z (h ω)).finish) at h3
  generalize (halfPath k θ b z (h ω)).finish = q at h3 h4
  induction q using OnePoint.rec with
  | infty =>
    right
    have h5 : Tendsto (rpos (γ ω) z) (late (life (γ ω) z)) (comap ((↑) : ℂ → OnePoint ℂ) (𝓝 OnePoint.infty)) :=
      tendsto_comap_iff.2 h3
    rwa [OnePoint.comap_coe_nhds_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] at h5
  | coe w =>
    left
    have h5 : w ∈ frontier H := by
      have h6 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_frontier_eq_frontier_preimage
        OnePoint.continuous_coe (onSphere hWin)
      have h7 : ((↑) : ℂ → OnePoint ℂ) ⁻¹' onSphere hWin = H :=
        preimage_image_eq _ OnePoint.coe_injective
      rw [h7] at h6
      rw [← h6]
      exact h4
    have h8 : w.im = 0 := by
      change w ∈ frontier {z : ℂ | (0 : ℝ) < z.im} at h5
      rw [Complex.frontier_setOf_lt_im 0] at h5
      exact Eq.symm h5 |>.symm
    refine ⟨w.re, ?_⟩
    have h11 : (w.re : ℂ) = w := Complex.ext (by simp) (by simp [h8])
    rw [h11]
    exact (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.2 h3

end IGBlueprint.PrintedIV.OneSidedLife
