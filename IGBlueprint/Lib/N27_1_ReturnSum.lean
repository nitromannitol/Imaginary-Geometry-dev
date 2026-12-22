import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1Bridge

/-! Node 27.1, piece 15c: divergence returns to the original experiment. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open RefLaw RefScale RefSucc CollarRef
open InteractingSLE.Chart (pullField)

namespace Items
namespace Diverge
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {p : d.Plan}
  {k : ℝ} {j : ℕ} {r : Rc} {c : Frame d.b} {S : Set WallSample}

-- 15c
theorem returnSum (hv : d.valid k) (hp : d.prepared k j p)
    (h : ∀ᵐ r ∂d.P.map d.rc, r ∈ p.E → ∀ᵐ x ∂p.R r,
      ∑' n, d.prob p x n = ∞) :
    ∀ᵐ x ∂d.P, d.eligible k x → ∑' n, d.prob p (d.raw x) n = ∞ := by
  obtain ⟨hK, -, -, hjf, -, -, -, -, hG, hE, hrc, hA, -, -⟩ := hp
  set F : Set (Input d.b) := {x | ∑' n, d.prob p x n ≠ ∞} with hF
  have hFm : MeasurableSet F := by
    have hm : Measurable fun x : Input d.b => ∑' n, d.prob p x n :=
      Measurable.tsum fun n => measurable_trialProb p.K hjf hA n
    exact (hm (measurableSet_singleton ∞)).compl
  obtain ⟨hrcm, -, -, -, hrect⟩ := hG
  have h0 : d.P {ω | d.rc ω ∈ p.E ∧ d.raw ω ∈ F} = 0 := by
    rw [hrect p.E F hE hFm]
    have h1 : (fun ω => p.R (d.rc ω) F) =ᵐ[d.P.restrict (d.rc ⁻¹' p.E)] fun _ => 0 := by
      filter_upwards [ae_restrict_mem₀ (hrcm.nullMeasurable hE),
        ae_restrict_of_ae (ae_of_ae_map hrcm h)] with ω hω hR
      exact ae_iff.1 (hR hω)
    rw [lintegral_congr_ae h1, lintegral_zero]
  have h2 : ∀ᵐ ω ∂d.P, ¬ (d.rc ω ∈ p.E ∧ d.raw ω ∈ F) := by
    rw [ae_iff]
    simpa using h0
  filter_upwards [h2, hrc] with ω h3 h4 he
  by_contra hne
  exact h3 ⟨h4.2 he, hne⟩

end Diverge
end Items
end IGBlueprint.Lib.N27_1.Q025
