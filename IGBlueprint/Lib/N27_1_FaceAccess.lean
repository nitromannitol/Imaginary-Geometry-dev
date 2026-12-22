import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N27_3_RealWindow
import IGBlueprint.Lib.N27_1_AccessShrink
import IGBlueprint.Lib.N27_1_FaceMap
import IGBlueprint.Lib.N27_1_FaceEdge

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.WangWu (jordanIn)
open N30_1Arc

theorem FaceAccess {f : Flattening} {e : Side} {U : Set ℂ} {p : ℂ} (h0 : f.F p = 0)
    (hu : ∀ z, z ∈ U ↔ e.sign * (f.F z).im < 0 ∧ ‖f.F z‖ < 1)
    {F : ℂ → ℂ} (hm : faceMap F p U) {K : Set ℂ}
    (hk : ∀ᶠ z in 𝓝 p, z ∈ K ↔ (f.F z).im = 0) :
    accessAt F K p := by
  obtain ⟨h0F, hFc, hFi, hFd, hFcl, -⟩ := hm
  refine ⟨h0F, hFc, hFi, hFd, ?_⟩
  have hcl : closure IGBlueprint.H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  have hzero : (0 : ℂ) ∈ closure IGBlueprint.H := by
    rw [hcl]
    simp
  have htend : Tendsto F (𝓝[closure IGBlueprint.H] (0 : ℂ)) (𝓝 p) := by
    have := (hFc 0 hzero).tendsto
    rwa [h0F] at this
  have h := htend.eventually ((FaceEdge h0 hu).and hk)
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with w hw hwc
  obtain ⟨he, hk'⟩ := hw hwc
  obtain ⟨hcU, hmem⟩ := hFcl w hwc
  have him : 0 ≤ w.im := by
    rw [hcl] at hwc
    exact hwc
  rw [hk', he hcU, hmem, not_lt]
  exact ⟨fun h => le_antisymm h him, fun h => h.le⟩

end IGBlueprint.Lib.N27_1
