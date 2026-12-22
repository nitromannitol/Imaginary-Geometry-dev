import IGBlueprint.Lib.N30_1DiskEmbedding
import IGBlueprint.Lib.N25_6JordanEnds
import IGBlueprint.Lib.N5_4ChartCollar
import IGBlueprint.Lib.N27_3_RealWindow

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.WangWu (jordanIn)
open N30_1Arc

theorem FaceEdge {f : Flattening} {e : Side} {U : Set ℂ} {p : ℂ} (h0 : f.F p = 0)
    (hu : ∀ z, z ∈ U ↔ e.sign * (f.F z).im < 0 ∧ ‖f.F z‖ < 1) :
    ∀ᶠ z in 𝓝 p, z ∈ closure U → ((f.F z).im = 0 ↔ z ∉ U) := by
  have hc : Continuous fun z => e.sign * (f.F z).im :=
    continuous_const.mul (Complex.continuous_im.comp f.F.continuous)
  have hcl : closure U ⊆ {z | e.sign * (f.F z).im ≤ 0} :=
    closure_minimal (fun z hz => ((hu z).1 hz).1.le) (isClosed_le hc continuous_const)
  have hnear : ∀ᶠ z in 𝓝 p, ‖f.F z‖ < 1 :=
    (f.F.continuous.norm.tendsto p).eventually (gt_mem_nhds (by simp [h0]))
  have hs : e.sign ≠ 0 := by cases e <;> norm_num [Side.sign]
  filter_upwards [hnear] with z hz hzU
  constructor
  · intro h hm
    have := ((hu z).1 hm).1
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  · intro h
    have h1 : e.sign * (f.F z).im ≤ 0 := hcl hzU
    have h2 : ¬ e.sign * (f.F z).im < 0 := fun h3 => h ((hu z).2 ⟨h3, hz⟩)
    exact (mul_eq_zero.1 (le_antisymm h1 (not_lt.1 h2))).resolve_left hs

end IGBlueprint.Lib.N27_1
