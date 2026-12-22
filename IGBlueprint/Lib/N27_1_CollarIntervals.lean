import IGBlueprint.Lib.N27_1Route
import IGBlueprint.Lib.N27_1Data
import IGBlueprint.Lib.N25_6MaxCutGrounded
import InteractingSLE.GFF.Markov

/-! 27.1: intervals around the two base points carrying a property. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6

theorem CollarIntervals {P : ℝ → Prop} {y : ℝ} (h0 : ∀ᶠ t : ℝ in 𝓝 0, P t)
    (hy : ∀ᶠ t : ℝ in 𝓝 y, P t) :
    ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧ y ∈ I ∧
      ∀ u ∈ I, ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo (u-r) (u+r), P t := by

  have h0' : (0 : ℝ) ∈ interior {t | P t} := mem_interior_iff_mem_nhds.2 h0
  have hy' : y ∈ interior {t | P t} := mem_interior_iff_mem_nhds.2 hy
  refine ⟨interior {t | P t}, isOpen_interior, h0', hy', fun u hu => ?_⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_interior u hu
  refine ⟨r, hr, fun t ht => ?_⟩
  have htb : t ∈ ball u r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact interior_subset (s := {t | P t}) (hsub htb)

end IGBlueprint.Lib.N27_1
