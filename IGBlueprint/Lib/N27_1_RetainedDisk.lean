import IGBlueprint.Lib.N27_1_CrosscutWindow
import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N25_6CorridorArc
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N27_1_WindowRoom
import IGBlueprint.Lib.N27_1_WindowTube

/-! 27.1: a window around a crosscut. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open InteractingSLE.Foundations.ThetaCurve

/-- IG 27.1 piece 3.03: the crosscut observation together with its closed-disk chart. -/
theorem retainedDisk {y : ℝ} {f : ℂ → ℂ} {I : Set ℝ} {c : Curve} (hc : Crosscut half c)
    (h0 : c.start = pt 0) (h1 : c.finish = realPt y) (hy : y ≠ 0)
    (ht : c.trace ⊆ pt '' room f) (hi : IsOpen I) (ha : 0 ∈ I) (hb : y ∈ I) (a : ℂ → ℝ) :
    ∃ obs, oneObs y f a I obs ∧ c.trace ⊆ tubeOf obs ∧
      (∃ ρ : ℝ, 0 < ρ ∧ ball (0 : ℂ) ρ ∩ IGBlueprint.H ⊆ points obs) ∧
      ∃ h : ℂ → ℂ, ContinuousOn h (closedBall 0 1) ∧ InjOn h (closedBall 0 1) ∧
        h (-1) = 0 ∧ h 1 = (y : ℂ) ∧ h '' ball 0 1 = points obs ∧
        points obs = InteractingSLE.WangWu.jordanIn (h '' sphere 0 1) := by
  obtain ⟨w, hw, hin, harc⟩ := N5_4.planar_crosscut hc h0 h1
  have htube : arc w ⊆ room f := by
    intro z hz
    rw [harc] at hz
    obtain ⟨u, hu, e⟩ := ht hz
    have h2 : u = z := OnePoint.coe_injective e
    exact h2 ▸ hu
  obtain ⟨g, hgc, hgi, hga, hgb, hgO, hgo, hgH, hreal, hcol, hJ, hwin⟩ :=
    N5_4.exists_crosscut_corridor_with_arc (w := w) (a := 0) (b := y) (O := room f)
      (O₀ := Complex.re ⁻¹' I) (O₁ := Complex.re ⁻¹' I) (by simpa using hw) hy.symm hin
      isOpen_interior htube (hi.preimage Complex.continuous_re)
      (hi.preimage Complex.continuous_re) (by simpa using ha) (by simpa using hb)
  let obs : Window := ⟨g '' Metric.ball 0 1, hgo⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := obs_of_crosscut (x := y) hgc hgo hgH hcol hWin f a
  have hsub : closure (points obs) ⊆ g '' Metric.closedBall 0 1 :=
    closure_minimal (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hgc).isClosed
  refine ⟨obs, ⟨k1, k2, k3, k4, k5, ?_, ?_⟩, ?_, ?_, g, hgc, hgi, by simpa using hga,
    hgb, rfl, hJ⟩
  · intro x hx
    rcases hreal ⟨hsub hx, x, mem_univ _, rfl⟩ with h | h <;> simpa using h
  · intro z hz
    have h2 : z ∈ IGBlueprint.H → ‖f z + Complex.I‖ < 2 :=
      interior_subset (s := {z | z ∈ IGBlueprint.H → ‖f z + Complex.I‖ < 2})
        (hgO (image_mono Metric.ball_subset_closedBall hz))
    exact h2 (hgH hz)
  · intro q hq
    obtain ⟨u, -, rfl⟩ := ht hq
    have hu : u ∈ arc w := by rw [harc]; exact hq
    exact WindowTube (obs := obs) hw hwin hcol (mem_image_of_mem pt hu)
  · obtain ⟨δ, hδ, h⟩ := hcol 0 (Set.mem_insert _ _)
    exact ⟨δ, hδ, by simpa [points, obs] using h⟩

end IGBlueprint.Lib.N27_1
