import IGBlueprint.Lib.N27_1HalfData
import IGBlueprint.Lib.N27_1StopAgree
import IGBlueprint.Lib.N27_1_WallReflect
import IGBlueprint.Lib.N27_1_DriverAccess
import IGBlueprint.Lib.N27_1_CalibratedFlank
import IGBlueprint.Lib.N27_1_InitialGeometry

/-! Node 27.1, card 250: the flank of a stopped record. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut N25_6

theorem StoppedFlank {b : PlaneRay} {s : ℝ} {k T : ℝ} (hk : flowing k) (hg : b.geometricTo T)
    (hu : Continuous b.U) (hs : s < T) (hx : b.X s ∈ Ioo 0 fullTurn)
    {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hm : MapsTo f IGBlueprint.H (b.exterior s))
    (hp : ∀ᶠ t : ℝ in 𝓝 0, ∃ q ∈ b.trace s, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 q))
    (hext : ∀ t ∈ Ioo s T, b.η t ∈ b.exterior s)
    {w : ℝ → ℂ} (hw : Tendsto w (𝓝[>] s) (𝓝[IGBlueprint.H] (0 : ℂ)))
    (hw' : ∀ᶠ t in 𝓝[>] s, f (w t) = b.η t) :
    ∃ a, Q025.bankFlank (b.absolute s) s k f a := by
  obtain ⟨_, hb⟩ := InitialGeometry hg hs.le
  obtain ⟨r, hr, G, hG, he, hn, d, hd0, hder⟩ := WallReflect hb hd hi hm hp
  have h0 : G 0 = cis (-(b.U s)) := DriverAccess hg hu hs hext hw hw' hr hG.continuousOn he
  have htr : (b.absolute s).trace s = b.trace s := StopAgree.trace_absolute le_rfl
  have hinv : (b.absolute s).inv s = b.inv s := StopAgree.inv_absolute le_rfl
  have hU : (b.absolute s).U s = b.U s := StopAgree.absolute_U_of_le le_rfl
  have hX : (b.absolute s).X s = b.X s := StopAgree.absolute_X_of_le le_rfl
  have hext' : (b.absolute s).exterior s = b.exterior s := by
    unfold PlaneRay.exterior PlaneRay.domain
    rw [htr]
  have hj : (b.absolute s).jCoord s = b.jCoord s := by
    unfold PlaneRay.jCoord PlaneRay.j
    rw [hinv]
  exact CalibratedFlank (b := b.absolute s) (s := s) (f := f) (by rw [htr, hinv]; exact hb) hd hi
    (by rw [hext']; exact hm) hk hr hd0 hder hG (by rw [hj]; exact he) hn (by rw [hU]; exact h0)
    (by rw [hX]; exact hx)

end IGBlueprint.Lib.N27_1
