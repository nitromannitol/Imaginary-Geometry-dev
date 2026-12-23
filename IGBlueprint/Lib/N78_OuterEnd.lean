import IGBlueprint.S77OrderedData
import IGBlueprint.Lib.SphereTopology
import IGBlueprint.Lib.N2_9Base
import IGBlueprint.Lib.N17_2Window

/-!
# Node 78.1: the outer time tends to the end of the path

The time at which the path `A` reaches the point `invert (η t)` of its reversed ray tends to `1` as
`t` tends to `-∞` (`outerTime_end` on the words of block Q).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N78_OuterEnd

open IGBlueprint IGBlueprint.Lib

/-- A proper curve reaches the points which are close to infinity only close to its end. -/
theorem firstTime_end {A : Curve} (hA : A ∈ properCurves) {α : Type} {l : Filter α} {z : α → Sph}
    (hz : Tendsto z l (𝓝 pole)) : Tendsto (fun t => A.firstTime {z t}) l (𝓝 1) := by
  obtain ⟨h0, -, ho⟩ := hA
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  set b : ℝ := max 0 (1 - ε / 2) with hb
  have hb1 : b < 1 := max_lt one_pos (by linarith)
  have hK : IsClosed (A.run '' Icc 0 b) :=
    (isCompact_Icc.image (N17_2Window.continuous_run A)).isClosed
  have hp : pole ∉ A.run '' Icc 0 b := by
    rintro ⟨u, ⟨hu0, hub⟩, hu⟩
    rcases hu0.eq_or_lt with h | h
    · rw [← h, show A.run 0 = pt 0 from h0] at hu
      exact OnePoint.coe_ne_infty _ hu
    · exact disjoint_left.1 ho (show pole ∈ A.openTrace from ⟨u, ⟨h, hub.trans_lt hb1⟩, hu⟩)
        (mem_insert_of_mem _ rfl)
  filter_upwards [hz (hK.isOpen_compl.mem_nhds hp)] with t ht
  have hle : A.firstTime {z t} ≤ 1 := N2_9.firstTime_le_one _ _
  have hge : b ≤ A.firstTime {z t} := by
    refine le_csInf (insert_nonempty _ _) fun u hu => ?_
    rcases hu with rfl | ⟨hu, he⟩
    · exact hb1.le
    · by_contra hn
      exact ht ⟨u, ⟨hu.1, (not_le.1 hn).le⟩, he⟩
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h2 : 1 - ε / 2 ≤ b := le_max_right _ _
  exact ⟨by linarith, by linarith⟩

/-- **The outer time tends to the end of the path.** -/
theorem outerTime_end (A : Curve) (hA : A ∈ properCurves)
    (hg : stubGeometry (invertedReverse A)) :
    Tendsto (fun t => A.firstTime
      {invert (pt ((coordinateRay (invertedReverse A)).η t))}) atBot (𝓝 1) := by
  refine firstTime_end hA ?_
  have h0 := (hg.2.1 0).1
  have h1 : Tendsto (fun t => invert (pt ((coordinateRay (invertedReverse A)).η t))) atBot
      (𝓝 (invert (pt 0))) :=
    (SphereTopology.continuous_invert.tendsto _).comp
      ((OnePoint.continuous_coe.tendsto _).comp h0)
  have h2 : invert (pt 0) = pole := by simp [invert, pt]
  rwa [h2] at h1

end IGBlueprint.Lib.N78_OuterEnd
