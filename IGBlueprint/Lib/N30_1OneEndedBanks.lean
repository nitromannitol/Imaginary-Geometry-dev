import IGBlueprint.Lib.N30_1AttachedChart
import IGBlueprint.Lib.N30_1ArcFrontier
import IGBlueprint.Lib.N30_1DiskCrosscut
import IGBlueprint.Lib.N30_1OneEndedSlit
import InteractingSLE.Spec.Sec6.Aux39Arc

/-! An artificial crosscut from a one-ended slit tip to the circle produces two Jordan
faces, both having the full original slit as part of their frontier. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric Bornology
open InteractingSLE.Foundations.ThetaCurve
open InteractingSLE.WangWu (jordanIn JordanSides)
open InteractingSLE.Sec6 (arcJoin continuousOn_arcJoin injOn_arcJoin arcJoin_zero arcJoin_one
  image_arcJoin)

namespace IGBlueprint.Lib.N30_1OneEndedBanks

/-- Extending the slit from its interior tip to the opposite point of the circle displays
both of its incident banks. -/
theorem exists_jordan_faces_of_one_ended_slit {w : ℝ → ℂ}
    (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hwD : arc w ⊆ closedBall (0 : ℂ) 1) (hOne : sphere (0 : ℂ) 1 ∩ arc w = {w 0}) :
    ∃ v u u₁ u₂ : ℝ → ℂ, IsArcFrom v (w 1) (-w 0) ∧
      arcInt v ⊆ ball (0 : ℂ) 1 \ arc w ∧
      IsArcFrom u (w 0) (-w 0) ∧ arc u = arc w ∪ arc v ∧
      IsArcFrom u₁ (w 0) (-w 0) ∧ IsArcFrom u₂ (w 0) (-w 0) ∧
      arc u ∩ arc u₁ ⊆ {w 0, -w 0} ∧ arc u ∩ arc u₂ ⊆ {w 0, -w 0} ∧
      let J₁ := arc u ∪ arc u₁
      let J₂ := arc u ∪ arc u₂
      LQGMetric.JordanMap.IsJordanCurve J₁ ∧ LQGMetric.JordanMap.IsJordanCurve J₂ ∧
      ball (0 : ℂ) 1 \ (arc w ∪ arc v) = jordanIn J₁ ∪ jordanIn J₂ ∧
      Disjoint (jordanIn J₁) (jordanIn J₂) := by
  let E := ball (0 : ℂ) 1 \ arc w
  have hWc := (isCompact_Icc.image_of_continuousOn hwc).isClosed
  have hE : IsOpen E := isOpen_ball.sdiff hWc
  have hEcp : IsCompact (closure E) := (isBounded_ball.subset sdiff_subset).isCompact_closure
  have hEconn := N30_1OneEndedSlit.isConnected_disk_diff_one_boundary_point hwc hwi hwD hOne
  have hEcomp : IsComp E E := by
    obtain ⟨x, hx⟩ := hEconn.nonempty
    exact ⟨x, hx, (hEconn.isPreconnected.subset_connectedComponentIn hx subset_rfl).antisymm
      (connectedComponentIn_subset _ _)⟩
  have hw : IsArcFrom w (w 0) (w 1) := ⟨hwc, hwi, rfl, rfl⟩
  have hAtt : w 0 ∈ sphere (0 : ℂ) 1 ∩ arc w := hOne.symm ▸ mem_singleton _
  have h0 := hAtt.1
  let q := -w 0
  have hq : q ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, show q = -w 0 from rfl, norm_neg]
    exact mem_sphere_zero_iff_norm.mp h0
  have h0q : w 0 ≠ q := by
    intro h
    have h0' : w 0 = 0 := by linear_combination h / (2 : ℂ)
    simp [h0'] at h0
  have hqn : q ∉ arc w := fun h => h0q (mem_singleton_iff.mp (hOne ▸ ⟨hq, h⟩)).symm
  have h1n : w 1 ∉ sphere (0 : ℂ) 1 := fun h => by
    have hx : w 1 ∈ sphere (0 : ℂ) 1 ∩ arc w := ⟨h, hw.right_mem⟩
    have he := mem_singleton_iff.mp (hOne ▸ hx)
    have := hwi (right_mem_Icc.mpr zero_le_one) (left_mem_Icc.mpr zero_le_one) he
    norm_num at this
  have hnq : w 1 ≠ q := fun h => h1n (h.symm ▸ hq)
  have hfr : frontier E = sphere (0 : ℂ) 1 ∪ arc w := by
    rw [N30_1ArcFrontier.frontier_diff_arc hwc hwi isOpen_ball
      ((closure_ball (0 : ℂ) one_ne_zero).symm ▸ hwD), frontier_ball 0 one_ne_zero]
  obtain ⟨F, hF⟩ := N30_1AttachedChart.exists_extended_of_attached_arc hwc hwi ⟨w 0, hAtt⟩ hEcomp
  obtain ⟨v, hv, hvE⟩ := N30_1DiskCrosscut.exists_crosscut_of_extended hF hE hEcp
    (hfr.symm ▸ Or.inr hw.right_mem) (hfr.symm ▸ Or.inl hq) hnq
  have hiwv : arc w ∩ arc v ⊆ {w 1} := by
    rintro z ⟨hz, hzv⟩
    rcases hv.mem_arc hzv with h | rfl | rfl
    · exact False.elim ((hvE h).2 hz)
    · exact mem_singleton _
    · exact False.elim (hqn hz)
  have hj : w 1 = v 0 := hv.2.2.1.symm
  let u := arcJoin w v
  have hu : IsArcFrom u (w 0) q :=
    ⟨continuousOn_arcJoin hwc hv.1 hj, injOn_arcJoin hwi hv.2.1 hj hiwv,
      arcJoin_zero, arcJoin_one.trans hv.2.2.2⟩
  have huArc : arc u = arc w ∪ arc v := image_arcJoin hj
  have huIn : arcInt u ⊆ ball (0 : ℂ) 1 := by
    intro z hz
    have hzu := arcInt_subset_arc hz
    rw [huArc] at hzu
    rcases hzu with hz' | hz'
    · have hd := mem_closedBall_zero_iff.mp (hwD hz')
      refine mem_ball_zero_iff.mpr (lt_of_le_of_ne hd fun he => ?_)
      have hs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr he
      have hx : z ∈ sphere (0 : ℂ) 1 ∩ arc w := ⟨hs, hz'⟩
      have hzw := mem_singleton_iff.mp (hOne ▸ hx)
      exact hu.left_not_mem_arcInt (hzw ▸ hz)
    · rcases hv.mem_arc hz' with hi | rfl | rfl
      · exact (hvE hi).1
      · exact mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp
          (hwD hw.right_mem)) fun h => h1n (mem_sphere_zero_iff_norm.mpr h))
      · exact False.elim (hu.right_not_mem_arcInt hz)
  obtain ⟨u₁, u₂, h₁, h₂, _, hcov, hsplit⟩ := N30_1Disk.disk_crosscut h0 hq h0q
  obtain ⟨hfaces, hdis, _, _, _⟩ := hsplit u hu huIn
  have h₁s : arc u₁ ⊆ sphere (0 : ℂ) 1 := fun _ hx => hcov ▸ Or.inl hx
  have h₂s : arc u₂ ⊆ sphere (0 : ℂ) 1 := fun _ hx => hcov ▸ Or.inr hx
  have hθ {k : ℝ → ℂ} (hks : arc k ⊆ sphere (0 : ℂ) 1) :
      arc u ∩ arc k ⊆ {w 0, q} := by
    rintro z ⟨hzu, hz⟩
    rcases hu.mem_arc hzu with h | rfl | rfl
    · exact False.elim ((mem_ball_zero_iff.mp (huIn h)).ne (mem_sphere_zero_iff_norm.mp (hks hz)))
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine ⟨v, u, u₁, u₂, hv, hvE, hu, huArc, h₁, h₂, hθ h₁s, hθ h₂s,
    isJordanCurve_arc_union hu h₁ (hθ h₁s), isJordanCurve_arc_union hu h₂ (hθ h₂s), ?_, ?_⟩
  · rw [← huArc]
    simpa only [union_comm (arc u)] using hfaces
  · simpa only [union_comm (arc u)] using hdis

end IGBlueprint.Lib.N30_1OneEndedBanks
