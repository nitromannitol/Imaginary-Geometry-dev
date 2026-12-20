import IGBlueprint.Lib.N30_1Disk

/-! First and last boundary contacts split a closed-disk arc into its middle traversal
and at most two interior tails. -/

set_option autoImplicit false

open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve (arc)

namespace IGBlueprint.Lib.N30_1BoundaryContacts

/-- The three closed parameter intervals retain every point and introduce no new point.
The two tails meet the boundary only at their attachment to the middle. -/
theorem split_at_boundary_contacts {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwD : arc w ⊆ closedBall (0 : ℂ) 1) :
    arc w ⊆ ball (0 : ℂ) 1 ∨ ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧
      w s ∈ sphere (0 : ℂ) 1 ∧ w t ∈ sphere (0 : ℂ) 1 ∧
      MapsTo w (Ico 0 s ∪ Ioc t 1) (ball (0 : ℂ) 1) ∧
      arc w = arc (N30_1Disk.sub w 0 s) ∪ arc (N30_1Disk.sub w s t) ∪ arc (N30_1Disk.sub w t 1) := by
  let S := Icc (0 : ℝ) 1 ∩ w ⁻¹' sphere (0 : ℂ) 1
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hwc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_sphere) inter_subset_left
  have hinside : ∀ u ∈ Icc (0 : ℝ) 1, u ∉ S → w u ∈ ball (0 : ℂ) 1 := by
    intro u hu h
    have hD := mem_closedBall_zero_iff.mp (hwD (mem_image_of_mem w hu))
    exact mem_ball_zero_iff.mpr (lt_of_le_of_ne hD fun he =>
      h ⟨hu, mem_sphere_zero_iff_norm.mpr he⟩)
  rcases S.eq_empty_or_nonempty with h | h
  · left
    rintro z ⟨u, hu, rfl⟩
    exact hinside u hu (by rw [h]; exact notMem_empty u)
  · right
    obtain ⟨s, hs, hmin⟩ := hS.exists_isMinOn h (continuous_id.continuousOn (s := S))
    obtain ⟨t, ht, hmax⟩ := hS.exists_isMaxOn h (continuous_id.continuousOn (s := S))
    change s ∈ Icc (0 : ℝ) 1 ∩ w ⁻¹' sphere (0 : ℂ) 1 at hs
    change t ∈ Icc (0 : ℝ) 1 ∩ w ⁻¹' sphere (0 : ℂ) 1 at ht
    have hst : s ≤ t := hmin ht
    refine ⟨s, t, hs.1.1, hst, ht.1.2, hs.2, ht.2, ?_, ?_⟩
    · rintro u (hu | hu)
      · exact hinside u ⟨hu.1, hu.2.le.trans hs.1.2⟩ (fun huS => hu.2.not_ge (hmin huS))
      · exact hinside u ⟨ht.1.1.trans hu.1.le, hu.2⟩ (fun huS => hu.1.not_ge (hmax huS))
    · rw [N30_1Disk.arc_sub hs.1.1, N30_1Disk.arc_sub hst, N30_1Disk.arc_sub ht.1.2,
        ← image_union, ← image_union, Icc_union_Icc_eq_Icc hs.1.1 hst,
        Icc_union_Icc_eq_Icc ht.1.1 ht.1.2]

end IGBlueprint.Lib.N30_1BoundaryContacts
