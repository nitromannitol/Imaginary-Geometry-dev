import IGBlueprint.Lib.N28_2Overlap

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Separated simple intervals of a path that never retraces a whole
later interval cannot have a relative overlap containing an open time
interval on either traversal. -/
theorem overlap_times_empty_interior {f : ℝ → ℂ} {a b c d U : ℝ}
    (hf : Continuous f) (hab : a ≤ b) (hcd : c ≤ d)
    (hi : InjOn f (Icc a b)) (hj : InjOn f (Icc c d))
    (hsep : b < c ∨ d < a) (hbU : b ≤ U) (hdU : d ≤ U)
    (hnew : ∀ r t s, r < t → s < r → t ≤ U → ¬ f '' Icc r t ⊆ f '' Iic s) :
    interior (Icc a b ∩ f ⁻¹' (f '' Icc c d)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  let r := x-ε/2
  let t := x+ε/2
  have hrt : r < t := by dsimp [r,t]; linarith
  have hsub : Icc r t ⊆ Icc a b ∩ f ⁻¹' (f '' Icc c d) := by
    intro y hy
    apply interior_subset
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    dsimp [r,t] at hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hka : Icc r t ⊆ Icc a b := hsub.trans inter_subset_left
  have hkb : f '' Icc r t ⊆ f '' Icc c d := by
    rintro _ ⟨y,hy,rfl⟩
    exact (hsub hy).2
  rcases hsep with h | h
  · obtain ⟨R,T,hRT,hI,himage⟩ := overlap_contains_interval hrt hf.continuousOn
      (hi.mono hka) hf.continuousOn hj hkb
    have hR : c ≤ R := (hI ⟨le_rfl,hRT.le⟩).1
    apply hnew R T b hRT (h.trans_le hR) ((hI ⟨hRT.le,le_rfl⟩).2.trans hdU)
    exact himage.trans (image_mono (hka.trans fun y hy => hy.2))
  · have hr : a ≤ r := (hka ⟨le_rfl,hrt.le⟩).1
    apply hnew r t d hrt (h.trans_le hr) ((hka ⟨hrt.le,le_rfl⟩).2.trans hbU)
    exact hkb.trans (image_mono fun y hy => hy.2)

end IGBlueprint.Lib.N28_2
