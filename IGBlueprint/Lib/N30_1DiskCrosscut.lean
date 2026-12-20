import IGBlueprint.Lib.N30_1CollarRestriction
import IGBlueprint.Lib.N30_1Disk
import Mathlib.Analysis.Convex.StrictConvexSpace

/-! An extended bounded disk chart produces an interior crosscut between any two distinct
physical boundary values. The chosen preimages need not be unique. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve (arcInt IsArcFrom)

namespace IGBlueprint.Lib.N30_1DiskCrosscut

/-- Choose source points above the prescribed boundary values and map the straight chord
between them through the extended chart. -/
theorem exists_crosscut_of_extended {F : SphereMap} {A : Set ℂ}
    (hF : Extended F disc (pt '' A)) (hA : IsOpen A) (hK : IsCompact (closure A))
    {p q : ℂ} (hp : p ∈ frontier A) (hq : q ∈ frontier A) (hpq : p ≠ q) :
    ∃ w : ℝ → ℂ, IsArcFrom w p q ∧ arcInt w ⊆ A := by
  have hsurj := N30_1CollarRestriction.frontier_subset_image_unitCircle hF
  rw [N30_1Chart.frontier_pt_image hA hK] at hsurj
  obtain ⟨_, ⟨a, ha, rfl⟩, hap⟩ := hsurj (mem_image_of_mem pt hp)
  obtain ⟨_, ⟨b, hb, rfl⟩, hbq⟩ := hsurj (mem_image_of_mem pt hq)
  have hab : a ≠ b := fun h => hpq (OnePoint.coe_injective (hap.symm.trans (h ▸ hbq)))
  let R : ℝ → ℂ := fun t => (1 - t) • a + t • b
  have hRc : Continuous R := (continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const)
  have hR0 : R 0 = a := by simp [R]
  have hR1 : R 1 = b := by simp [R]
  have hRi : Function.Injective R := by
    intro t s h
    have he : (↑(t - s) : ℂ) * (b - a) = 0 := by
      dsimp [R] at h
      simp only [Complex.ofReal_sub, Complex.ofReal_one] at h
      push_cast
      linear_combination h
    rcases mul_eq_zero.mp he with h | h
    · exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp h)
    · exact False.elim (hab (sub_eq_zero.mp h).symm)
  have hRcD : MapsTo R (Icc 0 1) (closure D) := by
    intro t ht
    change R t ∈ closure (ball (0 : ℂ) 1)
    rw [closure_ball _ one_ne_zero]
    exact (convex_closedBall (0 : ℂ) 1) (sphere_subset_closedBall ha) (sphere_subset_closedBall hb)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hRD : MapsTo R (Ioo 0 1) D := fun _ ht =>
    combo_mem_ball_of_ne (sphere_subset_closedBall ha) (sphere_subset_closedBall hb) hab
      (sub_pos.mpr ht.2) ht.1 (sub_add_cancel _ _)
  obtain ⟨-, hfc, hfb, -⟩ := N30_1Chart.coordinate_data hF hK
  let w := localCoord F ∘ R
  have hwc : ContinuousOn w (Icc 0 1) := hfc.comp hRc.continuousOn hRcD
  have hw0 : w 0 = p := by change localCoord F (R 0) = p; rw [hR0]; exact congrArg value hap
  have hw1 : w 1 = q := by change localCoord F (R 1) = q; rw [hR1]; exact congrArg value hbq
  have hwA : MapsTo w (Ioo 0 1) A := hfb.mapsTo.comp hRD
  have hpo : p ∉ A := (hA.frontier_eq ▸ hp).2
  have hqo : q ∉ A := (hA.frontier_eq ▸ hq).2
  have hends : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo 0 1 ∨ t = 0 ∨ t = 1 := by
    intro t ht
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr (Or.inl h.symm)
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inl ⟨h, h'⟩
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, w t = p → t = 0 := by
    intro t ht he
    rcases hends t ht with h | rfl | rfl
    · exact False.elim (hpo (he ▸ hwA h))
    · rfl
    · exact False.elim (hpq (he.symm.trans hw1))
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, w t = q → t = 1 := by
    intro t ht he
    rcases hends t ht with h | rfl | rfl
    · exact False.elim (hqo (he ▸ hwA h))
    · exact False.elim (hpq (hw0.symm.trans he))
    · rfl
  refine ⟨w, ⟨hwc, ?_, hw0, hw1⟩, image_subset_iff.mpr hwA⟩
  intro t ht s hs he
  rcases hends t ht with h | rfl | rfl
  · rcases hends s hs with h' | rfl | rfl
    · exact hRi (hfb.injOn (hRD h) (hRD h') he)
    · exact hl t ht (he.trans hw0)
    · exact hr t ht (he.trans hw1)
  · exact (hl s hs (he.symm.trans hw0)).symm
  · exact (hr s hs (he.symm.trans hw1)).symm

end IGBlueprint.Lib.N30_1DiskCrosscut
