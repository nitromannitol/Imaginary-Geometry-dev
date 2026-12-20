import IGBlueprint.PlaneGrowth

/-! Radial geometry to a finite time depends only on the driver through
that time, including the inverse and its boundary values. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace IGBlueprint.Lib.N30_1PastRadial

/-- The differential equation and its selected solution depend only on
the driver up to the indicated time. -/
theorem diskSol_congr_past {W W' : Angle} {t : ℝ≥0} (h : EqOn W W' (Icc 0 t))
    (z : ℂ) (y : ℝ → ℂ) : DiskSol W t z y ↔ DiskSol W' t z y := by
  unfold DiskSol
  refine and_congr_right (fun _ => and_congr_right (fun _ => forall_congr' (fun u => ?_)))
  refine imp_congr_right (fun hu => ?_)
  have hu' : u.toNNReal ∈ Icc (0 : ℝ≥0) t := ⟨bot_le,by
    exact_mod_cast (show (u.toNNReal : ℝ) ≤ (t : ℝ) by simpa [Real.coe_toNNReal _ hu.1] using hu.2)⟩
  rw [h hu']

/-- The domain, selected forward map, inverse, and tip agree exactly
at a finite time when the driver agrees through that time. -/
theorem radial_congr_past {W W' : Angle} {t : ℝ≥0} (h : EqOn W W' (Icc 0 t)) :
    radialDomain W t = radialDomain W' t ∧ radialMap W t = radialMap W' t ∧
      radialInv W t = radialInv W' t ∧ radialTip W t = radialTip W' t := by
  have he : DiskSol W t = DiskSol W' t := by
    funext z y
    exact propext (diskSol_congr_past h z y)
  have hdom : radialDomain W t = radialDomain W' t := by unfold radialDomain; rw [he]
  have hmap : radialMap W t = radialMap W' t := by unfold radialMap; rw [he]
  have hinv : radialInv W t = radialInv W' t := by
    unfold radialInv
    rw [hdom,hmap]
  exact ⟨hdom,hmap,hinv,by unfold radialTip; rw [hinv,h (right_mem_Icc.2 bot_le)]⟩

/-- Generated disk geometry is invariant under changes of the driver
strictly after the cut. -/
theorem diskGenerated_congr_past {W W' : Angle} {t : ℝ≥0} (h : EqOn W W' (Icc 0 t)) :
    diskGenerated W t ↔ diskGenerated W' t := by
  obtain ⟨hd,hm,hi,-⟩ := radial_congr_past h
  have htip : EqOn (radialTip W) (radialTip W') (Icc 0 t) := by
    intro u hu
    exact (radial_congr_past (h.mono (Icc_subset_Icc le_rfl hu.2))).2.2.2
  unfold diskGenerated
  rw [hd,hm,hi,htip.image_eq]

end IGBlueprint.Lib.N30_1PastRadial
