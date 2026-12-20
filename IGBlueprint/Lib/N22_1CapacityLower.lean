import IGBlueprint.Lib.N22_1PlaneExit
import IGBlueprint.Lib.N21_3Mart

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology
open scoped Real Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 QuantumZipper.CA.Koebe SphereTopology

/-- A trace point has norm bounded by the reciprocal Koebe radius. -/
theorem trace_norm_le_capacity {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) {z : ℂ} (hz : z∈e.trace s) :
    ‖z‖≤Real.exp s/koebeCovConst := by
  by_contra! h
  have hz0 : z≠0 := norm_ne_zero_iff.1 (ne_of_gt ((div_pos (Real.exp_pos _) koebeCovConst_pos).trans h))
  have hInv : ‖z⁻¹‖<koebeCovConst*Real.exp (-s) := by
    rw [norm_inv,Real.exp_neg]
    have h₁ := (inv_lt_inv₀ (norm_pos_iff.2 hz0) (div_pos (Real.exp_pos _) koebeCovConst_pos)).2 h
    rwa [inv_div,div_eq_mul_inv] at h₁
  have hh := closedBall_subset_recipImage_koebe hf hInv (show z⁻¹∈closedBall (0:ℂ) ‖z⁻¹‖ from mem_closedBall.2 (by simp))
  rw [image_recipChart hf (zero_mem_trace e s)] at hh
  change invert (pt z⁻¹)∈unboundedComp (e.trace s) at hh
  rw [invert_pt_of_ne (inv_ne_zero hz0),inv_inv] at hh
  exact unboundedComp_subset _ hh ⟨z,hz,rfl⟩

/-- Compact exits are uniformly bounded below in capacity whenever the
exit window contains a fixed disk about zero. -/
theorem capacity_lower_of_exit {e : PlaneRay} {V : Window} {r : ℝ} (hr : 0<r)
    (hV : ball (0:ℂ) r⊆points V) (he : e.stoppedAt V)
    (hg : e.geometricTo (e.exitTime V)) :
    Real.log (r*koebeCovConst)≤e.exitTime V := by
  have hnorm : r≤‖e.η (e.exitTime V)‖ := by
    by_contra! h
    exact he.1 (hV (mem_ball.2 (by simpa using h)))
  have hbound := trace_norm_le_capacity ((hg.2.2.2 _ le_rfl).2.1.1)
    (show e.η (e.exitTime V)∈e.trace (e.exitTime V) from Or.inr ⟨_,mem_Iic.2 le_rfl,rfl⟩)
  exact (Real.log_le_iff_le_exp (mul_pos hr koebeCovConst_pos)).2
    ((le_div_iff₀ koebeCovConst_pos).1 (hnorm.trans hbound))

end IGBlueprint.Lib.N22_1
