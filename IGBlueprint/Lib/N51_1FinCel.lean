import IGBlueprint.Lib.N51_1FinTst
import IGBlueprint.Lib.N51_1FinStp
import IGBlueprint.Lib.N49_3FinHlf

/-!
# Node 51.1: the cell in the half-plane

`cell_eq`: the component of the target `u` off a cut of its branch is the image of the domain of the radial path. `off_reads`: two fields
which have the same readings of the family `dt hu (tst i)` off the closure of the domain agree off the closure of the cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N51_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (hd dh dh_hd hd_dh)
open IGBlueprint.Lib.N11_1Rep (Tix tst)
open IGBlueprint.Lib.N24_2Fin (stp)
open IGBlueprint.Lib.N49_3Fin (toH norm_tip continuous_toH comp_toH cut_trace)
open IGBlueprint.Lib.N47_2Fin (Whole)

variable {u : ℂ} {r r' : Radial}

theorem toH_zero (u : ℂ) : toH u 0 = pt u := by
  unfold toH
  rw [N33_1Fin.diskToHalf_pt zero_ne_one]
  simp [dh]

theorem dom_sub (h : Tame r) (t : ℝ≥0) : r.dom t ⊆ D := by
  rw [h.dom_eq]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem zero_dom (h : Tame r) (t : ℝ≥0) : (0 : ℂ) ∈ r.dom t := by
  have h1 : (r.dom t).Nonempty := ⟨_, (h.gen t).2.2.1.mapsTo (show (0 : ℂ) ∈ D from Metric.mem_ball_self one_pos)⟩
  rw [h.dom_eq] at h1 ⊢
  exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 h1)

/-- **The cell of a cut.** -/
theorem cell_eq (h : Tame r) (hA : N23_1Fin.AllGen r.W) (hw : Whole r) (hu : u ∈ H) (t : ℝ≥0) :
    (((r.arc t).map (diskToHalf u)).atPoint u) = toH u '' r.dom t := by
  have h0 : (0 : ℂ) ∈ D \ r.trace t := by
    have := zero_dom h t
    rw [h.dom_eq] at this
    exact connectedComponentIn_subset _ _ this
  have hE : ∀ z ∈ r.trace t, ‖z‖ ≤ 1 := by rintro _ ⟨s, -, rfl⟩; exact norm_tip hA s
  unfold Curve.atPoint
  rw [cut_trace hw hu, ← toH_zero u]
  exact (comp_toH hu hE h0).symm.trans (congrArg _ (h.dom_eq t).symm)

theorem arc_stp (t : ℝ≥0) (r : Radial) : (stp t r).arc t = r.arc t := by
  refine N17_2Chart.ofFun_congr fun v => ?_
  have hv := v.2
  refine congrArg pt (tip_stp ?_ r)
  rw [Real.toNNReal_le_iff_le_coe]
  exact mul_le_of_le_one_right t.coe_nonneg hv.2

theorem toH_hd (hu : u ∈ H) {z : ℂ} (hz : z ∈ H) : toH u (hd u z) = pt z := N47_2Fin.dth_hd hu (le_of_lt hz)

/-- A point which is off the closure of the cell is off the closure of the domain. -/
theorem off_dom (hu : u ∈ H) {V : Set ℂ} {z : ℂ} (hz : z ∈ H \ pt ⁻¹' closure (toH u '' V)) : hd u z ∈ D \ closure V := by
  refine ⟨N33_1Fin.mem_D.2 (hd_lt hu hz.1), fun h => hz.2 ?_⟩
  show pt z ∈ closure (toH u '' V)
  rw [← toH_hd hu hz.1]
  exact image_closure_subset_closure_image (continuous_toH hu) ⟨_, h, rfl⟩

/-- **The readings off the cell.** -/
theorem off_reads (K : ℝ) (hu : u ∈ H) {V : Set ℂ} {g g' : HField}
    (h : ∀ i : Tix, tsupport (dt hu (tst i) : ℂ → ℝ) ⊆ D \ closure V →
      diskTargetField K u g (dt hu (tst i)) = diskTargetField K u g' (dt hu (tst i))) : OffEq (toH u '' V) g g' := by
  intro φ hφ
  have hU : IsOpen (H ∩ hd u ⁻¹' (D \ closure V)) := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hasDerivAt_hd (sub_star hu hz)).continuousAt.continuousWithinAt) isOpen_H (Metric.isOpen_ball.sdiff isClosed_closure)
  refine eq_tst hU inter_subset_left (fun i hi => ?_) fun z hz => ⟨(hφ hz).1, off_dom hu (hφ hz)⟩
  have h1 := h i ((supp_dt hu _).trans (by rintro _ ⟨z, hz, rfl⟩; exact (hi hz).2))
  rw [read_half K hu, read_half K hu] at h1
  linarith

/-- The converse: two fields which agree off the closure of the cell have the same readings there. -/
theorem reads_off (K : ℝ) (hu : u ∈ H) {V : Set ℂ} {g g' : HField} (h : OffEq (toH u '' V) g g') (hV : V ⊆ D) {ψ : DiskTest}
    (hψ : tsupport (ψ : ℂ → ℝ) ⊆ D \ closure V) : diskTargetField K u g ψ = diskTargetField K u g' ψ := by
  rw [read_disk K hu, read_disk K hu, h _ ?_]
  refine (supp_ht hu ψ).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  have hz' := hψ hz
  refine ⟨N33_1Fin.dh_mem hu hz'.1, fun h1 => hz'.2 ?_⟩
  have hc : IsCompact (closure V) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure
    (closure_minimal (fun z hz => mem_closedBall_zero_iff.2 (le_of_lt (N33_1Fin.mem_D.1 (hV hz)))) Metric.isClosed_closedBall)
  have h2 : pt (dh u z) ∈ closure (toH u '' V) := h1
  rw [← image_closure_of_isCompact hc (continuous_toH hu).continuousOn] at h2
  obtain ⟨y, hy, he⟩ := h2
  have h3 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.1 (closure_minimal
    (fun z hz => mem_closedBall_zero_iff.2 (le_of_lt (N33_1Fin.mem_D.1 (hV hz)))) Metric.isClosed_closedBall hy)
  have h4 : y = z := by
    have h5 : diskToHalf u (pt y) = diskToHalf u (pt z) := by
      rw [N33_1Fin.diskToHalf_pt (u := u) (fun h => N33_1Fin.one_sub_ne hz'.1 (by rw [h, sub_self]) : z ≠ 1)]; exact he
    exact OnePoint.coe_injective (N47_2Fin.injOn_dth hu (N47_2Fin.mem_cdisc.2 h3)
      (N47_2Fin.mem_cdisc.2 (le_of_lt (N33_1Fin.mem_D.1 hz'.1))) h5)
  rwa [← h4]

end IGBlueprint.Lib.N51_1Fin
