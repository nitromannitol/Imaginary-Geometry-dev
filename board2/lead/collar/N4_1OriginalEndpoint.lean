import IGBlueprint.Lib.N4_1ActualTargetRate

/-! Both original collar endpoints survive the entire stopped hull. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem launch_wall_off_filled_prefix {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {p : ℝ} (hp : p ∈ N.middle.flat) (hpout : p ∉ N.inner.flat)
    {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    (A.wall p : ℂ) ∉ closure (fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace) := by
  have hKc := (isCompact_closure_cap hN.1).image_of_continuousOn (launch_closed_inner_coordinate hN hA).1
  have hfill := (fillH_mono (launch_prefix_subset hN hA h0 hc)).trans (le_of_eq (launch_inner_fill hN hA))
  have hpouter : p ∈ N.outer.flat := Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 hp)).1
  intro h
  obtain ⟨z,hz,he⟩ := closure_minimal (hfill.trans inter_subset_left) hKc.isClosed h
  have hzp := (launch_closed_outer_coordinate hA).2 (closure_mono (inner_subset_outer hN) hz)
    (cap_real_mem_closure hN.2.2.1 hpouter) (he.trans (localCoord_real hA hpouter).symm)
  exact hpout (cap_real_mem_flat_of_closure hN.1 (hzp ▸ hz))

theorem launch_wall_alive {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {p : ℝ} (hp : p ∈ N.middle.flat) (hpout : p ∉ N.inner.flat)
    {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half)
    {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0) {T : ℝ} (hT : 0 ≤ T)
    (hfill : fwdHull W T = fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace) :
    ∃ u, IsForwardSol W (A.wall p : ℂ) T u := by
  have hclear : (A.wall p : ℂ) ∉ closure (fwdHull W T) := by
    rw [hfill]
    exact launch_wall_off_filled_prefix hN hA hp hpout h0 hc
  have h0mid : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩
  have h0wall : A.wall 0 = 0 := by
    unfold Launch.wall
    rw [show realPt 0 = pt 0 by simp [realPt],hA.2.1]
    rfl
  have hpouter : p ∈ N.outer.flat := Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 hp)).1
  have hpne : p ≠ 0 := fun he => hpout (he ▸ ⟨hN.1.1.le,hN.1.2.1.le⟩)
  have hwall : A.wall p ≠ W 0 := fun he => hpne (hA.2.2.2.2.2.2.2.2.1.injOn hpouter h0mid (he.trans (hW0.trans h0wall.symm)))
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hclear
  exact ZhanGT4.exists_isForwardSol_of_disjoint_ball_gen hW hwall hT hε
    (Set.disjoint_left.2 fun z hz h => hball hz (subset_closure h))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_wall_off_filled_prefix
#print axioms IGBlueprint.Lib.N4_1.launch_wall_alive
