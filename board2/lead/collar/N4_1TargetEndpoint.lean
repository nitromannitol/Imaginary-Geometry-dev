import IGBlueprint.Lib.N4_1ActualTargetRate

/-! Protected real endpoints survive the whole normalized stopped prefix. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem target_wall_off_filled_prefix {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x p : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) (hp : p ∈ N.middle.flat)
    (hpout : p ∉ N.inner.flat) (hpx : p < x) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) :
    (Sec7.targetChangeReal (A.wall x) (A.wall p) : ℂ) ∉
      closure (Sec7.targetChange (A.wall x) '' fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace) := by
  let a := A.wall x
  have ha : 0 < a := right_anchor_wall_pos hN hA hx
  let e := affHomeo a ha (-1)
  let C := (anchorMap a ∘ localCoord A.embed) '' closure (points N.inner.inside)
  have hCc : IsCompact C := (launch_retarget_closed_inner hN hA hx).1
  have hfill := (fillH_mono (launch_prefix_subset hN hA h0 hc)).trans (le_of_eq (launch_inner_fill hN hA))
  have hs : Sec7.targetChange a '' fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace ⊆ e '' C := by
    rintro w ⟨z,hz,rfl⟩
    obtain ⟨y,hy,he⟩ := (hfill hz).1
    have hne := sub_ne_zero.mp (launch_anchor_sub_ne_zero hN hA hx y hy)
    refine ⟨anchorMap a z,⟨y,hy,?_⟩,?_⟩
    · change anchorMap a (localCoord A.embed y) = anchorMap a z
      rw [he]
    · exact (targetChange_eq_anchor_affine ha (he ▸ hne)).symm
  intro h
  obtain ⟨w,⟨z,hz,rfl⟩,he⟩ := closure_minimal hs (hCc.image e.continuous).isClosed h
  have hz' : localCoord A.embed z ≠ (a : ℂ) := sub_ne_zero.mp (launch_anchor_sub_ne_zero hN hA hx z hz)
  have he' : Sec7.targetChange a (localCoord A.embed z) = Sec7.targetChange a (A.wall p : ℂ) := by
    rw [targetChange_eq_anchor_affine ha hz',Sec7.targetChange_ofReal]
    exact he
  have hup : p ∈ N.outer.flat := Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 hp)).1
  have hza : localCoord A.embed z = (A.wall p : ℂ) := by
    have hxmid : x ∈ N.middle.flat := ⟨hp.1.trans hpx.le,hx.2.le⟩
    have hxout : x ∈ N.outer.flat := Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 hxmid)).1
    have hpa : (A.wall p : ℂ) ≠ (a : ℂ) := fun he =>
      (hA.2.2.2.2.2.2.2.2.1 hup hxout hpx).ne (Complex.ofReal_injective he)
    have h := congrArg (Sec7.targetChangeInv a) he'
    rwa [Sec7.targetChangeInv_targetChange ha.ne' hz',Sec7.targetChangeInv_targetChange ha.ne' hpa] at h
  have hpc : (p : ℂ) ∈ closure (points N.outer.inside) := cap_real_mem_closure hN.2.2.1 hup
  have hzout := closure_mono (inner_subset_outer hN) hz
  have hzp : z = (p : ℂ) := (launch_closed_outer_coordinate hA).2 hzout hpc (hza.trans (localCoord_real hA hup).symm)
  exact hpout (cap_real_mem_flat_of_closure hN.1 (hzp ▸ hz))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.target_wall_off_filled_prefix
