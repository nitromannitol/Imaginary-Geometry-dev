import IGBlueprint.Lib.N4_1WallLimits
import IGBlueprint.Lib.N4_1LaunchCapRealRay
import IGBlueprint.Lib.N4_1LaunchPhysicalTransition
import IGBlueprint.Lib.N4_1ActiveImageBuffer

set_option autoImplicit false
noncomputable section
open Set Topology Complex
open IGBlueprint InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

/-- A common closed inverse physical point outside the inner cap is
real, with both ambient coordinates outside their closed hulls. -/
theorem exterior_physical_bank_real {N : Nest} {A B : Launch} (hn : N.valid)
    (ha : A.valid N) (hb : B.valid N)
    {K₁ K₂ : Set ℂ} (hK₁ : K₁⊆launchClosedCap N A) (hK₂ : K₂⊆launchClosedCap N B)
    {v : ℂ} (hv : v∈closure (points N.outer.inside)) (he : pt v∉N.outer.edge.trace)
    (hlost : localCoord A.embed v∉H\K₁) (hvC : v∉closure (points N.inner.inside)) :
    ∃ x : ℝ, v=(x:ℂ) ∧
      x∈Ioo N.outer.l N.outer.r ∧ x≠0 ∧
      localCoord A.embed v=(A.wall x:ℂ) ∧ localCoord B.embed v=(B.wall x:ℂ) ∧
      (A.wall x:ℂ)∉closure K₁ ∧ (B.wall x:ℂ)∉closure K₂ ∧
      A.wall x≠0 ∧ B.wall x≠0 := by
  let f := localCoord A.embed
  let g := localCoord B.embed
  have hCsub : closure (points N.inner.inside)⊆closure (points N.outer.inside) := closure_mono (inner_subset_outer hn)
  have hKA : IsCompact (launchClosedCap N A) :=
    (isCompact_closure_cap hn.1).image_of_continuousOn (launch_closed_inner_coordinate hn ha).1
  have hKB : IsCompact (launchClosedCap N B) :=
    (isCompact_closure_cap hn.1).image_of_continuousOn (launch_closed_inner_coordinate hn hb).1
  have hA : f v∉closure K₁ := by
    intro h
    obtain ⟨z,hz,hez⟩ := closure_minimal hK₁ hKA.isClosed h
    exact hvC ((launch_closed_outer_coordinate ha).2 (hCsub hz) hv hez ▸ hz)
  have hB : g v∉closure K₂ := by
    intro h
    obtain ⟨z,hz,hez⟩ := closure_minimal hK₂ hKB.isClosed h
    exact hvC ((launch_closed_outer_coordinate hb).2 (hCsub hz) hv hez ▸ hz)
  have hv0 : v.im=0 := by
    rcases outer_closed_off_edge hn hv he with h|h
    · exact h
    · exact (hlost ⟨(embed_pt ha h).2,fun h => hA (subset_closure h)⟩).elim
  let x := v.re
  have hvx : v=(x:ℂ) := Complex.ext rfl (by simp [hv0])
  have hflat : x∈N.outer.flat := cap_real_mem_flat_of_closure hn.2.2.1 (hvx ▸ hv)
  have hlne : x≠N.outer.l := by
    intro h
    apply he
    rw [hvx,h,←realPt,←hn.2.2.1.2.2.2.1]
    exact ⟨0,unitInterval.zero_mem,rfl⟩
  have hrne : x≠N.outer.r := by
    intro h
    apply he
    rw [hvx,h,←realPt,←hn.2.2.1.2.2.2.2.1]
    exact ⟨1,unitInterval.one_mem,rfl⟩
  have hxo : x∈Ioo N.outer.l N.outer.r := ⟨lt_of_le_of_ne hflat.1 hlne.symm,lt_of_le_of_ne hflat.2 hrne⟩
  have hx0 : x≠0 := by
    intro h
    apply hvC
    rw [hvx,h]
    exact cap_real_mem_closure hn.1 ⟨hn.1.1.le,hn.1.2.1.le⟩
  have hfa : f v=(A.wall x:ℂ) := hvx ▸ localCoord_real ha hflat
  have hgb : g v=(B.wall x:ℂ) := hvx ▸ localCoord_real hb hflat
  have h0 : (0:ℝ)∈N.outer.flat := ⟨hn.2.2.1.1.le,hn.2.2.1.2.1.le⟩
  have hA0 : A.wall x≠0 := fun h => hx0 (ha.2.2.2.2.2.2.2.2.1.injOn hflat h0 (h.trans (wall_origin ha).symm))
  have hB0 : B.wall x≠0 := fun h => hx0 (hb.2.2.2.2.2.2.2.2.1.injOn hflat h0 (h.trans (wall_origin hb).symm))
  exact ⟨x,hvx,hxo,hx0,hfa,hgb,fun h => hA (hfa.symm ▸ h),fun h => hB (hgb.symm ▸ h),hA0,hB0⟩

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.exterior_physical_bank_real
