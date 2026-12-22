import IGBlueprint.Lib.N28_1Encloses
import IGBlueprint.Lib.N28_1JordanGeom
import IGBlueprint.Lib.N21_3Ray
import IGBlueprint.Lib.N24_5RayCore

/-! A first new return away from the old closing point encloses the
old filled Jordan disk and the intervening stem. Its unbounded side
is the actual exterior at the new closing time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open IGBlueprint.Lib.N30_1RayLoops
open InteractingSLE.WangWu
open LQGMetric.JordanMap (IsJordanCurve)

namespace IGBlueprint.Lib.N28_1NextExterior

/-- The closed bounded side of a Jordan curve is disjoint from its
spherical exterior. -/
theorem exterior_avoids_inside_closure {J : Set ℂ} (hJ : IsJordanCurve J) :
    Disjoint (unboundedComp J) (pt '' closure (jordanIn J)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ hx ⟨z,hz,rfl⟩
  rw [closure_jordanIn hJ] at hz
  rcases hz with hIn|hJz
  · exact N28_1Encloses.not_unbounded_of_bounded_component
      (isCompact_of_isJordanCurve' hJ) hIn.1 hIn.2 hx
  · exact N21_3.unboundedComp_subset J hx (mem_image_of_mem pt hJz)

/-- All future tips are in the closure of the old actual exterior. -/
theorem tip_in_old_closure {a : PlaneRay} (hg : a.generated) {s r : ℝ} (hsr : s≤r) :
    pt (a.η r) ∈ closure (a.domain s) := by
  have ht := N24_5Ray.atTip_of_generated hg r
  have htip := ArcNonconstancy.mapsTo_closure ht.1.1
    (ArcNonconstancy.unitCircle_subset (SectorSeparation.cpt_mem_unitCircle (a.w r)))
  rw [ht.2] at htip
  exact closure_mono (N21_3.unboundedComp_anti (N21_3.trace_mono a hsr)) htip

/-- No future tip can enter the open bounded chamber of the earlier
Jordan exterior. -/
theorem future_avoids_old_inside {a : PlaneRay} (hg : a.generated) {s r : ℝ} (hsr : s≤r)
    {J : Set ℂ} (hJ : IsJordanCurve J) (hdom : a.domain s=unboundedComp J) :
    a.η r∉jordanIn J := by
  have hO : IsOpen (pt '' jordanIn J) := OnePoint.isOpenMap_coe _ (isOpen_jordanIn hJ)
  have hsub : unboundedComp J⊆(pt '' jordanIn J)ᶜ := by
    intro z hz hzI
    exact Set.disjoint_left.1 (exterior_avoids_inside_closure hJ) hz (image_mono subset_closure hzI)
  have htip := tip_in_old_closure hg hsr
  rw [hdom] at htip
  exact fun hh=>(closure_minimal hsub hO.isClosed_compl htip) (mem_image_of_mem pt hh)

/-- Exact subsequent exterior under the old closed Jordan boundary
and the first-repeat geometry on the actual time interval. -/
theorem next_exterior {a : PlaneRay} (hg : a.generated) {s u t : ℝ}
    (hsu : s<u) (hut : u<t) {J : Set ℂ} (hJ : IsJordanCurve J)
    (hOld0 : (0:ℂ)∈jordanIn J) (hdom : a.domain s=unboundedComp J)
    (hI : InjOn a.η (Ico s t)) (he : a.η u=a.η t)
    (hNew0 : (0:ℂ)∈jordanIn (a.η '' Icc u t)) :
    a.domain t=unboundedComp (a.η '' Icc u t) := by
  let C := a.η '' Icc u t
  have hc := N24_5Ray.continuous_eta hg
  have hC : IsJordanCurve C := isJordanCurve_image_loop hut hc.continuousOn
    (hI.mono (Ico_subset_Ico_left hsu.le)) he
  have hOldC : Disjoint (jordanIn J) C := by
    refine Set.disjoint_left.2 ?_
    rintro _ hz ⟨r,hr,rfl⟩
    exact future_avoids_old_inside hg (hsu.le.trans hr.1) hJ hdom hz
  have hNest : jordanIn J⊆jordanIn C :=
    IsPreconnected.subset_jordanIn hC (isPreconnected_jordanIn hJ) hOldC ⟨0,hOld0,hNew0⟩
  have hOld : a.trace s⊆closure (jordanIn J) := by
    intro z hz
    rw [closure_jordanIn hJ]
    by_cases h : z∈J
    · exact Or.inr h
    · refine Or.inl (InteractingSLE.Foundations.ThetaCurve.mem_jordanIn_of_not_mem_jordanOut h ?_)
      intro hout
      have hd := pt_mem_unboundedComp_of_jordanOut hJ hout
      rw [←hdom] at hd
      exact N21_3.unboundedComp_subset (a.trace s) hd (mem_image_of_mem pt hz)
  have hOld' : a.trace s⊆closure (jordanIn C) := hOld.trans (closure_mono hNest)
  let B := a.η '' Ico s u
  have hBC : Disjoint B C := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨r,hr,rfl⟩ ⟨v,hv,hvEq⟩
    rcases eq_or_lt_of_le hv.2 with hvt|hvt
    · subst v
      have hrEq := hI ⟨hr.1,hr.2.trans hut⟩ ⟨hsu.le,hut⟩ (hvEq.symm.trans he.symm)
      exact hr.2.ne hrEq
    · have hrEq := hI ⟨hr.1,hr.2.trans hut⟩ ⟨hsu.le.trans hv.1,hvt⟩ hvEq.symm
      rw [hrEq] at hr
      exact hr.2.not_ge hv.1
  have hx : a.η s∈jordanIn C := by
    have h := hOld' (show a.η s∈a.trace s from Or.inr ⟨s,(show s∈Iic s from mem_Iic.2 le_rfl),rfl⟩)
    rw [closure_jordanIn hC] at h
    exact h.resolve_right (fun hsC=>Set.disjoint_left.1 hBC ⟨s,⟨le_rfl,hsu⟩,rfl⟩ hsC)
  have hB : B⊆jordanIn C := IsPreconnected.subset_jordanIn hC
    (isPreconnected_Ico.image _ hc.continuousOn) hBC ⟨a.η s,⟨s,⟨le_rfl,hsu⟩,rfl⟩,hx⟩
  have hTrace : a.trace t⊆closure (jordanIn C) := by
    rintro _ (rfl|⟨r,hr,rfl⟩)
    · exact hOld' (mem_insert _ _)
    · by_cases hrs : r≤ s
      · exact hOld' (Or.inr ⟨r,hrs,rfl⟩)
      · by_cases hru : r<u
        · exact subset_closure (hB ⟨r,⟨(lt_of_not_ge hrs).le,hru⟩,rfl⟩)
        · exact mem_closure_jordanIn hC ⟨r,⟨le_of_not_gt hru,hr⟩,rfl⟩
  refine subset_antisymm (N21_3.unboundedComp_anti ?_) ?_
  · rintro _ ⟨r,hr,rfl⟩
    exact Or.inr ⟨r,hr.2,rfl⟩
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (N21_3.pole_mem_unboundedComp C)
    intro z hz hzT
    exact Set.disjoint_left.1 (exterior_avoids_inside_closure hC) hz (image_mono hTrace hzT)

end IGBlueprint.Lib.N28_1NextExterior

#print axioms IGBlueprint.Lib.N28_1NextExterior.exterior_avoids_inside_closure
#print axioms IGBlueprint.Lib.N28_1NextExterior.tip_in_old_closure
#print axioms IGBlueprint.Lib.N28_1NextExterior.future_avoids_old_inside
#print axioms IGBlueprint.Lib.N28_1NextExterior.next_exterior
