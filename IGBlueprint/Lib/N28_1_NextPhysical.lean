import IGBlueprint.Lib.N28_1_NextExterior
import IGBlueprint.Lib.N28_1FirstRepeat
import IGBlueprint.Lib.N28_1ClosedAccess

/-! The first new repeated physical time yields the next actual loop
closure, without returning to the former launch. The old filled
Jordan side and the intervening stem remain inside the new Jordan
exterior by the winding and connectedness arguments. -/

set_option autoImplicit false
noncomputable section
open Set Topology
open InteractingSLE.WangWu

namespace IGBlueprint.Lib.N28_1NextPhysical
open N28_1CollisionGap N28_1FirstRepeat N28_1Encloses N28_1NextExterior N30_1RayLoops

/-- The exact geometric closing clauses, stated without importing
S28Loops, so that the frozen closing theorem can use these helpers. -/
def ClosesAt (a : PlaneRay) (u t : ℝ) : Prop :=
  u<t ∧ a.η u=a.η t ∧ InjOn a.η (Ico u t) ∧
  let C := a.η '' Icc u t
  0∉C ∧ pt 0∉unboundedComp C ∧ a.domain t=unboundedComp C

def NextAt (a : PlaneRay) (s t : ℝ) : Prop := InjOn a.η (Ico s t) ∧ ∃ u∈Ioo s t,ClosesAt a u t

/-- Every subsequent repeat is preceded by a first repeat with an
interior base, which closes the actual new Jordan exterior. -/
theorem next_of_repeat {a : PlaneRay} (ha : a.generated) {l : ℝ→ℂ}
    (hl : Continuous l) (hli : Function.Injective l) (hexp : ∀ t,Complex.exp (l t)=a.η t)
    {u₀ s : ℝ} (hOld : ClosesAt a u₀ s) (hNo : ∀ t>s,a.η t≠a.η s)
    (hRepeat : ∃ t,∃ u∈Ico s t,a.η u=a.η t) : ∃ t,NextAt a s t := by
  obtain ⟨T,u,hu,hEq⟩ := hRepeat
  have hc := N24_5Ray.continuous_eta ha
  have hNon : ¬InjOn a.η (Icc s T) := fun h=>hu.2.ne (h ⟨hu.1,hu.2.le⟩ ⟨hu.1.trans hu.2.le,le_rfl⟩ hEq)
  obtain ⟨δ,hδ,hgap⟩ := exists_collision_gap (s:=s) (T:=T) hl.continuousOn hli.injOn (fun t _=>hexp t)
  obtain ⟨t,ht,htδ,hI,v,hv,he⟩ := exists_first_repeat hδ hc.continuousOn hgap hNon
  have hst : s<t := by linarith
  have hsv : s<v := lt_of_le_of_ne hv.1 (fun h=>hNo t hst (h ▸ he.symm))
  have hC := isJordanCurve_image_loop hv.2 hc.continuousOn (hI.mono (Ico_subset_Ico_left hv.1)) he
  obtain ⟨hzero,hpole⟩ := repeated_lift_encloses hv.2 hc.continuousOn hl.continuousOn
    (fun t _=>hexp t) (fun he=>hv.2.ne (hli he)) he
  have hInside : (0:ℂ)∈jordanIn (a.η '' Icc v t) := by
    have hh : (0:ℂ)∈jordanIn (a.η '' Icc v t)∪jordanOut (a.η '' Icc v t) :=
      compl_eq_jordanIn_union_jordanOut _ ▸ hzero
    exact hh.resolve_right (fun h=>hpole (pt_mem_unboundedComp_of_jordanOut hC h))
  obtain ⟨hus,heOld,hIOld,hOldZero,hOldPole,hOldDom⟩ := hOld
  have hJ := isJordanCurve_image_loop hus hc.continuousOn hIOld heOld
  have hOldInside : (0:ℂ)∈jordanIn (a.η '' Icc u₀ s) := by
    have hh : (0:ℂ)∈jordanIn (a.η '' Icc u₀ s)∪jordanOut (a.η '' Icc u₀ s) :=
      compl_eq_jordanIn_union_jordanOut _ ▸ hOldZero
    exact hh.resolve_right (fun h=>hOldPole (pt_mem_unboundedComp_of_jordanOut hJ h))
  have hdom := next_exterior ha hsv hv.2 hJ hOldInside hOldDom hI he hInside
  exact ⟨t,hI,v,⟨hsv,hv.2⟩,hv.2,he,hI.mono (Ico_subset_Ico_left hsv.le),hzero,hpole,hdom⟩

end IGBlueprint.Lib.N28_1NextPhysical

#print axioms IGBlueprint.Lib.N28_1NextPhysical.ClosesAt
#print axioms IGBlueprint.Lib.N28_1NextPhysical.NextAt
#print axioms IGBlueprint.Lib.N28_1NextPhysical.next_of_repeat
