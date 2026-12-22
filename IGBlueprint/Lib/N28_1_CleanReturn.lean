import IGBlueprint.Lib.N28_1CleanExterior
import IGBlueprint.Lib.N28_1RepeatStop
import IGBlueprint.Lib.N24_5RayCore

/-! Q011 A. The first physical repeat of a segment avoiding the
cut history gives a clean loop on the original capacity clock. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N28_1CleanReturn

/-- Exact expanded clean witnesses from first repeat and past
avoidance. No compact-screening implication is used in this geometry. -/
theorem clean_of_first_repeat {a : PlaneRay} (hg : a.generated) {l : ℝ→ℂ}
    (hl : Continuous l) (hi : Function.Injective l) (he : ∀ r,Complex.exp (l r)=a.η r)
    {s t : ℝ} (hI : InjOn a.η (Ico s t)) (hrep : ∃ u∈Ico s t,a.η u=a.η t)
    (hMiss : Disjoint (a.η '' Ioc s t) (a.trace s)) :
    ∃ v u : ℝ,v<u ∧ u<t ∧ a.η u=a.η t ∧ InjOn a.η (Ico u t) ∧
      0∉a.η '' Icc u t ∧ pt 0∉unboundedComp (a.η '' Icc u t) ∧
      a.domain t=unboundedComp (a.η '' Icc u t) ∧
      Disjoint (a.η '' Icc u t) (a.trace v) ∧ InjOn a.η (Icc v u) ∧
      Disjoint (a.η '' Ioo u t) (a.trace u) := by
  obtain ⟨u,hu,hEq⟩ := hrep
  have hst : s<t := hu.1.trans_lt hu.2
  have hsu : s<u := lt_of_le_of_ne hu.1 (fun h=>Set.disjoint_left.1 hMiss
    ⟨t,⟨hst,le_rfl⟩,rfl⟩ (Or.inr ⟨s,show s∈Iic s from self_mem_Iic,(congrArg a.η h).trans hEq⟩))
  have hc := N24_5Ray.continuous_eta hg
  have h0 := (hg 0).1
  obtain ⟨hzero,hencl⟩ := N28_1Encloses.repeated_lift_encloses hu.2 hc.continuousOn hl.continuousOn
    (fun r _=>he r) (fun h=>hu.2.ne (hi h)) hEq
  have hD : Disjoint (a.η '' Icc u t) (a.trace s) :=
    hMiss.mono_left (image_mono (show Icc u t⊆Ioc s t from fun r hr=>⟨hsu.trans_le hr.1,hr.2⟩))
  have hstem : InjOn a.η (Icc s u) := hI.mono (show Icc s u⊆Ico s t from fun r hr=>⟨hr.1,hr.2.trans_lt hu.2⟩)
  have hDis : Disjoint (a.η '' Ioo u t) (a.trace u) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨r,hr,rfl⟩ (hzero'|⟨v,hv,hveq⟩)
    · exact Complex.exp_ne_zero (l r) ((he r).trans hzero')
    · by_cases hvs : v≤ s
      · exact Set.disjoint_left.1 hMiss ⟨r,⟨hsu.trans hr.1,hr.2.le⟩,rfl⟩ (Or.inr ⟨v,hvs,hveq⟩)
      · have heq := hI ⟨(lt_of_not_ge hvs).le,hv.trans_lt hu.2⟩ ⟨hsu.le.trans hr.1.le,hr.2⟩ hveq
        exact (hv.trans_lt hr.1).ne heq
  have hdom := N28_1CleanExterior.clean_exterior hsu hu.2 hc h0 hEq hzero hencl hD hstem hDis
  exact ⟨s,u,hsu,hu.2,hEq,hI.mono (Ico_subset_Ico_left hsu.le),hzero,hencl,hdom,hD,hstem,hDis⟩

end IGBlueprint.Lib.N28_1CleanReturn

#print axioms IGBlueprint.Lib.N28_1CleanReturn.clean_of_first_repeat
