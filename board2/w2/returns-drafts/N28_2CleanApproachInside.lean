import IGBlueprint.Lib.N28_2CleanApproach
import IGBlueprint.Lib.N30_1RayLoops

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open InteractingSLE.WangWu (jordanIn jordanOut)

namespace IGBlueprint.Lib.N28_2

/-- At a clean closure the genuine first approach lies strictly
inside the eventual Jordan circle. The old trace is outside the
surviving exterior, and cleanliness excludes the Jordan boundary
before the first visit. -/
theorem clean_approach_inside {a : PlaneRay} {r u s T : ℝ}
    (hg : a.geometricTo T) (hsT : s≤T)
    (hru : r<u) (hc : a.closes u s)
    (hD : Disjoint (a.η '' Icc u s) (a.trace r))
    (hI : InjOn a.η (Icc r u))
    (hLoop : Disjoint (a.η '' Ioo u s) (a.trace u)) :
    ∀ v<u,a.η v∈jordanIn (a.η '' Icc u s) := by
  let Γ := a.η '' Icc u s
  have hJ := (N30_1RayLoops.closes_jordan (hg.2.2.1.mono fun _ h=>h.trans hsT) hc).1
  intro v hv
  have hTrace : a.η v∈a.trace s := Or.inr ⟨v,hv.le.trans hc.1.le,rfl⟩
  have hN : a.η v∉Γ := by
    rintro ⟨w,hw,he⟩
    by_cases hvr : v≤r
    · exact disjoint_left.1 hD ⟨w,hw,rfl⟩ (Or.inr ⟨v,hvr,he.symm⟩)
    · have hv' : v∈Icc r u := ⟨(lt_of_not_ge hvr).le,hv.le⟩
      by_cases hwu : w=u
      · subst w
        exact hv.ne (hI hv' ⟨hru.le,le_rfl⟩ he.symm)
      · by_cases hws : w=s
        · subst w
          rw [←hc.2.1] at he
          exact hv.ne (hI hv' ⟨hru.le,le_rfl⟩ he.symm)
        · have hw' : w∈Ioo u s := ⟨lt_of_le_of_ne hw.1 hwu.symm,lt_of_le_of_ne hw.2 hws⟩
          exact disjoint_left.1 hLoop ⟨w,hw',rfl⟩ (Or.inr ⟨v,hv.le,he.symm⟩)
  have hSide : a.η v∈jordanIn Γ∪jordanOut Γ := by
    rw [←InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut]
    exact hN
  apply hSide.resolve_right
  intro hOut
  have hDomain : pt (a.η v)∈a.domain s := by
    rw [hc.2.2.2.2.2]
    exact N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hJ hOut
  exact (connectedComponentIn_subset _ _ hDomain) (mem_image_of_mem _ hTrace)

end IGBlueprint.Lib.N28_2
