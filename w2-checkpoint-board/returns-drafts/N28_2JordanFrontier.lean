import IGBlueprint.Lib.N30_1RayLoops
import IGBlueprint.Lib.N21_3Kern
import IGBlueprint.Lib.N23_1DiskNoncut
import InteractingSLE.Foundations.Topology.Schoenflies.Disc

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open LQGMetric.JordanMap (IsJordanCurve)
open InteractingSLE.WangWu (jordanIn jordanOut JordanSides)

namespace IGBlueprint.Lib.N28_2
open IGBlueprint SphereTopology

/-- The spherical exterior of an actual Jordan loop has exactly that
loop as its frontier. Its complementary bounded component is open
and has compact closure in the finite plane. -/
theorem unboundedComp_jordan_frontier {J : Set ℂ} (hJ : IsJordanCurve J) :
    frontier (unboundedComp J) = pt '' J := by
  obtain ⟨hIo,hIp,hIb,hIne,hOo,hOp,hOb,hIf,hOf⟩ := JordanSides hJ
  let A := pt '' jordanIn J
  let B := (pt '' closure (jordanIn J))ᶜ
  have hAo : IsOpen A := OnePoint.isOpenMap_coe _ hIo
  have hBo : IsOpen B := ((hIb.isCompact_closure.image OnePoint.continuous_coe).isClosed).isOpen_compl
  have hAB : Disjoint A B := by
    apply disjoint_left.2
    rintro _ ⟨z,hz,rfl⟩ hB
    exact hB (mem_image_of_mem _ (subset_closure hz))
  have hpB : pole ∈ B := fun ⟨z,hz,he⟩ => OnePoint.coe_ne_infty z he
  have hsplit : (pt '' J)ᶜ ⊆ A ∪ B := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact Or.inr hpB
    | coe z =>
      have hz : z ∉ J := fun h => hy ⟨z,h,rfl⟩
      have hz' := (InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut J ▸ hz)
      rcases hz' with h | h
      · exact Or.inl ⟨z,h,rfl⟩
      · right
        rintro ⟨w,hw,he⟩
        have hwz := OnePoint.coe_injective he
        subst w
        rw [InteractingSLE.WangWu.closure_jordanIn hJ] at hw
        rcases hw with hIn | hJ'
        · exact h.2 hIn.2
        · exact hz hJ'
  have hCB : unboundedComp J ⊆ B := by
    have hpre : IsPreconnected (unboundedComp J) := isPreconnected_connectedComponentIn
    rcases IsPreconnected.subset_or_subset hAo hBo hAB
        ((connectedComponentIn_subset _ _).trans hsplit) hpre with h | h
    · exact False.elim (disjoint_left.1 hAB (h (N21_3.pole_mem_unboundedComp J)) hpB)
    · exact h
  have hBC : B ⊆ unboundedComp J := by
    intro y hy
    induction y using OnePoint.rec with
    | infty => exact N21_3.pole_mem_unboundedComp J
    | coe z =>
      have hz : z ∉ closure (jordanIn J) := fun h => hy ⟨z,h,rfl⟩
      have hzJ : z ∉ J := fun h => hz (InteractingSLE.WangWu.mem_closure_jordanIn hJ h)
      have hz' : z ∈ jordanIn J ∪ jordanOut J := InteractingSLE.WangWu.compl_eq_jordanIn_union_jordanOut J ▸ hzJ
      exact N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hJ (hz'.resolve_left (fun h => hz (subset_closure h)))
  have hC : unboundedComp J = B := hCB.antisymm hBC
  have hCo : IsOpen (unboundedComp J) := by rw [hC]; exact hBo
  rw [hCo.frontier_eq]
  ext y
  constructor
  · intro hy
    by_contra hn
    rcases hsplit hn with hA | hB
    · have hdis : Disjoint A (unboundedComp J) := hAB.mono_right hCB
      exact (mem_closure_iff.1 hy.1 A hAo hA).elim
        (fun x hx => disjoint_left.1 hdis hx.1 hx.2)
    · exact hy.2 (hBC hB)
  · rintro ⟨z,hz,rfl⟩
    have hzcl : z ∈ closure (jordanOut J) := frontier_subset_closure (hOf.symm ▸ hz)
    refine ⟨?_,fun h => connectedComponentIn_subset _ _ h ⟨z,hz,rfl⟩⟩
    have hsub : pt '' jordanOut J ⊆ unboundedComp J := by
      rintro _ ⟨w,hw,rfl⟩
      exact N30_1RayLoops.pt_mem_unboundedComp_of_jordanOut hJ hw
    exact closure_mono hsub (image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem pt hzcl))

/-- On reciprocal finite coordinates, the frontier of the exterior
of the old Jordan loop is its inverted Jordan curve. -/
theorem reciprocal_jordan_frontier {a : PlaneRay} {u s : ℝ}
    (hc : ContinuousOn a.η (Icc u s)) (hclose : a.closes u s) :
    IsJordanCurve (frontier (N21_3.recipDom (a.trace s))) := by
  let J := a.η '' Icc u s
  have hJ := (N30_1RayLoops.closes_jordan hc hclose).1
  have h0 : 0 ∉ J := hclose.2.2.2.1
  have hdom : unboundedComp (a.trace s) = unboundedComp J := hclose.2.2.2.2.2
  have hF : frontier (N21_3.recipDom (a.trace s)) = (fun w : ℂ => invert (pt w)) ⁻¹' (pt '' J) := by
    unfold N21_3.recipDom
    rw [hdom,← (invertHomeo.isOpenMap.comp OnePoint.isOpenMap_coe).preimage_frontier_eq_frontier_preimage
      N21_3.continuous_invPt,unboundedComp_jordan_frontier hJ]
  have he : (fun w : ℂ => invert (pt w)) ⁻¹' (pt '' J) = Inv.inv '' J := by
    ext w
    constructor
    · rintro ⟨z,hz,he⟩
      have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
      have hh : pt z⁻¹ = pt w := by rw [← invert_pt_of_ne hz0,he,invert_invert]
      exact ⟨z,hz,OnePoint.coe_injective hh⟩
    · rintro ⟨z,hz,rfl⟩
      have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
      exact ⟨z,hz,by rw [invert_pt_of_ne (inv_ne_zero hz0),inv_inv]⟩
  rw [hF,he]
  exact InteractingSLE.Foundations.Schoenflies.isJordanCurve_image hJ
    (continuousOn_inv₀.mono (fun z hz => fun h => h0 (h ▸ hz))) inv_injective.injOn

end IGBlueprint.Lib.N28_2
