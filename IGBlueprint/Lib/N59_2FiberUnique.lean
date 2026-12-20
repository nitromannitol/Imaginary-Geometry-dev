import IGBlueprint.Lib.N59_2TipFiber
import IGBlueprint.Lib.N59_2BoundaryFiberAnalytic
import IGBlueprint.Lib.N4_5
import IGBlueprint.Lib.N17_2Far

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N59_2

/-- A preconnected subset of the compactified real boundary that misses
infinity and contains no nondegenerate real interval is a singleton. -/
theorem real_boundary_fiber_subsingleton {S : Set Sph}
    (hS : IsPreconnected S) (hreal : S⊆frontier half) (hfin : pole∉S)
    (hno : ∀ x y : ℝ,x<y → ¬ realPt '' Icc x y⊆S) :
    S.Subsingleton := by
  let R := fun p : Sph => (value p).re
  have hc : ContinuousOn R S := fun p hp =>
    (Complex.continuous_re.continuousAt.comp (N4_5.continuousAt_value
      (fun h => hfin (h ▸ hp)))).continuousWithinAt
  have hconn : IsPreconnected (R '' S) := hS.image _ hc
  have hr (p : Sph) (hp : p∈S) : realPt (R p)=p := by
    obtain ⟨x,hx⟩ := (N17_2Far.frontier_half_cases (hreal hp)).resolve_left
      (fun he => hfin (he ▸ hp))
    rw [hx]
    exact congrArg realPt (by simp [R,value,pt,realPt])
  intro p hp q hq
  by_contra h
  have hne : R p≠R q := fun e => h ((hr p hp).symm.trans ((congrArg realPt e).trans (hr q hq)))
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · apply hno (R p) (R q) hlt
    rintro _ ⟨t,ht,rfl⟩
    have htR := hconn.ordConnected.out (mem_image_of_mem R hp) (mem_image_of_mem R hq) ht
    obtain ⟨z,hz,he⟩ := htR
    rw [←he,hr z hz]
    exact hz
  · apply hno (R q) (R p) hlt
    rintro _ ⟨t,ht,rfl⟩
    have htR := hconn.ordConnected.out (mem_image_of_mem R hq) (mem_image_of_mem R hp) ht
    obtain ⟨z,hz,he⟩ := htR
    rw [←he,hr z hz]
    exact hz

end IGBlueprint.Lib.N59_2
