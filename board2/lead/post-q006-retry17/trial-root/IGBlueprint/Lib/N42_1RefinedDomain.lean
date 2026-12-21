import IGBlueprint.Lib.N42_1ActiveDomain
import IGBlueprint.Lib.N42_1FreshJoin

/-! An actual joined local piece changes only the old active open
component. The physical surviving region is the conformal image of
the new local complement together with all old passive components. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open SupercriticalConformalCovariance
open scoped Classical

namespace IGBlueprint.Lib.N42_1RefinedDomain
open N42_1ActiveDomain N42_1LiveChart N42_1RayProfile N42_1FreshJoin

/-- A closed-chart value lying in the old surviving physical half-plane
must come from the conformal interior. Every real bank value either
lies on the old trace or is on the original real boundary. -/
theorem interior_of_surviving {c : Cursor} (hc : LiveChart c) (hp : N42_1RayProfile.Profile c)
    {z : Sph} (hz : z∈closure half) {y : ℂ} (hy : y∈H\c.past.finiteTrace)
    (he : c.chart z=pt y) : z∈half := by
  rcases N1_1.mem_cl_cases hz with hPole|⟨w,hw,rfl⟩
  · rw [hPole,hc.infinity] at he
    exact (OnePoint.infty_ne_coe _ he).elim
  by_cases hwH : w∈H
  · exact ⟨w,hwH,rfl⟩
  have him : w.im=0 := le_antisymm (le_of_not_gt hwH) hw
  have hwr : w=(w.re:ℂ) := Complex.ext (by simp) (by simp [him])
  have hReal : c.chart (realPt w.re)=pt y := by rw [←show pt w=realPt w.re from congrArg pt hwr];exact he
  have hw0 : w.re≠0 := by
    intro h
    rw [h,hc.tip] at hReal
    apply hy.2
    change pt y∈c.past.trace
    rw [←hReal]
    exact N9_8.run_mem_trace c.past 1
  obtain ⟨s,hs⟩ := N42_1HeightInvariant.exists_side_ray hw0
  have hFree : c.chart (realPt w.re)∉c.past.trace := by rw [hReal];exact hy.2
  obtain ⟨v,hv,hvr,_⟩ := hp.2.2.1 s w.re hs hFree
  have hyReal : y=(v:ℂ) := OnePoint.coe_injective (hReal.symm.trans hvr)
  have : (0:ℝ)<y.im := hy.1
  rw [hyReal,Complex.ofReal_im] at this
  exact (lt_irrefl _ this).elim

/-- The new off-trace domain after joining the exact physical image.
The chart and old complement are the actual old retained data. -/
theorem refined_domain {c : Cursor} (hc : LiveChart c) (hp : N42_1RayProfile.Profile c)
    {C D : Window} (hf : IsConformalBijection (localCoord c.chart) hWin C)
    (hOld : H\c.past.finiteTrace=points C∪points D)
    (hDis : Disjoint (points C) (points D))
    {q d : Curve} (hq : q.trace⊆closure half)
    (hd : d.trace=c.past.trace∪c.chart '' q.trace) :
    H\d.finiteTrace=(localCoord c.chart) '' (H\q.finiteTrace)∪points D := by
  let f := localCoord c.chart
  have hC : points C⊆H\c.past.finiteTrace := by rw [hOld];exact subset_union_left
  have hD : points D⊆H\c.past.finiteTrace := by rw [hOld];exact subset_union_right
  have hSurvive (y : ℂ) (hy : y∈H\c.past.finiteTrace) (hz : pt y∈c.chart '' q.trace) :
      ∃ x : ℂ,x∈H ∧ pt x∈q.trace ∧ f x=y := by
    obtain ⟨z,hz,he⟩ := hz
    obtain ⟨x,hx,rfl⟩ := interior_of_surviving hc hp (hq hz) hy he
    exact ⟨x,hx,hz,OnePoint.coe_injective ((active_pt hp hx).trans he)⟩
  ext y
  constructor
  · intro hy
    have hOldY : y∈H\c.past.finiteTrace := ⟨hy.1,fun h=>hy.2 (by change pt y∈d.trace;rw [hd];exact Or.inl h)⟩
    rcases (show y∈points C∪points D from hOld ▸ hOldY) with hCy|hDy
    · left
      obtain ⟨x,hx,hxy⟩ := hf.2.surjOn hCy
      refine ⟨x,⟨hx,?_⟩,hxy⟩
      intro h
      apply hy.2
      change pt y∈d.trace
      rw [hd]
      exact Or.inr ⟨pt x,h,(active_pt hp hx).symm.trans (congrArg pt hxy)⟩
    · exact Or.inr hDy
  · rintro (⟨x,hx,rfl⟩|hDy)
    · have hOldY := hC (hf.2.mapsTo hx.1)
      refine ⟨hOldY.1,?_⟩
      intro h
      change pt (f x)∈d.trace at h
      rw [hd] at h
      obtain ⟨u,hu,huT,huEq⟩ := hSurvive (f x) hOldY (h.resolve_left hOldY.2)
      have he := hf.2.injOn hu hx.1 huEq
      exact hx.2 (he ▸ huT)
    · have hOldY := hD hDy
      refine ⟨hOldY.1,?_⟩
      intro h
      change pt y∈d.trace at h
      rw [hd] at h
      obtain ⟨x,hx,_,rfl⟩ := hSurvive y hOldY (h.resolve_left hOldY.2)
      exact Set.disjoint_left.1 hDis (hf.2.mapsTo hx) hDy

/-- A real connector of any length, including an infinite one, reveals
no new open-half-plane points in the physical complement. -/
theorem unchanged_domain {c : Cursor} (hc : LiveChart c) (hp : N42_1RayProfile.Profile c)
    {q d : Curve} (hq : q.trace⊆closure half) (hReal : Disjoint q.trace half)
    (hd : d.trace=c.past.trace∪c.chart '' q.trace) :
    H\d.finiteTrace=H\c.past.finiteTrace := by
  ext y
  constructor
  · intro h
    exact ⟨h.1,fun hy=>h.2 (by change pt y∈d.trace;rw [hd];exact Or.inl hy)⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro hy
    change pt y∈d.trace at hy
    rw [hd] at hy
    obtain ⟨z,hz,he⟩ := hy.resolve_left h.2
    exact Set.disjoint_left.1 hReal hz (interior_of_surviving hc hp (hq hz) h he)

end IGBlueprint.Lib.N42_1RefinedDomain

#print axioms IGBlueprint.Lib.N42_1RefinedDomain.interior_of_surviving
#print axioms IGBlueprint.Lib.N42_1RefinedDomain.refined_domain
#print axioms IGBlueprint.Lib.N42_1RefinedDomain.unchanged_domain
