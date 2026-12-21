import IGBlueprint.Lib.N42_1RayProfile
import IGBlueprint.Lib.N42_1HeightInvariant
import IGBlueprint.Lib.N42_1ClosedChart

/-! The actual live chart has a free injective interior and carries the
current root to the old endpoint. Combined with the surviving signed-ray
profile, this controls its action on each new closed strand or connector. -/

set_option autoImplicit false
noncomputable section
open Set Topology QuantumZipper
open scoped Classical

namespace IGBlueprint.Lib.N42_1LiveChart

open N42_1RayProfile

structure LiveChart (c : Cursor) : Prop where
  continuous : ContinuousOn c.chart (closure half)
  closed : MapsTo c.chart (closure half) (closure half)
  injective : InjOn c.chart half
  free : ∀ z∈half,c.chart z∉c.past.trace
  tip : c.chart (realPt 0)=c.past.finish
  infinity : c.chart pole=pole
  finitePast : pole∉c.past.trace

/-- No finite input of the old closed physical chart maps to the pole.
Exposed old-bank points are finite, while the free ray profile
identifies each other boundary point with a genuine finite real value. -/
theorem finite_image {c : Cursor} (hc : LiveChart c) (hp : N42_1RayProfile.Profile c) {z : ℂ}
    (hz : z∈Hbar) : c.chart (pt z)≠pole := by
  by_cases hH : z∈H
  · intro h
    exact N15_6P.pole_not_half (h ▸ hp.1 (show pt z∈half from ⟨z,hH,rfl⟩))
  · have him : z.im=0 := le_antisymm (le_of_not_gt hH) hz
    have he : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [him])
    by_cases h0 : z.re=0
    · rw [he,h0]
      intro h
      exact hc.finitePast (h ▸ hp.2.1)
    · obtain ⟨s,hs⟩ := N42_1HeightInvariant.exists_side_ray h0
      rw [he]
      intro h
      have hf : c.chart (realPt z.re)∉c.past.trace := fun ht=>hc.finitePast (h ▸ ht)
      obtain ⟨y,hy,hY,_⟩ := hp.2.2.1 s z.re hs hf
      exact OnePoint.coe_ne_infty _ (hY.symm.trans h)

/-- The physical chart is injective on the old root together with all
fresh points of its closed half-plane. Consequently every fresh local
curve piece is mapped injectively, including a full infinite piece. -/
theorem injOn_free_root {c : Cursor} (hc : LiveChart c) (hp : N42_1RayProfile.Profile c) :
    InjOn c.chart {z∈closure half | z=realPt 0 ∨ c.chart z∉c.past.trace} := by
  intro x hx y hy hxy
  by_cases hx0 : x=realPt 0
  · by_contra hn
    exact (hy.2.resolve_left (fun h=>hn (hx0.trans h.symm))) (hxy ▸ hx0.symm ▸ hp.2.1)
  by_cases hy0 : y=realPt 0
  · exact False.elim ((hx.2.resolve_left hx0) (hxy.symm ▸ hy0.symm ▸ hp.2.1))
  have hxF := hx.2.resolve_left hx0
  have hyF := hy.2.resolve_left hy0
  rcases N1_1.mem_cl_cases hx.1 with hxP|⟨X,hX,rfl⟩
  · rcases N1_1.mem_cl_cases hy.1 with hyP|⟨Y,hY,rfl⟩
    · exact hxP.trans hyP.symm
    · exact False.elim (finite_image hc hp hY (by rw [hxP,hc.infinity] at hxy; exact hxy.symm))
  rcases N1_1.mem_cl_cases hy.1 with hyP|⟨Y,hY,rfl⟩
  · exact False.elim (finite_image hc hp hX (by rwa [hyP,hc.infinity] at hxy))
  by_cases hXI : X∈H
  · by_cases hYI : Y∈H
    · exact hc.injective ⟨X,hXI,rfl⟩ ⟨Y,hYI,rfl⟩ hxy
    · have hYm : Y.im=0 := le_antisymm (le_of_not_gt hYI) hY
      have hYR : Y=(Y.re:ℂ) := Complex.ext (by simp) (by simp [hYm])
      have hYn : Y.re≠0 := fun h=>hy0 (by rw [hYR,h];rfl)
      obtain ⟨s,hs⟩ := N42_1HeightInvariant.exists_side_ray hYn
      have hF : c.chart (realPt Y.re)∉c.past.trace := by rw [←show pt Y=realPt Y.re by rw [hYR];rfl];exact hyF
      have he : c.chart (pt X)=c.chart (realPt Y.re) := by rw [←show pt Y=realPt Y.re by rw [hYR];rfl];exact hxy
      exact congrArg pt ((free_fiber hp hs hF hX he).trans hYR.symm)
  · have hXm : X.im=0 := le_antisymm (le_of_not_gt hXI) hX
    have hXR : X=(X.re:ℂ) := Complex.ext (by simp) (by simp [hXm])
    have hXn : X.re≠0 := fun h=>hx0 (by rw [hXR,h];rfl)
    obtain ⟨s,hs⟩ := N42_1HeightInvariant.exists_side_ray hXn
    have hF : c.chart (realPt X.re)∉c.past.trace := by rw [←show pt X=realPt X.re by rw [hXR];rfl];exact hxF
    have he : c.chart (pt Y)=c.chart (realPt X.re) := by rw [←show pt X=realPt X.re by rw [hXR];rfl];exact hxy.symm
    exact congrArg pt (hXR.trans (free_fiber hp hs hF hY he).symm)

/-- Apply the same old chart to the new local piece and to the new live
chart. The actual updated history is the union of the old trace and
the mapped piece. This is the geometry needed for both finite flow
and finite real-connector updates. -/
theorem compose_live {c d : Cursor} (hc : LiveChart c) (hp : N42_1RayProfile.Profile c)
    {F : SphereMap} {q : Curve}
    (hF : ContinuousOn F (closure half)) (hFc : MapsTo F (closure half) (closure half))
    (hFi : MapsTo F half half) (hFj : InjOn F half)
    (hFfree : ∀ z∈half,F z∉q.trace) (hF0 : F (pt 0)=q.finish) (hFpole : F pole=pole)
    (hQ : q.trace⊆closure half) (hQf : pole∉q.trace)
    (hfresh : ∀ z∈q.trace,z≠realPt 0 → c.chart z∉c.past.trace)
    (hchart : d.chart=c.chart∘F)
    (htrace : d.past.trace=c.past.trace∪c.chart '' q.trace)
    (hfinish : d.past.finish=c.chart q.finish) :
    LiveChart d := by
  have hInj := injOn_free_root hc hp
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hchart]
    exact hc.continuous.comp hF hFc
  · rw [hchart]
    exact hc.closed.comp hFc
  · rw [hchart]
    exact hc.injective.comp hFj hFi
  · intro z hz ht
    rw [hchart,Function.comp_apply,htrace] at ht
    rcases ht with ht|⟨y,hy,he⟩
    · exact hc.free (F z) (hFi hz) ht
    · have hZ : F z∈{x∈closure half | x=realPt 0 ∨ c.chart x∉c.past.trace} :=
        ⟨subset_closure (hFi hz),Or.inr (hc.free _ (hFi hz))⟩
      have hY : y∈{x∈closure half | x=realPt 0 ∨ c.chart x∉c.past.trace} :=
        ⟨hQ hy,by
          by_cases ho : y=realPt 0
          · exact Or.inl ho
          · exact Or.inr (hfresh y hy ho)⟩
      exact hFfree z hz ((hInj hY hZ he) ▸ hy)
  · rw [hchart,Function.comp_apply]
    change c.chart (F (pt 0))=d.past.finish
    rw [hF0,hfinish]
  · rw [hchart,Function.comp_apply,hFpole,hc.infinity]
  · rw [htrace]
    rintro (h|⟨z,hz,he⟩)
    · exact hc.finitePast h
    · rcases N1_1.mem_cl_cases (hQ hz) with h|⟨w,hw,rfl⟩
      · exact hQf (h ▸ hz)
      · exact finite_image hc hp hw he

end IGBlueprint.Lib.N42_1LiveChart

#print axioms IGBlueprint.Lib.N42_1LiveChart.finite_image
#print axioms IGBlueprint.Lib.N42_1LiveChart.injOn_free_root
#print axioms IGBlueprint.Lib.N42_1LiveChart.compose_live
