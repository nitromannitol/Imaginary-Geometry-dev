import IGBlueprint.Lib.N6_3Open
import IGBlueprint.Lib.N4_1ReferenceDilation
import IGBlueprint.Lib.N19_2

/-! For a global change of chart preserving the closed half-plane, the
launch segment is the literal prefix of the globally mapped curve.
The inverse on the closed cap reads the same global map. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped Classical

namespace IGBlueprint.Lib.N6_3OpeningSegment

/-- The endpoint of a globally continuously mapped curve. -/
theorem map_start {g : SphereMap} (hg : Continuous g) (c : Curve) :
    (c.map g).start=g c.start := by
  rw [N17_2Chart.map_eq isCompact_univ (subset_univ _) hg.continuousOn,N4_3Rep.start_ofRaw,
    N17_2Chart.comp_apply]
  exact congrArg g (N1_2.run_eq_rep c 0).symm

/-- First-visit segments for a globally invertible chart pullback. -/
theorem segment_eq {N : Nest} (hN : N.valid) {B : Launch} (hB : B.valid N)
    {g : SphereMap} (hg : Continuous g) (hF : Continuous B.embed)
    (hGF : Function.LeftInverse g B.embed) (hFG : Function.RightInverse g B.embed)
    (hg0 : g (pt 0)=pt 0) (hgh : MapsTo g (closure half) (closure half))
    {c : Curve} (h0 : c.start=pt 0) (htr : c.trace⊆closure half) :
    B.segment N c=(c.map g).through N.inner.edge.trace := by
  let E := B.embed '' N.inner.edge.trace
  let d := c.map g
  let p := c.through E
  have hEc : IsClosed E := ((N37_3.isCompact_trace N.inner.edge).image hF).isClosed
  have hE : g '' E=N.inner.edge.trace := by
    rw [show E=B.embed '' N.inner.edge.trace from rfl,←image_comp]
    rw [show g∘B.embed=id from funext hGF,image_id]
  have hcut : d.through N.inner.edge.trace=p.map g := by
    change (c.map g).through N.inner.edge.trace=(c.through E).map g
    have hgi : Function.Injective g := fun x y h => (hFG x).symm.trans ((congrArg B.embed h).trans (hFG y))
    rw [←hE,N4_1.through_map_injective hg hgi hEc]
  have hd0 : d.start=pt 0 := by rw [map_start hg,h0,hg0]
  have hdtr : d.trace⊆closure half := by
    change (c.map g).trace⊆closure half
    rw [N7_1C.trace_map c hg]
    exact image_subset_iff.2 (hgh.mono_left htr)
  have hDsub : (d.through N.inner.edge.trace).trace⊆closure (onSphere N.inner.inside) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := N37_3.trace_through_subset d N.inner.edge.trace hz
    exact N37_3.run_mem_closure hN.1 hd0 hdtr ht.1 ht.2
  have hy (z : Sph) (hz : z∈p.trace) : g z∈closure (onSphere N.outer.inside) := by
    apply N4_1.closure_inner_subset hN
    apply hDsub
    rw [hcut,N7_1C.trace_map p hg]
    exact ⟨z,hz,rfl⟩
  change p.map (InverseOn B.embed (closure (onSphere N.outer.inside))) = d.through N.inner.edge.trace
  rw [hcut]
  apply N17_2Chart.map_congr (K:=p.trace) subset_rfl
  intro z hz
  have he : ∃ w, w∈closure (onSphere N.outer.inside) ∧ B.embed w=z := ⟨g z,hy z hz,hFG z⟩
  have hInv := Classical.epsilon_spec he
  exact hB.2.2.2.1 hInv.1 (hy z hz) (hInv.2.trans (hFG z).symm)

/-- A fixed globally invertible matching launch therefore reads every
sufficiently small germ stub of the same mapped curve. -/
theorem segment_stubs {N : Nest} (hN : N.valid) {B : Launch} (hB : B.valid N)
    {g : SphereMap} (hg : Continuous g) (hF : Continuous B.embed)
    (hGF : Function.LeftInverse g B.embed) (hFG : Function.RightInverse g B.embed)
    (hg0 : g (pt 0)=pt 0) (hgh : MapsTo g (closure half) (closure half)) :
    ∃ M : ℕ, ∀ n≥M, ∀ c : Curve, c.start=pt 0 → c.trace⊆closure half →
      (B.segment N c).stub (N6_3.rad n)=(c.map g).stub (N6_3.rad n) := by
  obtain ⟨M,hM⟩ := N6_3.through_inner_stub hN
  refine ⟨M,fun n hn c h0 htr=>?_⟩
  rw [segment_eq hN hB hg hF hGF hFG hg0 hgh h0 htr]
  exact hM n hn (c.map g) (by rw [map_start hg,h0,hg0])

end IGBlueprint.Lib.N6_3OpeningSegment

#print axioms IGBlueprint.Lib.N6_3OpeningSegment.map_start
#print axioms IGBlueprint.Lib.N6_3OpeningSegment.segment_eq
#print axioms IGBlueprint.Lib.N6_3OpeningSegment.segment_stubs
