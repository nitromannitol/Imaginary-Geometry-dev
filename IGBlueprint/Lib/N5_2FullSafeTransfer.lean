import IGBlueprint.Lib.N5_2BankTransfer
import IGBlueprint.Lib.N4_6ClosedHit

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N5_2L

/-- If the entire finite local path lies inside the genuine region,
its matched physical record is the entire ambient path. In particular
the latter cannot continue to the pocket closing vertex. -/
theorem full_safe_transfer {Fset : Set {N : Nest // N.valid}}
    (hF : ∀ N : {N : Nest // N.valid},∀ K V : Set (closure half),IsCompact K → IsOpen V →
      K⊆innerRelative N.val → outerRelative N.val⊆V →
      ∃ M∈Fset,K⊆innerRelative M.val ∧ outerRelative M.val⊆V)
    {p : Pocket} {c b l : Curve} (hp : p.ofChord c) {x y : ℝ} (hx : x∈p.side.ray)
    (h0 : p.chart (realPt x)=realPt y) {w v : Word} (hw : w.ready) (hv : v.ready)
    (hb0 : b.start=pt 0) (hb : b.trace⊆closure half)
    (hl0 : l.start=pt 0) (hl : l.trace⊆closure half) (hfin : pole∉l.trace)
    (hrec : ∀ N∈Fset,MapsTo (translate (y:ℂ)) (closure (onSphere N.val.outer.inside)) (onSphere p.dom∪p.base) →
      (⟨w,id,fun _=>0⟩ : Launch).segment N.val b =
      (⟨v,embedAt (InverseOn p.chart (closure half)) y x,
        fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+y))⟩ : Launch).segment N.val l)
    (hbefore : ∀ r∈unitInterval,translate (x:ℂ) (l.run r)∈half∪p.side.physicalRay) :
    MapsTo (translate (y:ℂ)) b.trace (onSphere p.dom∪p.base) := by
  let F := embedAt p.chart x y
  let A : Launch := ⟨v,embedAt (InverseOn p.chart (closure half)) y x,
    fun z=> -p.arg (localCoord (InverseOn p.chart (closure half)) (z+y))⟩
  obtain ⟨N,hN,hcover,hSafe⟩ := safe_prefix_buffer hF hp hx h0 hl hfin unitInterval.one_mem hbefore
  let D := N.val.inner.edge.trace
  have hAr : A.valid N.val := pocket_inverse_launch hp N.property hv h0 hSafe
  have hInv (z : Sph) (hz : z∈closure (onSphere N.val.outer.inside)) : F (A.embed z)=z := inverse_buffer hp hSafe z hz
  have havoid : Disjoint l.trace (A.embed '' D) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨r,hr,rfl⟩ ⟨z,hz,he⟩
    have hzc : z∈closure (onSphere N.val.outer.inside) := closure_inner_subset N.property
      (frontier_subset_closure (frontier_of_valid N.property.1 ▸ Or.inl hz))
    apply (hcover r hr).2
    change F (l.run r)∈D
    rw [←he,hInv z hzc]
    exact hz
  have hLthrough : l.through (A.embed '' D)=l := by
    rw [Curve.through,N2_9.firstTime_eq_one,N1_1.part_zero_one]
    intro u hu
    exact disjoint_left.1 havoid ⟨u,u.2,(N1_2.run_eq_rep l u)⟩ hu
  obtain ⟨hK,hseg⟩ := launch_segment_map_spec N.property hAr hl0 hl
  rw [hLthrough] at hseg
  have hId := launch_segment_map_spec N.property (launch_valid_id N.property hw) hb0 hb
  have hId' : (⟨w,id,fun _=>0⟩ : Launch).segment N.val b=b.through D := by
    have he := hId.2
    change (((⟨w,id,fun _=>0⟩ : Launch).segment N.val b).map id)=b.through (id '' D) at he
    simpa only [N1_1.map_id,image_id] using he
  have hsegEq : b.through D=A.segment N.val l := hId'.symm.trans (hrec N hN hSafe)
  have htr := congrArg Curve.trace hseg
  rw [trace_map_compact isClosed_closure.isCompact hK hAr.2.2.1] at htr
  have hBavoid : Disjoint (b.through D).trace D := by
    refine disjoint_left.2 fun z hz hzD=>?_
    rw [hsegEq] at hz
    have hzK := hK hz
    have hzl : A.embed z∈l.trace := htr ▸ mem_image_of_mem _ hz
    obtain ⟨r,hr,he⟩ := hzl
    have hh : F (l.run r)=z := by rw [he,hInv z hzK]
    apply (hcover r hr).2
    change F (l.run r)∈D
    rw [hh]
    exact hzD
  have hBthrough : b.through D=b := by
    have hbd : Disjoint b.trace D := by
      by_contra h
      have hh := N4_6ClosedHit.first_hits (isCompact_trace N.val.inner.edge).isClosed h
      have ht := firstTime_mem b D
      exact disjoint_left.1 hBavoid (by rw [Curve.through,N15_1.trace_part b le_rfl ht.1 ht.2]; exact ⟨_,⟨ht.1,le_rfl⟩,rfl⟩) hh
    rw [Curve.through,N2_9.firstTime_eq_one,N1_1.part_zero_one]
    intro u hu
    exact disjoint_left.1 hbd ⟨u,u.2,N1_2.run_eq_rep b u⟩ hu
  intro z hz
  apply hSafe
  apply hK
  rwa [←hsegEq,hBthrough]

end IGBlueprint.Lib.N5_2
