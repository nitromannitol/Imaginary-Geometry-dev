import IGBlueprint.Lib.N5_3GapEnds
import IGBlueprint.Lib.N5_3PocketGenuineLift
import IGBlueprint.Lib.N5_3CellChart
import IGBlueprint.Lib.N4_5K

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N3_2
open IGBlueprint IGBlueprint.Lib.N5_3 IGBlueprint.Lib.N4_5J

/-- Every finite interior point of the normalized base of an intervening
gap is on the holder alone. In particular the full union locally agrees
with that holder there. -/
theorem gap_base_local_holder {c y : Curve} {s : Side}
    (hc : c.Simple ∧ halfChord c) (hm : SideThin s c) (hy : Pasted c y s)
    {p q : Pocket} (hp : p.ofChord c) (hs : p.side=s)
    (hq : q.ofChord (p.branch y)) (hg : q.side=p.side.opp)
    {x : ℝ} (hx : x∈q.side.ray) :
    nestedCoord p q x ∈ c.finiteTrace ∧
    ∃ r>0,(c.finiteTrace∪y.finiteTrace)∩ball (nestedCoord p q x) r⊆c.finiteTrace := by
  have hbase := N4_5ZE.base_pt hq hx
  have hreal : localCoord q.chart (x:ℂ)=(N4_5ZE.hR q x:ℂ) := by
    change value (q.chart (realPt x))=_
    rw [hbase.1]
    rfl
  have ht : p.side.sign * N4_5ZE.hR q x<0 := by
    have hh := hbase.2
    rw [hg] at hh
    change 0<p.side.opp.sign*N4_5ZE.hR q x at hh
    rw [N6_6.opp_sign] at hh
    linarith
  have hzcl : (N4_5ZE.hR q x:ℂ)∈closure IGBlueprint.H := by
    change _∈closure {z : ℂ | 0<z.im}
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have hzcl' : realPt (N4_5ZE.hR q x)∈closure half :=
    (OnePoint.continuous_coe.continuousOn (s:=closure IGBlueprint.H)).image_closure
      (mem_image_of_mem pt hzcl)
  have hcoord : pt (nestedCoord p q x)=p.chart (realPt (N4_5ZE.hR q x)) := by
    rw [nestedCoord,Function.comp_apply,hreal]
    exact N17_2Chart.pt_value (pocket_chart_finite hc hp hzcl)
  have hholder : nestedCoord p q x∈c.finiteTrace := by
    change pt (nestedCoord p q x)∈c.trace
    rw [hcoord]
    exact N6_6Compose.opp_mem hp ht
  have hneighbor : nestedCoord p q x∉y.finiteTrace := by
    change pt (nestedCoord p q x)∉y.trace
    rw [hcoord,chart_branch_mem_iff hc hm hy hp hs hzcl']
    intro h
    apply (disjoint_left.1 hq.2.2.2.2.2.2.1) _ h
    rw [←hbase.1]
    exact ⟨realPt x,N9_8.mem_physicalRay.2 hx,rfl⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 (N4_5K.isClosed_finiteTrace y).isOpen_compl _ hneighbor
  exact ⟨hholder,r,hr,fun z hz=>hz.1.elim id (fun h=>(hball hz.2 h).elim)⟩

/-- The composed gap coordinate is continuous up to every finite base
point, on the half-plane side. -/
theorem gap_base_tendsto {c y : Curve} (hc : c.Simple ∧ halfChord c)
    {p q : Pocket} (hp : p.ofChord c)
    (hb : (p.branch y).Simple ∧ halfChord (p.branch y))
    (hq : q.ofChord (p.branch y)) {x : ℝ} (hx : x∈q.side.ray) :
    Tendsto (nestedCoord p q) (𝓝[IGBlueprint.H] (x:ℂ)) (𝓝 (nestedCoord p q x)) := by
  have hbase := N4_5ZE.base_pt hq hx
  have hreal : localCoord q.chart (x:ℂ)=(N4_5ZE.hR q x:ℂ) := by
    change value (q.chart (realPt x))=_
    rw [hbase.1]
    rfl
  have hcl (u : ℝ) : (u:ℂ)∈closure IGBlueprint.H := by
    change _∈closure {z : ℂ | 0<z.im}
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have hqt : Tendsto (localCoord q.chart) (𝓝[IGBlueprint.H] (x:ℂ))
      (𝓝[IGBlueprint.H] (localCoord q.chart (x:ℂ))) :=
    (((pocket_coord_closed hb hq).1 _ (hcl x)).mono subset_closure).tendsto_nhdsWithin
      (pocket_facts hq).2.1
  have hpt := ((pocket_coord_closed hc hp).1 _ (hreal.symm ▸ hcl _)).mono subset_closure
  exact hpt.tendsto.comp hqt

end IGBlueprint.Lib.N3_2
