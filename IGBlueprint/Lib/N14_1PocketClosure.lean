import IGBlueprint.Lib.N14_1CapHit

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric

/-- The closed conformal half-plane parametrizes exactly the closure of
the physical pocket. -/
theorem pocket_chart_image_closure {c : Curve} {p : Pocket} (hp : p.ofChord c) :
    p.chart '' closure half = closure (onSphere p.dom) := by
  have h := hp.2.2.2.2.1
  have him := h.1.1.1.2.2.1.image_eq
  have hmaps : MapsTo p.chart half (onSphere p.dom) := h.1.1.1.2.2.1.mapsTo
  have hsub := hmaps.closure_of_continuousOn h.1.1.2
  have hK : IsClosed (p.chart '' closure half) :=
    (isClosed_closure.isCompact.image_of_continuousOn h.1.1.2).isClosed
  refine Subset.antisymm (image_subset_iff.2 hsub) (closure_minimal ?_ hK)
  rw [← him]
  exact image_mono subset_closure

/-- A half-disk in the chart of one holder whose image lies in the other
holder's pocket gives actual local inclusion of the closed physical
pockets at the common opening. -/
theorem exists_local_pocket_closure_subset {c : Curve} {p q : Pocket}
    (hp : p.ofChord c) (hentry : p.entry = pt 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hcap : localCoord p.chart '' halfDisk ρ ⊆ points q.dom) :
    ∃ r > 0, closure (onSphere p.dom) ∩ ball (pt 0) r ⊆ closure (onSphere q.dom) := by
  let S := pt '' halfDisk ρ
  have hS : S ⊆ half := image_mono fun z hz => (N26_2.mem_halfDisk.1 hz).1
  have hScl : closure S ⊆ closure half := closure_mono hS
  have hchart := hp.2.2.2.2.1
  have hmap : MapsTo p.chart S (onSphere q.dom) := by
    rintro _ ⟨z,hz,rfl⟩
    have hzH : pt z ∈ half := hS ⟨z,hz,rfl⟩
    obtain ⟨u,hu,he⟩ := hchart.1.1.1.2.2.1.mapsTo hzH
    have hloc : localCoord p.chart z = u := by change value (p.chart (pt z)) = u; rw [← he]; rfl
    exact ⟨u,hloc ▸ hcap ⟨z,hz,rfl⟩,he⟩
  have hmapcl := hmap.closure_of_continuousOn (hchart.1.1.2.mono hScl)
  let V := pt '' ball (0 : ℂ) ρ
  let K := closure half \ V
  let T := p.chart '' K
  have hK : IsCompact K := isClosed_closure.isCompact.diff (N6_3Nest.isOpen_pt_image isOpen_ball)
  have hT : IsClosed T := (hK.image_of_continuousOn (hchart.1.1.2.mono sdiff_subset)).isClosed
  have h0 : pt 0 ∉ T := by
    rintro ⟨u,hu,he⟩
    have hu0 : u = pt 0 := hchart.2 hu.1 N17_2Chart.pt_zero_mem (he.trans hentry.symm)
    exact hu.2 ⟨0,by rw [Metric.mem_ball,dist_self]; exact hρ,hu0.symm⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hT.isOpen_compl (pt 0) h0
  refine ⟨r,hr,?_⟩
  rintro z ⟨hz,hzb⟩
  obtain ⟨u,hu,he⟩ := (pocket_chart_image_closure hp).symm ▸ hz
  have huV : u ∈ V := by
    by_contra hn
    exact hball hzb ⟨u,⟨hu,hn⟩,he⟩
  obtain ⟨v,hv,rfl⟩ := huV
  have him : 0 ≤ v.im := N1_1.mem_closure_half hu
  have hvnorm : ‖v‖ ≤ ρ := (show ‖v‖ < ρ from by simpa only [Metric.mem_ball,dist_zero_right] using hv).le
  have hvS : pt v ∈ closure S := by
    rw [show S = pt '' halfDisk ρ from rfl,N6_3Nest.closure_semi hρ]
    exact ⟨v,⟨him,hvnorm⟩,rfl⟩
  exact he ▸ hmapcl hvS

/-- The two genuine free-side pockets have identical physical closures
in a neighborhood of their common opening. The radius is chosen after the
actual common holder trace is known. -/
theorem exists_common_pocket_closure {c d : Curve} {p q : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord d) (hp0 : p.entry = pt 0) (hq0 : q.entry = pt 0)
    (hbase : p.base = q.base) {r : ℝ} (hr : 0 < r)
    (htrace : c.trace ∩ ball (pt 0) r = d.trace ∩ ball (pt 0) r) :
    ∃ ε > 0, closure (onSphere p.dom) ∩ ball (pt 0) ε =
      closure (onSphere q.dom) ∩ ball (pt 0) ε := by
  obtain ⟨ρ,hρ,hcap⟩ := exists_common_pocket_cap hp hq hp0 hbase hr htrace
  obtain ⟨σ,hσ,hcap'⟩ := exists_common_pocket_cap hq hp hq0 hbase.symm hr htrace.symm
  obtain ⟨a,ha,hsub⟩ := exists_local_pocket_closure_subset hp (q := q) hp0 hρ hcap
  obtain ⟨b,hb,hsub'⟩ := exists_local_pocket_closure_subset hq (q := p) hq0 hσ hcap'
  refine ⟨min a b,lt_min ha hb,?_⟩
  exact Subset.antisymm (fun z hz => ⟨hsub ⟨hz.1,(ball_subset_ball (min_le_left _ _)) hz.2⟩,hz.2⟩)
    (fun z hz => ⟨hsub' ⟨hz.1,(ball_subset_ball (min_le_right _ _)) hz.2⟩,hz.2⟩)

end IGBlueprint.Lib.N14_1
