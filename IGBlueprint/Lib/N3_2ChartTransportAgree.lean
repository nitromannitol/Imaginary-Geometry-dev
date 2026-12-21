import IGBlueprint.Lib.N4_5J

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper

/-- Chart transport depends only on the interior conformal coordinate
and calibrated lift on that coordinate, independent of arbitrary values
outside the open domains. -/
theorem chartTransport_eq_of_coordinate {c d : Chart} (hc : c.IsConformal) (hd : d.IsConformal)
    (hi : EqOn c.2.1 d.2.1 QuantumZipper.H)
    (hlc : ContinuousOn c.2.2 c.dom) (hld : ContinuousOn d.2.2 d.dom)
    (hl : ∀ z∈QuantumZipper.H,c.2.2 (c.2.1 z)=d.2.2 (d.2.1 z))
    (σ a k : ℝ) (f : HField) : Chart.chartTransport hc σ a k f=Chart.chartTransport hd σ a k f := by
  have he : c.dom=d.dom := TopologicalSpace.Opens.ext (by rw [hc.coe_dom,hd.coe_dom,hi.image_eq])
  have hf : EqOn c.1 d.1 c.dom := by
    intro z hz
    have hcz := hc.fwd_mem hz
    have hcz' := hc.inv_fwd hz
    have hdz : d.2.1 (c.1 z)=z := (hi hcz).symm.trans hcz'
    exact (hd.2.2 _ hcz).symm.trans (congrArg d.1 hdz)
  have hpush (φ : HTest) : Chart.pushTest hc φ=Chart.pushTest hd φ := by
    ext z
    by_cases hz : z∈c.dom
    · have hz' : z∈d.dom := he ▸ hz
      rw [Chart.pushTest_apply_of_mem hc φ hz,Chart.pushTest_apply_of_mem hd φ hz',
        hf.deriv c.dom.isOpen hz,hf hz]
    · rw [Chart.pushTest_apply_of_notMem hc φ hz,Chart.pushTest_apply_of_notMem hd φ (he ▸ hz)]
  have hlocc := Chart.locallyIntegrableOn_of_continuousOn (hc.continuousOn_lift_inv hlc)
  have hlocd := Chart.locallyIntegrableOn_of_continuousOn (hd.continuousOn_lift_inv hld)
  ext φ
  rw [Chart.chartTransport_apply hc hlocc,Chart.chartTransport_apply hd hlocd,hpush]
  congr 1
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by
    by_cases hz : z∈QuantumZipper.H
    · simp only [hl z hz]
    · simp [φ.zero_on_compl hz]

/-- A Borel-coded actual bank chart transports the original field exactly
as the frozen pocket pullback. -/
theorem chartTransport_eq_inPocket {c : Chart} (hc : c.IsConformal) {p : Pocket} {C : Curve}
    (hp : p.ofChord C) (hi : EqOn c.2.1 (localCoord p.chart) QuantumZipper.H)
    (hlc : ContinuousOn c.2.2 c.dom) (hl : ∀ z∈QuantumZipper.H,c.2.2 (c.2.1 z)=p.arg z)
    (k : ℝ) (f : HField) : Chart.chartTransport hc 1 0 (-chi k) f=p.inPocket k f := by
  let d := N4_5J.pc p
  have hd := N4_5J.pc_conformal hp
  have ha := (N4_5J.pocket_facts hp).2.2.2.2
  have hld : ContinuousOn d.2.2 d.dom := ha.comp hd.differentiableOn_fwd.continuousOn (fun z hz=>hd.fwd_mem hz)
  rw [chartTransport_eq_of_coordinate hc hd hi hlc hld (fun z hz=>(hl z hz).trans
      (N4_5J.lift_pchart (N4_5J.pocket_facts hp).2.2.1 hz).symm)]
  exact (N4_5J.pullAdd_eq_pchart hd (N4_5J.pocket_facts hp).2.2.1 ha (chi k) f).symm

end IGBlueprint.Lib.N3_2
