import IGBlueprint.Lib.N3_2TransitionInterval
import IGBlueprint.Lib.N4_5ZH
import IGBlueprint.Lib.N5_2InverseLift
import IGBlueprint.Lib.RadialLog
import InteractingSLE.Spec.Supplement.BHMeanReal

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N3_2
open IGBlueprint IGBlueprint.Lib N4_5J InteractingSLE Sec7 Lemma71O QuantumZipper

/-- The actual forward chart logarithm of a calibrated pocket
has imaginary part the negative of its inward winding lift. -/
theorem pocket_forward_log {p : Pocket} {c : Curve} (hp : p.ofChord c) :
    ∃ L : ℂ→ℂ,IsDerivLog (pc p).1 L (points p.dom) ∧
      ∀ z∈H,(L (localCoord p.chart z)).im= -p.arg z := by
  obtain ⟨hd,hm,hi,he,hL⟩ := pocket_facts hp
  have hc := pc_conformal hp
  have hdom := coe_pc_dom hp
  have hmaps : MapsTo (pc p).1 (points p.dom) H := by
    rw [←hdom]
    exact fun z hz=>hc.fwd_mem hz
  have hleft : LeftInvOn (pc p).1 (localCoord p.chart) H := hi.leftInvOn_invFunOn
  have hright : RightInvOn (pc p).1 (localCoord p.chart) (points p.dom) := by
    intro z hz
    have hz' : z∈(pc p).dom := by change z∈((pc p).dom:Set ℂ); rw [hdom]; exact hz
    exact hc.inv_fwd hz'
  have hLift : Lift H (localCoord p.chart) p.arg := hp.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hgd,hgL⟩ := N5_2.inverse_lift N1_1.isOpen_H p.dom.isOpen hd hLift hleft hright hmaps
  let L := fun z=>(Real.log ‖deriv (pc p).1 z‖:ℂ)+((-p.arg ((pc p).1 z)):ℂ)*Complex.I
  have hLc : ContinuousOn L (points p.dom) :=
    (Complex.continuous_ofReal.comp_continuousOn ((hgd.deriv p.dom.isOpen).continuousOn.norm.log
      (fun z hz=>norm_ne_zero_iff.mpr (hgL.2 z hz).1))).add
      (by simpa only [Function.comp_apply,Complex.ofReal_neg] using
        (Complex.continuous_ofReal.comp_continuousOn hgL.1).mul (continuousOn_const (c:=Complex.I)))
  have hLe (z : ℂ) (hz : z∈points p.dom) : Complex.exp (L z)=deriv (pc p).1 z := by
    dsimp [L]
    rw [Complex.exp_add,←Complex.ofReal_exp,Real.exp_log (norm_pos_iff.2 (hgL.2 z hz).1)]
    simpa [cis] using (hgL.2 z hz).2.symm
  refine ⟨L,⟨fun z hz=>(differentiableAt_of_exp_eq p.dom.isOpen (hgd.deriv p.dom.isOpen) hLc hLe hz).differentiableWithinAt,hLe⟩,?_⟩
  intro z hz
  simp only [L,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,
    Complex.I_re,mul_one,mul_zero,add_zero,Complex.ofReal_re,Complex.neg_re,zero_add,hleft hz]

/-- On any interval of the actual completed gap boundary already
exposed at the branch cut, the inherited pocket chart and the
active Loewner chart have exactly the same winding normalization.
A point of the genuine unhit base supplies the anchor, including
when the other side of the interval contains an opening corner. -/
theorem calibrated_gap_transition {p : Pocket} {c : Curve} (hp : p.ofChord c)
    {W : ℝ→ℝ} {η : ℝ→ℂ} (htr : IsLoewnerTrace W η)
    (hW : Continuous W) (hW0 : W 0=0) {t : ℝ} (ht : 0≤t)
    (hsub : points p.dom⊆H\fwdHull W t)
    {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (hland : ∀ x∈I,∃ v : ℂ,v∉H\fwdHull W t ∧
      Tendsto (localCoord p.chart) (𝓝[H] (x:ℂ)) (𝓝 v))
    {a : ℝ} (haI : a∈I) (ha : a∈p.side.ray) :
    ∀ x∈I,Tendsto (fun z=>(logDerivFwd W t (localCoord p.chart z)).im+p.arg z)
      (𝓝[H] (x:ℂ)) (𝓝 0) := by
  let ch := pc p
  have hc := pc_conformal hp
  have hdom := coe_pc_dom hp
  obtain ⟨L,hL,hLim⟩ := pocket_forward_log hp
  have hCd : (ch.dom:Set ℂ)⊆H\fwdHull W t := hdom.symm ▸ hsub
  obtain ⟨b,hb,_,δ,hδ,hball⟩ := N4_5ZH.base_data hp ha
  have hbn : (b:ℂ)∉closure (fwdHull W t) := by
    intro hcl
    obtain ⟨z,hzB,hzK⟩ := mem_closure_iff_nhds.1 hcl (ball (b:ℂ) δ) (ball_mem_nhds _ hδ)
    exact (hsub (hball z hzK.1 (mem_ball.1 hzB))).2 hzK
  have hbn' : p.chart (realPt a)≠pole := by rw [hb];exact OnePoint.coe_ne_infty _
  have hbase : Tendsto (localCoord p.chart) (𝓝[H] (a:ℂ)) (𝓝 (b:ℂ)) := by
    have h := N4_5ZD.chart_tendsto hp hbn'
    have he : value (p.chart (pt (a:ℂ)))=(b:ℂ) := by change value (p.chart (realPt a))=_;rw [hb];rfl
    rwa [he] at h
  have haLog := (Supp8.BHMean.tendsto_im_logDerivFwd_of_notMem_closure hW hW0 ht hbn).comp
    (tendsto_nhdsWithin_iff.2 ⟨hbase,eventually_nhdsWithin_of_forall fun z hz=>(pocket_facts hp).2.1 hz⟩)
  have harg := hp.2.2.2.2.2.2.2.2.2.2 a ha
  have hanchor : Tendsto (fun z=>(logDerivFwd W t (ch.2.1 z)-L (ch.2.1 z)).im)
      (𝓝[H] (a:ℂ)) (𝓝 0) := by
    have hh : Tendsto (fun z=>(logDerivFwd W t (localCoord p.chart z)).im+p.arg z) (𝓝[H] (a:ℂ)) (𝓝 0) := by simpa only [add_zero] using haLog.add harg
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    change _=(logDerivFwd W t (localCoord p.chart z)-L (localCoord p.chart z)).im
    rw [Complex.sub_im,hLim z hz,sub_neg_eq_add]
  have hlim (x : ℝ) (hx : x∈I) : ∃ v : ℂ,v.im=0 ∧
      Tendsto (fun z=>fwdMap W t (ch.2.1 z)) (𝓝[H] (x:ℂ)) (𝓝 v) := by
    obtain ⟨v,hv,hT⟩ := hland x hx
    obtain ⟨u,hu,hF,hlim⟩ := exists_tendsto_fwdMap_comp htr hW hW0 ht hc hCd
      (mem_Hbar_of_im_eq_zero (by simp)) hT
    exact ⟨u,im_eq_zero_of_land hW hW0 ht hu hF hv,hlim⟩
  have hres := transition_argument_zero_of_real_interval hc hdom hL
    (QuantumZipper.FwdHolo.isOpen_compl_fwdHull hW ht) hsub
    (QuantumZipper.FwdHolo.differentiableOn_fwdMap hW ht)
    (QuantumZipper.FwdHolo.injOn_fwdMap hW ht)
    (QuantumZipper.FwdHolo.mapsTo_fwdMap hW ht)
    (isDerivLog_fwdMap hW ht) hIo hIc hlim haI hanchor
  intro x hx
  apply (hres x hx).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change (logDerivFwd W t (localCoord p.chart z)-L (localCoord p.chart z)).im=_
  rw [Complex.sub_im,hLim z hz,sub_neg_eq_add]

end IGBlueprint.Lib.N3_2
