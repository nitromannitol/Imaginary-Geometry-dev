import IGBlueprint.Lib.N5_2ChronologicalContact
import IGBlueprint.Lib.N5_2IncidentRead
import IGBlueprint.Lib.N5_2ReversePocket
import IGBlueprint.Lib.N5_2PriorSafe
import IGBlueprint.Lib.N5_2FlowCompletion
import IGBlueprint.Lib.N5_2ActualEvents

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE InteractingSLE.PiecewiseConstantBoundaryData
open IGBlueprint.Lib.N5_3

/-- Once the common contact is on the open bank of the first pocket,
the reversed closing exclusion forces it to be in the open half-plane. -/
theorem interior_of_bank_closing {k u v θ : ℝ} (hk : flowing k) {b : Steps} (hb : b.valid)
    {η₁ η₂ : ℝ≥0 → ℂ} {ζ₁ ζ₂ : ℝ≥0∞}
    {s t : ℝ≥0} (hfc : IsFirstContact η₁ ζ₁ η₂ ζ₂ s t)
    (hco₁ : Regular (fun q=>η₁ q-u) ζ₁) (hco₂ : Regular (fun q=>η₂ q-v) ζ₂)
    (hi₁ : InjOn (fun q=>η₁ q-(u:ℂ)) {q | (q:ℝ≥0∞)≤ζ₁})
    (hi₂ : InjOn (fun q=>η₂ q-(v:ℂ)) {q | (q:ℝ≥0∞)≤ζ₂})
    (hpos₁ : 0<ζ₁) (hpos₂ : 0<ζ₂)
    (hzero₁ : η₁ 0=(u:ℂ)) (hzero₂ : η₂ 0=(v:ℂ))
    (hmiss₁ : ∀ q : ℝ≥0,(q:ℝ≥0∞)≤ζ₁ → η₁ q≠(v:ℂ))
    (hmiss₂ : ∀ q : ℝ≥0,(q:ℝ≥0∞)≤ζ₂ → η₂ q≠(u:ℂ))
    (hread : ∀ q : ℝ≥0,(q:ℝ≥0∞)<ζ₁ → 0<q → ∀ x : ℝ,x≠u → η₁ q=(x:ℂ) →
      x∉b.changes ∧ (x<u → -2<Sec4.cumWeightLeft k (leftLim b.value x+θ*QuantumZipper.chiC k)) ∧
      (u<x → -2<Sec4.cumWeightRight k (rightLim b.value x+θ*QuantumZipper.chiC k)))
    (hbad : ζ₂≠⊤ → ∀ x : ℝ,η₂ ζ₂.toNNReal=(x:ℂ) →
      (x<v → Sec4.cumWeightLeft k (leftLim b.value x+θ*QuantumZipper.chiC k)≤ -2) ∧
      (v<x → Sec4.cumWeightRight k (rightLim b.value x+θ*QuantumZipper.chiC k)≤ -2))
    {p : Pocket}
    (hp : p.ofChord (completedTrace (fun q=>η₁ q-u) ζ₁))
    (hbase : realPt (v-u)∈p.base)
    (hcomp₁ : CompletionData (completedTrace (fun q=>η₁ q-u) ζ₁))
    (hcomp₂ : CompletionData (completedTrace (fun q=>η₂ q-v) ζ₂))
    (hstart₂ : (completedTrace (fun q=>η₂ q-v) ζ₂).start=pt 0)
    (hhalf₂ : (completedTrace (fun q=>η₂ q-v) ζ₂).trace⊆closure half)
    (hterminal₂ : ζ₂≠⊤ → (η₂ ζ₂.toNNReal).im=0)
    (hbank : BankEvent k u v θ b p.side (completedTrace (fun q=>η₁ q-u) ζ₁)
      (completedTrace (fun q=>η₂ q-v) ζ₂))
    (helig : p.last<1 ∨ (b.word k u θ).legal)
    (hstrict : ∀ r : Side,∀ z∈r.ray,realPt (z+v-u)∈p.base → -2<(b.word k v θ).cum r |z|)
    (hclosing : ClosingEvent k v u θ b p.side.opp (completedTrace (fun q=>η₂ q-v) ζ₂)
      (completedTrace (fun q=>η₁ q-u) ζ₁)) :
    (s:ℝ≥0∞)<ζ₁ ∧ (t:ℝ≥0∞)<ζ₂ ∧ η₁ s∈H ∧ pt (η₁ s-u)∈bank p.chart p.side.opp := by
  let c := completedTrace (fun q=>η₁ q-u) ζ₁
  let d := completedTrace (fun q=>η₂ q-v) ζ₂
  let a := capacityClock (fun q=>η₁ q-u) ζ₁ s
  let q := capacityClock (fun q=>η₂ q-v) ζ₂ t
  have hL₁ := ct_capacity_positive hco₁ hi₁ hpos₁
  have hL₂ := ct_capacity_positive hco₂ hi₂ hpos₂
  have hc := ct_simple hco₁ hi₁ hL₁
  have hd := ct_simple hco₂ hi₂ hL₂
  have ha : c.run a=pt (η₁ s-u) := capacityClock_run hco₁ hL₁ hfc.1
  have hq : d.run q=pt (η₂ t-v) := capacityClock_run hco₂ hL₂ hfc.2.1
  have hfc' : IsFirstContact η₂ ζ₂ η₁ ζ₁ t s :=
    ⟨hfc.2.1,hfc.1,hfc.2.2.1.symm,fun i j hi hj he=>⟨(hfc.2.2.2 j i hj hi he.symm).2,(hfc.2.2.2 j i hj hi he.symm).1⟩⟩
  have hchron := firstPhysical_of_chronological hco₁ hco₂ hi₁ hi₂ hpos₁ hpos₂ hfc
  have hrev := firstPhysical_of_chronological hco₂ hco₁ hi₂ hi₁ hpos₂ hpos₁ hfc'
  have hI := incident_read_of_pocket hc hp hbase
  have hstrict' : measuredBaseLegal p.side (v-u) (b.word k v θ) c := by
    intro r side hr hbase'
    rw [hI.2.1] at hbase'
    exact hstrict side r hr (by simpa only [add_sub_assoc] using hbase')
  have hhit := hbank hI.1 (by rw [hI.2.2.2.1]; exact helig) hstrict'
  rw [hI.2.2.1,hI.2.2.2.1,hchron.1,←ha] at hhit
  obtain ⟨haI,haeq⟩ := N17_2Step.firstTime_spec (N9_8.run_mem_trace c a)
  have htime : c.firstTime {c.run a}=a := hc haI a.2 haeq
  change c.run a∈c.trace ∧ p.first<c.firstTime {c.run a} ∧ c.firstTime {c.run a}<p.last at hhit
  rw [htime] at hhit
  have ha' : (a:ℝ)∈Ioo p.first p.last := ⟨hhit.2.1,hhit.2.2⟩
  have hs : (s:ℝ≥0∞)<ζ₁ := (capacityClock_lt_one hco₁ hi₁ hpos₁ hfc.1).1 (ha'.2.trans_le hp.2.2.1)
  have hbank' : pt (η₁ s-u)∈bank p.chart p.side.opp := by
    rw [hp.2.2.2.2.2.2.2.1,Pocket.arc,N4_5B.openTrace_part hc hp.1 hp.2.1 hp.2.2.1,←ha]
    have hden : 0<p.last-p.first := sub_pos.2 hp.2.1
    refine ⟨((a:ℝ)-p.first)/(p.last-p.first),⟨div_pos (sub_pos.2 ha'.1) hden,(div_lt_one hden).2 (sub_lt_sub_right ha'.2 _)⟩,?_⟩
    congr 1
    field_simp [hden.ne']
    <;> ring
  have hne₁ : η₁ s≠(u:ℂ) := by rw [hfc.2.2.1]; exact hmiss₂ t hfc.2.1
  have hne₂ : η₂ t≠(v:ℂ) := by rw [←hfc.2.2.1]; exact hmiss₁ s hfc.1
  have hs0 : 0<s := pos_iff_ne_zero.2 fun he=>hne₁ (he ▸ hzero₁)
  have ht0 : 0<t := pos_iff_ne_zero.2 fun he=>hne₂ (he ▸ hzero₂)
  have hy : v-u∈p.side.ray := N9_8.mem_physicalRay.1 (hp.2.2.2.2.2.1 hbase)
  have hH : η₁ s∈H := by
    have hbar : 0≤(η₁ s).im := by
      have hh := N1_1.mem_closure_half (hhalf₂ (hq ▸ N9_8.run_mem_trace d q))
      change 0≤(η₂ t-v).im at hh
      simpa [←hfc.2.2.1] using hh
    by_contra hn
    let x := (η₁ s).re
    have him : (η₁ s).im=0 := le_antisymm (not_lt.1 hn) hbar
    have hx : η₁ s=(x:ℂ) := Complex.ext rfl (by simp [him])
    have hx' : η₂ t=(x:ℂ) := hfc.2.2.1.symm.trans hx
    have hx0 : x≠u := fun he=>hne₁ (he ▸ hx)
    have hxv : x≠v := fun he=>hne₂ (he ▸ hx')
    have hside : x-u∈p.side.opp.ray := by
      obtain ⟨e,he,hpre,τ,hτ,hde,_,_⟩ := hcomp₁
      have ho := prefix_shore_order ⟨he,hpre⟩ hτ hde p.side
      rcases N4_5H.ray_cases p.side (sub_ne_zero.mpr hx0) with hr|hr
      · exfalso
        have hcontact : (a:ℝ)∈sideContacts p.side c := by
          refine ⟨a.2,?_⟩
          change c.run a∈sideShore p.side
          rw [ha,hx,←Complex.ofReal_sub]
          exact subset_closure ⟨x-u,hr,rfl⟩
        exact disjoint_left.1 (gap_side_of_order hp ho) ha' hcontact
      · exact hr
    have hreadx := hread s hs hs0 x hx0 hx
    have hxleft : x<u ∧ x<v ∨ u<x ∧ v<x := by
      cases hps : p.side
      · have hy' : 0< -(v-u) := by simpa [hps,Side.ray,Side.sign] using hy
        have hx' : 0<x-u := by simpa [hps,Side.ray,Side.opp,Side.sign] using hside
        exact Or.inr ⟨by linarith,by linarith⟩
      · have hy' : 0<v-u := by simpa [hps,Side.ray,Side.sign] using hy
        have hx' : 0< -(x-u) := by simpa [hps,Side.ray,Side.opp,Side.sign] using hside
        exact Or.inl ⟨by linarith,by linarith⟩
    have ht : (t:ℝ≥0∞)<ζ₂ := by
      by_contra hn
      have he := le_antisymm hfc.2.1 (le_of_not_gt hn)
      have hfin : ζ₂≠⊤ := by rw [←he]; exact ENNReal.coe_ne_top
      have ht' : t=ζ₂.toNNReal := by rw [←he,ENNReal.toNNReal_coe]
      have hb' := hbad hfin x (ht' ▸ hx')
      rcases hxleft with h|h
      · exact (hreadx.2.1 h.1).not_ge (hb'.1 h.2)
      · exact (hreadx.2.2 h.1).not_ge (hb'.2 h.2)
    have hq1 := (capacityClock_lt_one hco₂ hi₂ hpos₂ hfc.2.1).2 ht
    have hq0 : 0<(q:ℝ) := by
      refine lt_of_le_of_ne q.2.1 ?_
      intro he
      apply hne₂
      have hh := hq
      rw [←he,show d.run 0=d.start from rfl,hstart₂] at hh
      exact sub_eq_zero.1 (OnePoint.coe_injective hh.symm)
    have hxR : u-v∈p.side.opp.ray := by
      change 0<p.side.opp.sign*(u-v)
      rw [N6_6.opp_sign]
      change 0<p.side.sign*(v-u) at hy
      nlinarith
    have hzR : x-v∈p.side.opp.ray := by
      cases hps : p.side <;> simp_all [Side.ray,Side.sign,Side.opp] <;> linarith
    have hfar : |u-v| < |x-v| := by
      cases hps : p.side <;> simp_all [Side.ray,Side.sign,Side.opp,abs_of_neg,abs_of_pos] <;> linarith
    have hmiss : realPt (u-v)∉d.trace := by
      intro h
      obtain ⟨r,hr,he⟩ := capacity_of_finiteTrace hco₂ (show pt (↑(u-v):ℂ)∈d.trace from h)
      exact hmiss₂ r hr (by push_cast at he; linear_combination he)
    have hsafe := prior_safe hp hbase hstart₂ hhalf₂ ⟨hq0,hq1.le⟩ hchron.2
    have hprev : ∀ r∈Ico (0:ℝ) q,∀ z∈p.side.opp.ray,d.run r=realPt z → |z| < |u-v| := by
      intro r hr z hz he
      have h := hsafe r hr
      have htrans : translate (↑(v-u):ℂ) (realPt z)=realPt (z+v-u) := by
        change pt (↑z+↑(v-u):ℂ)=pt (↑(z+v-u):ℂ)
        push_cast; congr 1; ring
      rw [he,htrans] at h
      have hbase' : realPt (z+v-u)∈p.base := h.resolve_left
        (fun h=> (N4_5B.realPt_mem_frontier _).2 (N6_6Region.dom_in hp h).1)
      have hside' := N9_8.mem_physicalRay.1 (hp.2.2.2.2.2.1 hbase')
      cases hps : p.side <;> simp_all [Side.ray,Side.sign,Side.opp,abs_of_neg,abs_of_pos] <;> linarith
    have hqz : d.run q=realPt (x-v) := by rw [hq,hx',←Complex.ofReal_sub]; rfl
    obtain ⟨p',hp',hside',hbase',hlast,hexit⟩ := reverse_pocket hcomp₂ hxR hzR hfar hmiss ⟨hq0,hq1⟩ hqz hprev
    have hI' := incident_read_of_pocket hd hp' hbase'
    rw [hside'] at hI'
    have hheight : -lam k<p.side.opp.sign*(rightLim b.value x+θ*QuantumZipper.chiC k) := by
      cases hps : p.side
      · have hu' : u<x := by
          have h : 0<x-u := by simpa [hps,Side.ray,Side.opp,Side.sign] using hside
          linarith
        simpa [Side.opp,Side.sign] using (Restart.FCPlumb.cumWeightRight_gt_iff hk.1).1 (hreadx.2.2 hu')
      · have h := (Restart.FCPlumb.cumWeightLeft_gt_iff hk.1).1 (hreadx.2.1 (by simp_all [Side.ray,Side.sign,Side.opp] <;> linarith))
        rw [Exist.StagedLaw.leftLim_eq_of_notMem hb hreadx.1,←Exist.StagedLaw.rightLim_eq_of_notMem hb hreadx.1] at h
        simpa [Side.opp,Side.sign] using neg_lt_neg h
    have he : incidentExit p.side.opp (u-v) d=realPt (x-v) := hI'.2.2.2.2.trans hexit
    have hclose := hclosing hI'.1 (by rw [hI'.2.2.2.1,hlast]; exact hq1)
    have hv : (value (incidentExit p.side.opp (u-v) d)).re=x-v := by rw [he]; change ((↑(x-v):ℂ)).re=x-v; exact Complex.ofReal_re _
    have hclose' := hclose (by rw [hv,he]) (by rw [hv,sub_add_cancel]; exact hreadx.1)
      (by rw [hv,sub_add_cancel]; exact hheight)
    apply hclose'
    rw [hrev.1,he,hx',←Complex.ofReal_sub]
    rfl
  have ht : (t:ℝ≥0∞)<ζ₂ := by
    by_contra hn
    have he := le_antisymm hfc.2.1 (le_of_not_gt hn)
    have hfin : ζ₂≠⊤ := by rw [←he]; exact ENNReal.coe_ne_top
    have h := hterminal₂ hfin
    rw [←he,ENNReal.toNNReal_coe,←hfc.2.2.1] at h
    exact (show 0<(η₁ s).im from hH).ne' h
  exact ⟨hs,ht,hH,hbank'⟩

end IGBlueprint.Lib.N5_2
