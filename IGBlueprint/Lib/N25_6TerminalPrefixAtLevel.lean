import IGBlueprint.Lib.N5_2MapCapGeometry
import IGBlueprint.Lib.N25_6TerminalOpeningPrefix
import IGBlueprint.Lib.N25_6ReciprocalTail
import IGBlueprint.Lib.N25_6ProperReadMeas

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped unitInterval NNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- Every live cursor equals the corresponding absolute prefix of any
compact level that contains its time. -/
theorem actual_level_absolute {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime U γ n))
    {j : ℕ} {t : ℝ} (ht : t≤Ray.endTime U γ j) :
    (γ j).absolute t=Ray.atClock U γ t := by
  let i:=sInf {n | t≤Ray.endTime U γ n}
  have hi : t≤Ray.endTime U γ i:=Nat.sInf_mem (s:={n | t≤Ray.endTime U γ n}) ⟨j,ht⟩
  have hij : i≤j:=Nat.sInf_le (s:={n | t≤Ray.endTime U γ n}) ht
  exact ((ordered_absolute_record hEx hC hAd hij).2 t hi).symm

set_option maxHeartbeats 8000000 in
/-- A matched compact chart lying in a selected exit window is
completed before that actual exit. The exact fromExit curve read
therefore gives the canonical finite-chart prefix. -/
theorem terminal_prefix_at_level {U : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hC : Ray.consistent (exhauster U) γ)
    (hAd : ∀ j,(γ j).admissibleTo (Ray.endTime U γ j))
    (hCont : ∀ j,γ j∈planeCont)
    {s : ℝ} {e : PlaneRay} {j : ℕ} (hs : s<Ray.endTime U γ j)
    (he : (γ j).absolute s=e)
    {o : Opening} {N : Nest} {B : Launch} (hu : o.usable N) (hB : B.valid N)
    (hFit : MapsTo (localCoord (e.inv s)∘o.f)
      (closure (points N.outer.inside)) (points (exhauster U j)))
    (hRoot : cis ((γ j).w s)=o.f 0)
    {path : ℝ→Sph} (hPath : ContinuousOn path unitInterval)
    (hPathI : InjOn path unitInterval) {t : ℝ} (ht : t∈Ioo 0 1)
    {clock : ℝ→ℝ} (hc : ContinuousOn clock (Icc 0 t))
    (hcm : StrictMonoOn clock (Icc 0 t)) (h0 : clock 0=s)
    (hLive : ∀ v∈Icc 0 t,Ray.live U γ (clock v))
    {ψ : ℝ→ℂ}
    (hCap : MapsTo ψ (Icc 0 t) (closure (points N.inner.inside)))
    (hψ₀ : ψ 0=0) (hψInterior : MapsTo ψ (Ioc 0 t) H)
    (hBefore : ∀ v∈Ico 0 t,pt (ψ v)∉N.inner.edge.trace)
    (hHit : pt (ψ t)∈N.inner.edge.trace)
    (hMap : ∀ v∈Icc 0 t,localCoord (e.inv s) (o.f (ψ v))=
      (Ray.atClock U γ (clock v)).η (clock v))
    (hExt : ∀ v∈Ioc 0 t,(Ray.atClock U γ (clock v)).η (clock v)∈e.exterior s)
    (hRead : ∀ v∈Icc 0 t,B.embed (pt (ψ v))=path v)
    (p : Seed) (g : Fld U) :
    ((o.fromExit N p s (γ j,g)).1).map B.embed=Curve.ofFun (fun u=>path (t*u)) := by
  have hz : 0<o.z.im:=by linarith [hu.1.2.1,hu.1.2.2.1]
  let T:=Ray.endTime U γ j
  let r:=(γ j).inward s
  have hK : closure (points N.inner.inside)⊆closure (points N.outer.inside):=
    closure_mono (N4_1.inner_subset_outer hu.2.1)
  have hT : clock t<T := by
    by_contra! h
    have hTV : T∈Icc (clock 0) (clock t):=⟨by rw [h0];exact hs.le,h⟩
    obtain ⟨v,hv,hvEq⟩:=intermediate_value_Icc ht.1.le hc hTV
    have hp:=hFit (hK (hCap hv))
    change localCoord (e.inv s) (o.f (ψ v))∈points (exhauster U j) at hp
    rw [hMap v hv,hvEq] at hp
    have heq:=congrArg (fun a:PlaneRay=>a.η T) (actual_level_absolute hEx hC hAd (j:=j) (t:=T) le_rfl)
    simp only [PlaneRay.absolute,min_self] at heq
    rw [←heq] at hp
    simp only [Function.comp_apply,min_self] at hp
    exact (hC j).1.1 hp
  have hTime (v:ℝ) (hv:v∈Icc 0 t) : s≤ clock v∧clock v≤T :=
    ⟨by rw [←h0];exact hcm.monotoneOn ⟨le_rfl,ht.1.le⟩ hv hv.1,
      (hcm.monotoneOn hv ⟨ht.1.le,le_rfl⟩ hv.2).trans hT.le⟩
  have hInv : (γ j).inv s=e.inv s := by
    have hh:=exterior_chart_absolute (e:=γ j) (s:=s) (T:=s) le_rfl p
    rw [he] at hh
    exact hh.1.symm
  have hJ : (γ j).jCoord s=e.jCoord s := by unfold PlaneRay.jCoord PlaneRay.j;rw [hInv]
  have hE : (γ j).exterior s=e.exterior s := by
    have hh : (γ j).trace s=e.trace s:=by rw [←he,N22_1.trace_absolute,min_self]
    unfold PlaneRay.exterior PlaneRay.domain
    rw [hh]
  have hTip (v:ℝ) (hv:v∈Icc 0 t) :
      r.tip ((clock v-s).toNNReal)=o.f (ψ v) := by
    rcases hv.1.eq_or_lt with hV|hV
    · subst v
      rw [h0,sub_self,Real.toNNReal_zero,hψ₀]
      change radialTip r.W 0=o.f 0
      rw [N20_2.radialTip_time_zero ((hAd j).1.2.2.2 s hs.le |>.2.2.2 0 (by simpa using hs.le)).1]
      simpa [r,PlaneRay.inward] using hRoot
    · have ht' : s+(↑((clock v-s).toNNReal):ℝ)=clock v:=by
        rw [Real.coe_toNNReal _ (sub_nonneg.2 (hTime v hv).1)];ring
      have hEq:=congrArg (fun a:PlaneRay=>a.η (clock v))
        (actual_level_absolute hEx hC hAd (hTime v hv).2)
      simp only [PlaneRay.absolute,Function.comp_apply,min_self] at hEq
      have hp := hExt v ⟨hV,hv.2⟩
      rw [←hEq,←hE] at hp
      have hTip := reciprocal_tip_of_geometricTo (hAd j).1 (hCont j).1.1 hs.le
        (show s+(↑((clock v-s).toNNReal):ℝ)≤T by rw [ht'];exact (hTime v hv).2)
        (by rw [ht'];exact hp)
      rw [ht',hJ,hEq,←hMap v hv] at hTip
      have hw := ((opening_sameBranch_specs o N hu).1.2.2 _ (hK (hCap hv))).1
      have hInside : o.f (ψ v)∈puncDisc :=
        ⟨(by
          have hpd : points dWin=Metric.ball (0:ℂ) 1 := by
            change interior D=D
            exact (show IsOpen D by unfold D;exact Metric.isOpen_ball).interior_eq
          have h := (N29_1.opening_full_disk o.a.w 0 0 o.z o.R o.x hz).2.mapsTo
            (hψInterior ⟨hV,hv.2⟩)
          rw [hpd] at h
          exact h),hw⟩
      have hf:=((hAd j).1.2.2.2 s hs.le).2.1.1
      have hTr : (γ j).trace s=e.trace s:=by rw [←he,N22_1.trace_absolute,min_self]
      rw [hTr,hInv] at hf
      change r.tip ((clock v-s).toNNReal)=o.f (ψ v)
      exact hTip.trans (jCoord_chart hf hInside)
  have hInvRead (v:ℝ) (hv:v∈Icc 0 t) :
      pt (ψ v)=pt (o.inv (r.tip ((clock v-s).toNNReal))) := by
    rw [hTip v hv,((opening_closed_specs o hz).2.2.1 _
      (cap_closure_Hbar hu.2.1.1 (hCap hv))).2]
  have hTcast : s+(↑((clock t-s).toNNReal):ℝ)=clock t:=by
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (hTime t ⟨ht.1.le,le_rfl⟩).1)];ring
  have hTipC : ContinuousOn r.tip (Icc 0 (clock t-s).toNNReal) :=
    ((hAd j).1.2.2.2 s hs.le).2.2.1.mono (fun u hu=>show s+(u:ℝ)≤T by linarith [NNReal.coe_le_coe.2 hu.2,hTcast])
  have hPole (u:ℝ≥0) (huu:u∈Icc 0 (clock t-s).toNNReal) : r.tip u≠o.poleImage := by
    have hct : s+(u:ℝ)∈Icc (clock 0) (clock t):=⟨by rw [h0];linarith [u.2],
      by linarith [NNReal.coe_le_coe.2 huu.2,hTcast]⟩
    obtain ⟨v,hv,hEq⟩:=intermediate_value_Icc ht.1.le hc hct
    have hEq' : (clock v-s).toNNReal=u:=by rw [hEq,add_sub_cancel_left,Real.toNNReal_coe]
    rw [←hEq',hTip v hv]
    exact ((opening_closed_specs o hz).2.2.1 _ (cap_closure_Hbar hu.2.1.1 (hCap hv))).1
  have hRaw := terminal_opening_prefix (U:=U) (e:=(γ j,g)) (ψ:=fun v=>pt (ψ v)) (o:=o) (s:=s) (clock:=clock) hPath hPathI ht hc hcm h0 hu.2.1 hB p
    hInvRead (fun v hv=>by
      rw [N5_2.closed_cap_image hu.2.1.1]
      exact ⟨_,hCap hv,rfl⟩) hBefore hHit hRead hTipC hPole
  -- Convert the canonical normalized prefix back to the raw prefix.
  rw [hRaw]
  have hPi : Function.Injective (N5_2.rawOf path) := fun u v h=>Subtype.ext
    (hPathI u.2 v.2 (by rw [←N1_2.ofFun_spec hPath u,←N1_2.ofFun_spec hPath v];exact h))
  exact N1_1J.part0_Phi hPath (N4_5B.clock_pos hPi) ⟨t,ht.1.le,ht.2.le⟩
    (lt_of_le_of_ne (N4_3Rep.Phi _ _).2.1 (N4_5B.Phi_ne_zero hPi ht.1.ne').symm)

end IGBlueprint.Lib.N25_6
