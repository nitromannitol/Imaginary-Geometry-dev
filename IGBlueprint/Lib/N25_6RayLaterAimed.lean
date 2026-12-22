import IGBlueprint.Lib.N25_6RayAimedData
import IGBlueprint.Lib.N25_6RayReciprocalData
import IGBlueprint.Lib.N25_6ActualSlitPrefix
import IGBlueprint.Lib.N25_6PhysicalSlitTrace
import IGBlueprint.Lib.N25_6SlitUpper
import IGBlueprint.Lib.N25_6AimedAnchorChoice
import IGBlueprint.Lib.N25_6SlitOldAnchor
import IGBlueprint.Lib.N25_6HydroCompareBanks
import IGBlueprint.Lib.N25_6LocalTerminalLaunch
import IGBlueprint.Lib.N25_6LateFresh

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib QuantumZipper InteractingSLE N21_3 N22_1

/-- An arbitrary fresh chart can be transported to every later
separated live cut. The actual normalized angle at the common
receiving end is preserved by the canonical slit transition. -/
theorem ray_later_aimed {z : ℂ} (hz : z∈H) {k x s t : ℝ} (hk : flowing k) (hχ : chi k≠0)
    {γ : Ray}
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    (hC : Ray.consistent (exhauster (around hWin z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around hWin z) γ n))
    (hc : ∀ n,γ n∈N20_0.planeCont)
    (hGen : ∀ n,∃ e : PlaneRay,e.generated∧γ n=e.exitRay (exhauster (around hWin z) n))
    (hst : s<t) (ht : Ray.live (around hWin z) γ t)
    (hSep : (Ray.atClock (around hWin z) γ t).X t∈Ioo 0 fullTurn)
    (hLand : terminalLands z x γ)
    {F : SphereMap} {α : ℂ→ℝ} (hAim : RayAimedData k z γ x s F α) :
    Tendsto (fun u:ℝ=>α (u+Complex.I)) atTop (𝓝 (terminalRayAngle z x t γ))∧
      Tendsto (fun u:ℝ=>α (u+Complex.I)) atBot (𝓝 (terminalRayAngle z x t γ-fullTurn)) := by
  let V:=around hWin z
  obtain ⟨hFresh,hUpper,hOldBank,hRecBank,hChord,hα,hTail,hLaunch,hBanks⟩:=hAim
  have hs:=hFresh.1
  have ht':=ht
  obtain ⟨j,hj⟩:=ht
  let T:=Ray.endTime V γ (j+1)
  have htT : t<T:=hj.trans_lt (adjacent_strict_record hEx hC hAd j).1
  have hT : Ray.live V γ T:=⟨j+1,le_rfl⟩
  obtain ⟨e,he,heEq⟩:=hGen (j+1)
  have hClock := generated_source_atClock hEx hC hAd he heEq (t:=T) le_rfl
  have hClockS : Ray.atClock V γ s=e.absolute s:=hClock s (hst.trans htT).le
  have hClockT : Ray.atClock V γ t=e.absolute t:=hClock t htT.le
  have hClipS := phase_absolute_at (e:=e) (T:=s) le_rfl
  have hClipT := phase_absolute_at (e:=e) (T:=t) le_rfl
  obtain ⟨hKs,hFrontS⟩:=actual_front_clearance hz hEx hC hAd hc hs
  obtain ⟨hKt,hFrontT⟩:=actual_front_clearance hz hEx hC hAd hc ht'
  rw [hClockS,hClipS.1] at hKs hFrontS
  rw [hClockT,hClipT.1] at hKt hFrontT
  obtain ⟨hTraceS,hFinishS⟩:=front_trace_finish hAd hs
  obtain ⟨hTraceT,hFinishT⟩:=front_trace_finish hAd ht'
  rw [hClockS,hClipS.1] at hTraceS
  rw [hClockT,hClipT.1] at hTraceT
  rw [hClockS] at hFinishS
  simp only [PlaneRay.absolute,Function.comp_apply,min_self] at hFinishS
  rw [hClockT] at hFinishT
  simp only [PlaneRay.absolute,Function.comp_apply,min_self] at hFinishT
  let K:=translate z '' (pt '' e.trace s)
  let K':=translate z '' (pt '' e.trace t)
  have hC₀ : ChordChart F (F '' half) (pt (e.η s+z)) (realPt x):=hFinishS ▸ hChord
  have hU₀ : F '' half⊆half\K:=by
    change F '' half⊆half\(translate z '' (pt '' e.trace s))
    rw [←hTraceS]
    exact hUpper
  have hOld₀ : ∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈K:=by
    change ∀ᶠ u in 𝓝 (0:ℝ),F (realPt u)∈translate z '' (pt '' e.trace s)
    rw [←hTraceS]
    exact hOldBank
  obtain ⟨hFd,hFi,hExt,hgd,hgi,hgm,R₀,hR₀,G₀,hG₀,hG₀e,hG₀r,hG₀0⟩:=
    ray_reciprocal_data hEx hC hAd hc (hst.trans htT) hT he hClock
      hC₀ hU₀ hOld₀ hRecBank hKs hFrontS hTail hLaunch
  let f:=localCoord F
  let g:=fun w=>e.jCoord s (f w-z)
  have hFin (w:ℂ) (hw:w∈H) : F (pt w)≠pole:=
    fun h=>N17_2Comp.pole_not_mem_half (h ▸ (hU₀ ⟨pt w,N1_1.pt_mem_half_iff.2 hw,rfl⟩).1)
  have hOldMean (w:ℂ) (hw:w∈H) :
      (Ray.atClock V γ s).mean (Seed.flow k 0 0) s (f w-z)=e.mean (Seed.flow k 0 0) s (f w-z) := by
    rw [hClockS,PlaneRay.mean,PlaneRay.mean,if_pos (hClipS.2.1.symm ▸ hExt hw),
      if_pos (hExt hw),extMean_absolute le_rfl]
  have hBanks₀ : ∃ r>0,∀ side:Side,∀ u∈side.ray,|u|<r→
      Tendsto (fun w=>e.mean (Seed.flow k 0 0) s (f w-z)-chi k*α w)
        (𝓝[H] (u:ℂ)) (𝓝 (side.sign*lam k)) := by
    obtain ⟨r,hr,h⟩:=hBanks
    exact ⟨r,hr,fun side u hu hur=>(h side u hu hur).congr'
      (eventually_mem_nhdsWithin.mono fun w hw=>by rw [hOldMean w hw])⟩
  have hAtS:=(N24_5Ray.atTip_of_generated he s).1
  have hXS:=(he s).2.2.2 s le_rfl |>.1
  obtain ⟨δ,θ,hδ,hδa,hθ,hForm,hδL,hθL⟩:=
    aimed_normalized_lift hk hχ hAtS hXS hR₀ hFd hExt (g:=g)
      (fun _ _=>rfl) hgd hgi hgm hG₀ hG₀e hG₀r hG₀0 hα hBanks₀
  obtain ⟨l,R,r,hl,hR,hRr,hBankInt,y,hy,hFy,hyne,hyL⟩:=
    aimed_anchor_choice (p:=e.η s) hC₀.1.2 hFin hFd hFi hOld₀
  let A (u:ℝ):=if u=0 then 0 else Function.invFunOn f H (Ray.atPoint hWin z γ (s+u))
  obtain ⟨hAc,hAi,hA0,hAH,hAE,hTrace⟩:=
    actual_slit_prefix hEx hC hAd hFresh (hst.trans htT) hT hChord
      (hU₀.trans diff_subset) hTail hLaunch he hClock
  have hAt : (t-s)∈Ioo 0 (T-s):=⟨sub_pos.2 hst,sub_lt_sub_right htT _⟩
  let B:=A '' Ioc 0 (t-s)
  have hBH : B⊆H := by rintro _ ⟨v,hv,rfl⟩;exact hAH ⟨hv.1,hv.2.trans hAt.2.le⟩
  have hTracePhys : K'=K∪F '' (pt '' B) :=
    physical_slit_trace (hTrace t ⟨hst.le,htT.le⟩) hBH hFin
  obtain ⟨W,hW,hW0,τ,hτ,c,F',hHull,hC',hImage,hBank',hRec',hComp,hTip',d,hd,hD,Rdata⟩:=
    slit_stage_chart hC₀ (hU₀.trans diff_subset) (sub_pos.2 (hst.trans htT)) hAc hAi hA0 hAH
      hAt.1 hAt.2 hl hR hRr hBankInt hTracePhys.superset hRecBank
  let R':=(ConformalImage.reflectMapOut (ConformalImage.mapOut (fwdHull W τ)) (R:ℂ)).re+c-W τ
  obtain ⟨hR',hFanchor,l',r',hl',hR'r',hBankInt'⟩:=Rdata
  have hU' : F' '' half⊆half\K' := slit_upper (hHull.symm ▸ hBH) hC₀.1.1.2.2.1.injOn
    hU₀ hImage (hHull.symm ▸ hTracePhys)
  have hPoint (u:ℝ) (hu:u≤T) : Ray.atPoint hWin z γ u=e.η u+z := by
    unfold Ray.atPoint
    rw [hClock u hu]
    simp [PlaneRay.absolute]
  have hCtip : F (pt (A (t-s)))=pt (e.η t+z) := by
    have hAH' := hAH ⟨hAt.1,hAt.2.le⟩
    rw [←N4_5.pt_value' (hFin _ hAH')]
    change pt (localCoord F (A (t-s)))=_
    rw [hAE _ ⟨hAt.1,hAt.2.le⟩,show s+(t-s)=t by ring,hPoint t htT.le]
  rw [hCtip] at hC'
  let h (w:ℂ):=fwdMap W τ w+(c:ℂ)
  have hhH : MapsTo h (H\fwdHull W τ) H:=fun w hw=>by
    change 0<(fwdMap W τ w+(c:ℂ)).im
    simpa using Ito.im_fwdMap_pos hW hτ.le hw ⟨hτ.le,le_rfl⟩
  have hTail' (u:ℝ) (hu:t<u) (huL:Ray.live V γ u) : pt (Ray.atPoint hWin z γ u)∈F' '' half := by
    obtain ⟨v,hv,hvE⟩:=hTail u (hst.trans hu) huL
    obtain ⟨w,hw,rfl⟩:=hv
    rw [hImage,hHull]
    refine ⟨pt w,⟨w,⟨hw,?_⟩,rfl⟩,hvE⟩
    rintro ⟨v,hv,heq⟩
    have hRead := hAE v ⟨hv.1,hv.2.trans hAt.2.le⟩
    rw [heq] at hRead
    have hTime : Ray.live V γ (s+v) := ⟨j+1,by linarith [hv.2,htT]⟩
    have heη : Ray.atPoint hWin z γ (s+v)=Ray.atPoint hWin z γ u :=
      hRead.symm.trans (congrArg value hvE)
    exact (not_le_of_gt hu) (by
      rw [←hFresh.2.1 ⟨by linarith [hv.1],hTime⟩ ⟨(hst.trans hu).le,huL⟩ heη]
      linarith [hv.2])
  have hLaunch' : Tendsto (fun u=>InverseOn F' half (pt (Ray.atPoint hWin z γ u))) (𝓝[>] t) (𝓝 (pt 0)) := by
    have hclock : Tendsto (fun u:ℝ=>u-s) (𝓝[>] t) (𝓝[>] (t-s)) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_id.sub continuous_const : Continuous (fun u:ℝ=>u-s)).tendsto t |>.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun _ hu=>show _<_ from sub_lt_sub_right (show t<_ from hu) s⟩
    have htL := OnePoint.continuous_coe.tendsto (0:ℂ) |>.comp (hTip'.comp hclock)
    refine htL.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT htT] with u hu
    have huA : u-s∈Ioc 0 (T-s):=⟨sub_pos.2 (hst.trans hu.1),sub_le_sub_right hu.2.le _⟩
    have hAlive : A (u-s)∈H\fwdHull W τ := by
      rw [hHull]
      refine ⟨hAH huA,?_⟩
      rintro ⟨v,hv,heq⟩
      have hEq:=hAi ⟨hv.1.le,hv.2.trans hAt.2.le⟩ ⟨huA.1.le,huA.2⟩ heq
      linarith [hv.2,hu.1]
    have hL : Ray.live V γ u:=⟨j+1,hu.2.le⟩
    have hη := hAE _ huA
    rw [show s+(u-s)=u by ring] at hη
    have hF'Fin : F' (pt (h (A (u-s))))≠pole :=
      fun h0=>N17_2Comp.pole_not_mem_half (h0 ▸ (hU' ⟨_,N1_1.pt_mem_half_iff.2 (hhH hAlive),rfl⟩).1)
    have hEq : F' (pt (h (A (u-s))))=pt (Ray.atPoint hWin z γ u) := by
      rw [←N4_5.pt_value' hF'Fin]
      change pt (localCoord F' (h (A (u-s))))=_
      have e1 : localCoord F (A (u-s))=localCoord F' (h (A (u-s))):=hComp hAlive
      rw [←e1,hη]
    have hInv := Classical.epsilon_spec (show ∃ v,v∈half∧F' v=pt (Ray.atPoint hWin z γ u) from
      ⟨_,N1_1.pt_mem_half_iff.2 (hhH hAlive),hEq⟩)
    exact (hC'.1.1.2.2.1.injOn hInv.1 (N1_1.pt_mem_half_iff.2 (hhH hAlive)) (hInv.2.trans hEq.symm)).symm
  obtain ⟨hFd',hFi',hExt',hgd',hgi',hgm',R₁,hR₁,G₁,hG₁,hG₁e,hG₁r,hG₁0⟩:=
    ray_reciprocal_data hEx hC hAd hc htT hT he hClock hC' hU' hBank' hRec'
      hKt hFrontT hTail' hLaunch'
  have hX' : e.X t∈Ioo 0 fullTurn := by
    have h:(Ray.atClock (around hWin z) γ t).X t∈Ioo 0 fullTurn:=hSep
    change (Ray.atClock V γ t).X t∈Ioo 0 fullTurn at h
    rw [hClockT] at h
    simpa [PlaneRay.absolute] using h
  let g':=fun w=>e.jCoord t (localCoord F' w-z)
  have hAtT := (N24_5Ray.atTip_of_generated he t).1
  obtain ⟨α',δ',θ',hα',hδ',hδa',hθ',hForm',hδL',hθL',hBanks'⟩:=
    local_terminal_launch_calibration hk hAtT hX' hFd' hExt' (g:=g')
      (fun _ _=>rfl) hgd' hgi' hgm' hR₁ hG₁ hG₁e hG₁r hG₁0
  have hExtSurv : MapsTo (fun w=>f w-z) (H\fwdHull W τ) (e.exterior t) := by
    intro w hw
    change localCoord F w-z∈e.exterior t
    rw [hComp hw]
    exact hExt' (hhH hw)
  have hFreshPoint (u:ℝ) (hu:u∈Icc s t) : y≠e.η u := by
    rcases hu.1.eq_or_lt with heq|heq
    · rw [←heq];exact hyne
    · intro h
      have huL : Ray.live V γ u:=⟨j+1,hu.2.trans htT.le⟩
      apply hFresh.2.2 u ⟨hu.1,huL⟩ heq
      rw [front_finiteTrace hEx hC hAd hs]
      rcases hy with rfl|⟨v,hv,rfl⟩
      · rw [hPoint u (hu.2.trans htT.le),←h,zero_add]
        exact Or.inl rfl
      · rw [hPoint u (hu.2.trans htT.le),←h,←hPoint v (hv.trans (hst.trans htT).le)]
        exact Or.inr ⟨v,hv,rfl⟩
  let d':=min d (min (R-l) (r-R))/2
  have hd' : 0<d':=half_pos (lt_min hd (lt_min (sub_pos.2 (hl.trans hR)) (sub_pos.2 hRr)))
  have hdd : d'≤d:=by dsimp [d'];linarith [min_le_left d (min (R-l) (r-R))]
  have hBankD (a:ℝ) (ha:(a:ℂ)∈ball (R:ℂ) d') : F (realPt a)∈K := by
    apply hBankInt
    rw [mem_ball,dist_eq_norm,←Complex.ofReal_sub,norm_real,Real.norm_eq_abs,abs_lt] at ha
    dsimp [d'] at ha
    constructor <;> linarith [ha.1,ha.2,min_le_right d (min (R-l) (r-R)),min_le_left (R-l) (r-R),min_le_right (R-l) (r-R)]
  obtain ⟨q,hq,hqE,hqJ⟩:=slit_old_anchor he hst hd' hC₀.1.2 hFin hFd
    (hD.mono_left (ball_subset_ball hdd)) hExtSurv hBankD hFy hFreshPoint
  have hFin' (w:ℂ) (hw:w∈H) : F' (pt w)≠pole :=
    fun h0=>N17_2Comp.pole_not_mem_half (h0 ▸ (hU' ⟨pt w,N1_1.pt_mem_half_iff.2 hw,rfl⟩).1)
  have hRefl := reciprocal_bank_reflections hAtS (hFd.sub_const z) hExt (l:=l) (r:=r)
    (fun u hu=>by
      obtain ⟨q,⟨v,hv,rfl⟩,heq⟩:=hBankInt u (Ioo_subset_Icc_self hu)
      exact ⟨pt v,⟨v,hv,rfl⟩,physical_bank_limit hC₀.1.2 hFin heq.symm⟩)
  have hRefl' := reciprocal_bank_reflections hAtT (hFd'.sub_const z) hExt' (l:=l') (r:=r')
    (fun u hu=>by
      obtain ⟨q,⟨v,hv,rfl⟩,heq⟩:=hBankInt' u hu
      exact ⟨pt v,⟨v,hv,rfl⟩,physical_bank_limit hC'.1.2 hFin' heq.symm⟩)
  have hLiftEq := hydro_compare_banks he hst hW hW0 hτ.le hFd hFd' hα hα' hForm hForm'
    hComp hq hR hd hD hR' hqE hqJ
    ⟨hgi,fun w hw=>(hgm hw).1,hδ,hδa,hθ,hδL,hθL,fun a ha=>hRefl a ⟨hl.trans_le ha.1,ha.2.trans_lt hRr⟩⟩
    ⟨hgi',fun w hw=>(hgm' hw).1,hδ',hδa',hθ',hδL',hθL',fun a ha=>hRefl' a ⟨hl'.trans_le ha.1,ha.2.trans_lt hR'r'⟩⟩
  obtain ⟨aR,haR,J,hJ,hJe,hJ0,hJpos,hJim,hJchain,hJreal⟩:=receiving_reflection hC₀ (hU₀.trans diff_subset) hRecBank
  obtain ⟨bR,hbR,J',hJ',hJ'e,hJ'0,hJ'pos,hJ'im,hJ'chain,hJ'real⟩:=receiving_reflection hC' (hU'.trans diff_subset) hRec'
  obtain ⟨a,_,ha⟩:=receiving_arg_inverted haR hα hJ hJpos hJim hJchain
  obtain ⟨b,_,hb⟩:=receiving_arg_inverted hbR hα' hJ' hJ'pos hJ'im hJ'chain
  have hab := slit_receiving_angle_eq hW hW0 hτ.le haR hbR ha hb hLiftEq
  obtain ⟨htA,hbA,hatA,habA⟩:=inverted_horizontal aR haR
  obtain ⟨htB,hbB,hatB,habB⟩:=inverted_horizontal bR hbR
  have hTop : Tendsto (fun u:ℝ=>α (u+Complex.I)) atTop (𝓝 (a+fullTurn)) := by
    convert (ha.comp htA).add (hatA.const_mul 2) using 1
    · funext u
      simp only [Function.comp_apply,inv_neg,inv_inv,neg_neg]
      ring
    · unfold fullTurn
      ring_nf
  have hBot : Tendsto (fun u:ℝ=>α (u+Complex.I)) atBot (𝓝 a) := by
    convert (ha.comp hbA).add (habA.const_mul 2) using 1
    · funext u
      simp only [Function.comp_apply,inv_neg,inv_inv,neg_neg]
      ring
    · simp
  have hTop' : Tendsto (fun u:ℝ=>α' (u+Complex.I)) atTop (𝓝 (a+fullTurn)) := by
    rw [hab]
    convert (hb.comp htB).add (hatB.const_mul 2) using 1
    · funext u
      simp only [Function.comp_apply,inv_neg,inv_inv,neg_neg]
      ring
    · unfold fullTurn
      ring_nf
  have hFresh' : terminalFresh z t γ :=
    ⟨ht',fresh_later hEx hC hAd hs ht' hst.le hFresh.2.1 hFresh.2.2⟩
  have hBanksActual : ∃ r>0,∀ side:Side,∀ u∈side.ray,|u|<r→
      Tendsto (fun w=>(Ray.atClock V γ t).mean (Seed.flow k 0 0) t
        (localCoord F' w-z)-chi k*α' w) (𝓝[H] (u:ℂ)) (𝓝 (side.sign*lam k)) := by
    obtain ⟨r,hr,h⟩:=hBanks'
    refine ⟨r,hr,fun side u hu hur=>(h side u hu hur).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : localCoord F' w-z∈e.exterior t:=hExt' hw
    rw [hClockT,PlaneRay.mean,PlaneRay.mean,
      if_pos (show localCoord F' w-z∈(e.absolute t).exterior t from hClipT.2.1.symm ▸ hw'),
      if_pos hw',extMean_absolute le_rfl]
  have hRead' := ray_aimed_read hz hk hχ hEx hC hAd hc hFresh' hLand
    (hTraceT.symm ▸ hU') (hTraceT.symm ▸ hBank') hRec'
    (hFinishT.symm ▸ hC') hα' hTail' hLaunch' hBanksActual
  have heq := tendsto_nhds_unique hTop' hRead'.1
  rw [←heq]
  exact ⟨hTop,by simpa using hBot⟩

end IGBlueprint.Lib.N25_6
