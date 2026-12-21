import IGBlueprint.Lib.N28_2DiskLiftCalibration
import IGBlueprint.Lib.N28_2ReceivingReadWindow
import IGBlueprint.Lib.N28_2PhysicalRoom
import IGBlueprint.Lib.N62_4RoomPair

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric Complex
open scoped ComplexConjugate ComplexOrder NNReal ENNReal

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N62_4 N62_4ChartLaw N4_6RegularBase N4_6LaunchGeometry
open N4_6PostForward N4_6PostPhys N4_6LaunchLift N4_6ReceivingPiece N4_6ForwardCoord
open InteractingSLE SupercriticalConformalCovariance
open QuantumZipper (H Hbar fwdHull)

/-- The chart-independent common receiving graph. The one actual
Gaussian launch is chosen only after both full stopped observations
and their compact normalized future portions have been fixed. -/
theorem uniform_receiving_room {C : Cap} {A B : BankView} {v k : ℝ} {s : Side}
    (hA : A.good C v s) (hB : B.good C v s)
    {a b : Stage} (ha : a.generated) (hb : b.generated) (haW : Continuous a.W) (hbW : Continuous b.W) (ha0 : a.W 0=0) (hb0 : b.W 0=0)
    {t q : ℝ≥0} (ht0 : 0<t) (hq0 : 0<q) (ht : (t:ℝ≥0∞)<a.life) (hq : (q:ℝ≥0∞)<b.life)
    {h h' : HField} (hField : A.read C k h=B.read C k h')
    {P : ℂ→ℂ} {θ : ℂ→ℝ} {l r : ℝ} (hl : l<0) (hr : 0<r)
    (hPd : DifferentiableOn ℂ P H) (hPi : InjOn P H)
    (hPm : MapsTo P H (points C.inside)) (hθ : Lift H P θ)
    (hLA : MapsTo (localCoord A.f∘P) H (H \\ fwdHull a.toDrive.realDriver t))
    (hLB : MapsTo (localCoord B.f∘P) H (H \\ fwdHull b.toDrive.realDriver q))
    (hreg : ∀ x∈Ioo l r,RegularAt (postForward A a t∘P) x ∧
      RegularAt (postForward B b q∘P) x ∧ PhysicalAt P x ∧
      (realValue (postForward A a t∘P) x∈(a.reword A.w t).marks →
        realValue (postForward A a t∘P) x=0) ∧
      (realValue (postForward B b q∘P) x∈(b.reword B.w q).marks →
        realValue (postForward B b q∘P) x=0))
    (hA0' : Tendsto (postForward A a t∘P) (𝓝[H] 0) (𝓝 0))
    (hB0' : Tendsto (postForward B b q∘P) (𝓝[H] 0) (𝓝 0))
    {n : ℤ}
    (hturnA : Tendsto (fun z=>θ z+A.a (P z)+N37_3.logTerm a.toDrive.realDriver t (postForward A a t (P z)))
      (𝓝[H] 0) (𝓝 ((n:ℝ)*fullTurn)))
    (hturnB : Tendsto (fun z=>θ z+B.a (P z)+N37_3.logTerm b.toDrive.realDriver q (postForward B b q (P z)))
      (𝓝[H] 0) (𝓝 ((n:ℝ)*fullTurn)))
    {K : Set ℂ} (hK : IsCompact K) (hK0 : (0:ℂ)∈K) (hKH : K⊆Hbar)
    (hKbase : ∀ z∈K,z.im=0 → z.re∈Ioo l r)
    {c d : Curve} (hc : c.start=pt 0) (hd : d.start=pt 0)
    (hcH : c.trace⊆closure half) (hdH : d.trace⊆closure half)
    {u w : ℝ} (hu : u∈Ico (0:ℝ) 1) (hw : w∈Ico (0:ℝ) 1)
    (hcK : (c.part 0 u).trace⊆pt '' ((closedValue (postForward A a t∘P)) '' K))
    (hdK : (d.part 0 w).trace⊆pt '' ((closedValue (postForward B b q∘P)) '' K))
    (hWA : (a.reword A.w t).ready) (hWB : (b.reword B.w q).ready)
    (hOpen : openingWord (a.reword A.w t)=openingWord (b.reword B.w q))
    {G : ∀ i : DiskRadii,Word×Fld (diskRadiiNest i).middle.inside→Curve}
    {S : ∀ i : DiskRadii,(ℕ→ℝ)×Curve→Curve}
    {E : ∀ i : DiskRadii,(ℕ→ℝ)×HField→Fld (diskRadiiNest i).middle.inside}
    (hTestA : ∀ᵐ X∂gauss,∀ i,(a.reword A.w t,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord (a.reword A.w t),E i (X,a.active k h t))=S i (X,c))
    (hTestB : ∀ᵐ X∂gauss,∀ i,(b.reword B.w q,X)∈diskCodeValid ChartCodeGood primCode i →
      G i (openingWord (b.reword B.w q),E i (X,b.active k h' q))=S i (X,d))
    (hCode : ∀ i X (L : Launch),L.valid (diskRadiiNest i) →
      EqOn (primCode X) (localCoord L.embed) (points (diskRadiiNest i).middle.inside) →
      EqOn (fun z=>(logCode X z).im) L.arg (points (diskRadiiNest i).middle.inside) →
      (∀ z∈closure (onSphere (diskRadiiNest i).outer.inside),value z∈Hbar ∧
        Tendsto (fun u=>pt (primCode X u)) (𝓝[H] (value z)) (𝓝 (L.embed z))) →
      (∀ c,c.start=pt 0 → c.trace⊆closure half → S i (X,c)=L.segment (diskRadiiNest i) c) ∧
      ∀ h,E i (X,h)=L.localField (diskRadiiNest i) k h) :
    ∃ i : DiskRadii,∃ L M : Launch,∃ J : SphereMap,
      L.valid (diskRadiiNest i) ∧ M.valid (diskRadiiNest i) ∧
      L.segment (diskRadiiNest i) c=M.segment (diskRadiiNest i) d ∧
      ContinuousOn J (closure (onSphere (diskRadiiNest i).outer.inside)) ∧
      MapsTo J (closure (onSphere (diskRadiiNest i).outer.inside)) (closure (onSphere C.inside)) ∧
      EqOn (a.zipChart t∘L.embed) (A.f∘J) (onSphere (diskRadiiNest i).outer.inside) ∧
      EqOn (b.zipChart q∘M.embed) (B.f∘J) (onSphere (diskRadiiNest i).outer.inside) ∧
      (∀ z∈Icc 0 u,c.run z∉L.embed '' (diskRadiiNest i).inner.edge.trace) ∧
      (∀ z∈Icc 0 w,d.run z∉M.embed '' (diskRadiiNest i).inner.edge.trace) := by
  let F := postForward A a t∘P
  let G' := postForward B b q∘P
  have hPA := postForward_conformal hA haW ha0 (image_subset_iff.2 hPm)
    (by rintro _ ⟨z,hz,rfl⟩;exact hLA hz)
  have hPB := postForward_conformal hB hbW hb0 (image_subset_iff.2 hPm)
    (by rintro _ ⟨z,hz,rfl⟩;exact hLB hz)
  have hFd : DifferentiableOn ℂ F H := hPA.1.comp hPd (mapsTo_image _ _)
  have hGd : DifferentiableOn ℂ G' H := hPB.1.comp hPd (mapsTo_image _ _)
  have hFi : InjOn F H := hPA.2.1.comp hPi (mapsTo_image _ _)
  have hGi : InjOn G' H := hPB.2.1.comp hPi (mapsTo_image _ _)
  have hFm : MapsTo F H H := hPA.2.2.comp (mapsTo_image _ _)
  have hGm : MapsTo G' H H := hPB.2.2.comp (mapsTo_image _ _)
  obtain ⟨U,D,F₀,G₀,ho,hUH,hbase,hD,hDd,hD0,hDp,hDs,hFe,hGe,hF₀d,hG₀d,hF₀i,hG₀i,
    hF₀0,hG₀0,hF₀p,hG₀p,hF₀s,hG₀s⟩ :=
    two_receiving_disk_maps hl hr hFd hGd hFi hGi hFm hGm
      (fun x hx=>(hreg x hx).1) (fun x hx=>(hreg x hx).2.1) hA0' hB0'
  let L₁ := F₀∘D
  let L₂ := G₀∘D
  have hL₁d := hF₀d.comp hDd hD.1
  have hL₂d := hG₀d.comp hDd hD.1
  have hL₁i := hF₀i.comp hD.2.1 hD.1
  have hL₂i := hG₀i.comp hD.2.1 hD.1
  have hL₁0 : L₁ 0=0 := by dsimp [L₁];rw [hD0,hF₀0]
  have hL₂0 : L₂ 0=0 := by dsimp [L₂];rw [hD0,hG₀0]
  have hL₁s (z : ℂ) (hz : z∈ball (0:ℂ) 1) : L₁ (conj z)=conj (L₁ z) := by dsimp [L₁];rw [hDs z hz,hF₀s _ (hD.1 hz)]
  have hL₂s (z : ℂ) (hz : z∈ball (0:ℂ) 1) : L₂ (conj z)=conj (L₂ z) := by dsimp [L₂];rw [hDs z hz,hG₀s _ (hD.1 hz)]
  have hDH : MapsTo D (halfDisk 1) H := fun z hz=>symmetric_disk_upper hDd hD.2.1 hDp hDs ⟨hz.2,hz.1⟩
  have hL₁H : MapsTo L₁ (halfDisk 1) H := fun z hz=>(hFe (hDH hz)).symm ▸ hFm (hDH hz)
  have hL₂H : MapsTo L₂ (halfDisk 1) H := fun z hz=>(hGe (hDH hz)).symm ▸ hGm (hDH hz)
  let α := fun z=>θ z+A.a (P z)+N37_3.logTerm a.toDrive.realDriver t (F z)
  let β := fun z=>θ z+B.a (P z)+N37_3.logTerm b.toDrive.realDriver q (G' z)
  have hα := continued_lift hA haW ha0 QuantumZipper.isOpen_H hPd hθ hPm hLA
  have hβ := continued_lift hB hbW hb0 QuantumZipper.isOpen_H hPd hθ hPm hLB
  have hα' : Lift H F₀ α := ⟨hα.1,fun z hz=>by
    rw [hFe.deriv QuantumZipper.isOpen_H hz];exact hα.2 z hz⟩
  have hβ' : Lift H G₀ β := ⟨hβ.1,fun z hz=>by
    rw [hGe.deriv QuantumZipper.isOpen_H hz];exact hβ.2 z hz⟩
  obtain ⟨Ξ,hΞd,hΞexp,hΞs,hΞjets⟩ := exists_normalized_log hDd hD.2.1 hDp hDs
  obtain ⟨η,hηd,hηexp,hηjets,hηcal⟩ :=
    calibrated_disk_lift ho hUH hDd hD.2.1 hD0 hDp hDs hD.1 hΞd hΞexp hΞs hF₀d hF₀i hF₀p hF₀s hα' hturnA
  obtain ⟨η',hη'd,hη'exp,hη'jets,hη'cal⟩ :=
    calibrated_disk_lift ho hUH hDd hD.2.1 hD0 hDp hDs hD.1 hΞd hΞexp hΞs hG₀d hG₀i hG₀p hG₀s hβ' hturnB
  let V := hCap 1
  let R := P∘D
  let ω := fun z=>θ (D z)+(Ξ z).im-(n:ℝ)*fullTurn
  have hV : points V=halfDisk 1 := (N26_2.isOpen_halfDisk 1).interior_eq
  have hR := hPd.comp (hDd.mono inter_subset_right) hDH
  have hRi := hPi.comp (hD.2.1.mono inter_subset_right) hDH
  have hRm := hPm.comp hDH
  have hω : ContinuousOn ω (halfDisk 1) := ((hθ.1.comp (hDd.continuousOn.mono inter_subset_right) hDH).add
    (continuous_im.comp_continuousOn (hΞd.continuousOn.mono inter_subset_right))).sub_const _
  have hCompA : EqOn (a.unzip t∘L₁) (localCoord A.f∘R) (points V) := by
    intro z hz
    have hzH : z∈halfDisk 1 := hV ▸ hz
    change a.unzip t (F₀ (D z))=localCoord A.f (P (D z))
    rw [hFe (hDH hzH)]
    exact unzip_postForward haW ha0 (hLA (hDH hzH))
  have hCompB : EqOn (b.unzip q∘L₂) (localCoord B.f∘R) (points V) := by
    intro z hz
    have hzH : z∈halfDisk 1 := hV ▸ hz
    change b.unzip q (G₀ (D z))=localCoord B.f (P (D z))
    rw [hGe (hDH hzH)]
    exact unzip_postForward hbW hb0 (hLB (hDH hzH))
  have hArgA (z : ℂ) (hz : z∈points V) : (η z).im=ω z+A.a (R z)+N37_3.logTerm a.toDrive.realDriver t (L₁ z) := by
    have hzH : z∈halfDisk 1 := hV ▸ hz
    rw [hηcal z hzH]
    dsimp [ω,α,L₁,R,F]
    rw [hFe (hDH hzH)]
    ring
  have hArgB (z : ℂ) (hz : z∈points V) : (η' z).im=ω z+B.a (R z)+N37_3.logTerm b.toDrive.realDriver q (L₂ z) := by
    have hzH : z∈halfDisk 1 := hV ▸ hz
    rw [hη'cal z hzH]
    dsimp [ω,β,L₂,R,G']
    rw [hGe (hDH hzH)]
    ring
  have hFieldA := receiving_read_window (D:=V) (k:=k) hA haW ha0
    (hV.symm ▸ hR) (hV.symm ▸ hRi) (hV.symm ▸ hRm) (hV.symm ▸ hω)
    (hV.symm ▸ hL₁d.mono inter_subset_right) (hV.symm ▸ hL₁i.mono inter_subset_right)
    (hV.symm ▸ hL₁H) (hV.symm ▸ continuous_im.comp_continuousOn (hηd.continuousOn.mono inter_subset_right))
    hCompA hArgA h
  have hFieldB := receiving_read_window (D:=V) (k:=k) hB hbW hb0
    (hV.symm ▸ hR) (hV.symm ▸ hRi) (hV.symm ▸ hRm) (hV.symm ▸ hω)
    (hV.symm ▸ hL₂d.mono inter_subset_right) (hV.symm ▸ hL₂i.mono inter_subset_right)
    (hV.symm ▸ hL₂H) (hV.symm ▸ continuous_im.comp_continuousOn (hη'd.continuousOn.mono inter_subset_right))
    hCompB hArgB h'
  have hEqField : coordField V L₁ (fun z=>(η z).im) (chi k) (a.active k h t)=
      coordField V L₂ (fun z=>(η' z).im) (chi k) (b.active k h' q) := by
    rw [hFieldA,hFieldB,hField]
  have hKsub : K⊆U := by
    intro z hz
    rcases (show 0≤z.im from hKH hz).eq_or_lt with hzero|hpos
    · have hzR : z=(z.re:ℂ) := Complex.ext rfl (by simp [hzero.symm])
      rw [hzR]
      exact hbase.symm ▸ hKbase z hz hzero.symm
    · exact (hUH.symm ▸ hpos).1
  let I := Function.invFunOn D (ball 0 1)
  have hI := isConformalBijection_invFunOn isOpen_ball
    (show IsConformalBijection D (ball 0 1) U from ⟨hDd,hD⟩)
  have hIK : IsCompact (I '' K) := hK.image_of_continuousOn (hI.1.continuousOn.mono hKsub)
  have hIKB : I '' K⊆ball (0:ℂ) 1 :=
    fun z ⟨y,hy,he⟩=>he ▸ hI.2.1 (hKsub hy)
  obtain ⟨p,hp,hmax⟩ := hIK.exists_isMaxOn ⟨I 0,mem_image_of_mem I hK0⟩ continuous_norm.continuousOn
  let R₀ := ‖p‖
  have hR₀ : R₀<1 := mem_ball_zero_iff.mp (hIKB hp)
  have hcover : K⊆D '' closedBall 0 R₀ := by
    intro z hz
    exact ⟨I z,mem_closedBall_zero_iff.mpr (hmax (mem_image_of_mem I hz)),hD.2.2.rightInvOn_invFunOn (hKsub hz)⟩
  have hClosed {f f₀ : ℂ→ℂ} (hd : DifferentiableOn ℂ f₀ U) (he : EqOn f₀ f H)
      (z : ℂ) (hzU : z∈U) (hzH : z∈Hbar) : closedValue f z=f₀ z := by
    by_cases hz : z∈H
    · rw [closedValue,if_pos hz,he hz]
    · have hcl : z∈closure H := by rw [InteractingSLE.closure_H]; exact hzH
      haveI : (𝓝[H] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have h := (hd.continuousOn.continuousAt (ho.mem_nhds hzU)).tendsto.mono_left nhdsWithin_le_nhds
      rw [closedValue,if_neg hz]
      exact (Tendsto.limUnder_eq (h.congr' (self_mem_nhdsWithin.mono fun z hz=>(he hz))))
  have hretA : (c.part 0 u).trace⊆pt '' (L₁ '' closedBall 0 R₀) := by
    intro z hz
    obtain ⟨y,⟨x,hx,rfl⟩,rfl⟩ := hcK hz
    obtain ⟨w,hw,hwx⟩ := hcover hx
    exact ⟨L₁ w,⟨w,hw,rfl⟩,congrArg pt (by dsimp [L₁];rw [hwx,hClosed hF₀d hFe x (hKsub hx) (hKH hx)])⟩
  have hretB : (d.part 0 w).trace⊆pt '' (L₂ '' closedBall 0 R₀) := by
    intro z hz
    obtain ⟨y,⟨x,hx,rfl⟩,rfl⟩ := hdK hz
    obtain ⟨v,hv,hvx⟩ := hcover hx
    exact ⟨L₂ v,⟨v,hv,rfl⟩,congrArg pt (by dsimp [L₂];rw [hvx,hClosed hG₀d hGe x (hKsub hx) (hKH hx)])⟩
  have hRealD (z : ℝ) (hz : (z:ℂ)∈ball 0 1) : D z=((D z).re:ℂ) := by
    have h := hDs z hz
    rw [conj_ofReal] at h
    exact Complex.ext rfl (by simpa using conj_eq_iff_im.mp h.symm)
  have hRealValue {f f₀ : ℂ→ℂ} (hd : DifferentiableOn ℂ f₀ U) (he : EqOn f₀ f H)
      (x : ℝ) (hx : x∈Ioo l r) : realValue f x=(f₀ x).re := by
    have h := hClosed hd he (x:ℂ) (hbase.symm ▸ hx) (by simp [Hbar])
    rw [closedValue,if_neg (by simp [H])] at h
    exact congrArg Complex.re h
  have hSiteA (s : Side) (y : ℝ) (hy : y∈(a.reword A.w t).sites s)
      (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) (he : y=(L₁ x).re) : y=0 := by
    have hxB : (x:ℂ)∈ball 0 1 := by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt];exact hx
    have hxD := hD.1 hxB
    rw [hRealD x hxB] at hxD
    have hxI : (D x).re∈Ioo l r := hbase ▸ hxD
    have he' : y=realValue F (D x).re := by rw [hRealValue hF₀d hFe _ hxI,he];dsimp [L₁];rw [←hRealD x hxB]
    exact he'.trans ((hreg _ hxI).2.2.2.1 (he' ▸ site_mem_marks hy))
  have hSiteB (s : Side) (y : ℝ) (hy : y∈(b.reword B.w q).sites s)
      (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) (he : y=(L₂ x).re) : y=0 := by
    have hxB : (x:ℂ)∈ball 0 1 := by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_lt];exact hx
    have hxD := hD.1 hxB
    rw [hRealD x hxB] at hxD
    have hxI : (D x).re∈Ioo l r := hbase ▸ hxD
    have he' : y=realValue G' (D x).re := by rw [hRealValue hG₀d hGe _ hxI,he];dsimp [L₂];rw [←hRealD x hxB]
    exact he'.trans ((hreg _ hxI).2.2.2.2 (he' ▸ site_mem_marks hy))
  obtain ⟨i,X,L,M,hL,hM,hSeg,hLE,hME,havoidA,havoidB,hGood,hX⟩ :=
    actual_room_pair hWA hWB hc hd hcH hdH hOpen hTestA hTestB hCode
      hL₁d hL₂d hL₁i hL₂i hL₁0 hL₂0 hL₁s hL₂s hL₁H hL₂H
      hηd hη'd hηexp hη'exp hηjets hη'jets hSiteA hSiteB hEqField
      (norm_nonneg _) hR₀ hu.2 hw.2 hretA hretB hu.1 hw.1
  let N := diskRadiiNest i
  have hN : N.valid := diskNest_valid (by exact_mod_cast i.2.1)
    (by exact_mod_cast i.2.2.1) (by exact_mod_cast i.2.2.2.1)
  let J₀ := fun z : Sph=>pt (D (primCode X (value z)))
  have hRad : 0<(i.1.2.2:ℝ) := by
    exact_mod_cast i.2.1.trans (i.2.2.1.trans i.2.2.2.1)
  have hRad1 : (i.1.2.2:ℝ)<1 := by exact_mod_cast i.2.2.2.2
  have hVal : MapsTo value (closure (onSphere N.outer.inside)) (ball 0 1∩Hbar) := by
    change MapsTo value (closure (onSphere (hCap (i.1.2.2:ℝ)))) _
    rw [N6_3Nest.onSphere_hCap,N6_3Nest.closure_semi hRad]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨mem_ball_zero_iff.mpr (hz.2.trans_lt hRad1),hz.1⟩
  have hValc : ContinuousOn value (closure (onSphere N.outer.inside)) :=
    fun z hz=>(N4_5.continuousAt_value (fun he=>hN.2.2.1.2.2.2.2.2.2.2 (he ▸ hz))).continuousWithinAt
  have hPrimc := (chart_code_geometry hX).2.1.continuousOn
  have hPrimBar : MapsTo (primCode X) (ball 0 1∩Hbar) (ball 0 1∩Hbar) := by
    intro z hz
    refine ⟨hGood.mapsTo hz.1,?_⟩
    rcases eq_or_lt_of_le (show 0≤z.im from hz.2) with he|he
    · have h := primCode_conj X z
      rw [conj_eq_iff_im.mpr he.symm] at h
      exact (conj_eq_iff_im.mp h.symm).ge
    · exact QuantumZipper.H_subset_Hbar (chart_code_upper hX ⟨he,hz.1⟩)
  have hJ₀c : ContinuousOn J₀ (closure (onSphere N.outer.inside)) :=
    OnePoint.continuous_coe.continuousOn.comp (hDd.continuousOn.comp
      (hPrimc.comp hValc (hVal.mono_right inter_subset_left))
      ((hPrimBar.comp hVal).mono_right inter_subset_left)) (mapsTo_univ _ _)
  have hJ₀m : MapsTo J₀ (closure (onSphere N.outer.inside))
      (pt '' (H∪Complex.ofReal '' Ioo l r)) := by
    intro z hz
    have hv := hPrimBar (hVal hz)
    refine ⟨D (primCode X (value z)),?_,rfl⟩
    rcases eq_or_lt_of_le (show 0≤(primCode X (value z)).im from hv.2) with he|he
    · have hvR : primCode X (value z)=((primCode X (value z)).re:ℂ) := Complex.ext rfl (by simp [he.symm])
      have hB : (((primCode X (value z)).re:ℝ):ℂ)∈ball 0 1 := hvR ▸ hv.1
      have hU := hD.1 hv.1
      rw [hvR,hRealD _ hB] at hU ⊢
      exact Or.inr (mem_image_of_mem _ (hbase ▸ hU))
    · exact Or.inl (hDH ⟨he,hv.1⟩)
  let J := fun z=>pt (closedValue P (value (J₀ z)))
  obtain ⟨hJc,hJm⟩ := physical_room_map hN hPd.continuousOn hPm
    (fun x hx=>(hreg x hx).2.2.1) hJ₀c hJ₀m
  have hZipA := zipChart_geom ha haW ha0 ht0 ht
  have hZipB := zipChart_geom hb hbW hb0 hq0 hq
  have hInterior (z : ℂ) (hz : z∈points N.outer.inside) :
      D (primCode X z)∈H := by
    have hzH : z∈H := N4_1.inside_le_hWin hN.2.2.1 hz
    have hzB := hVal (subset_closure (mem_image_of_mem pt hz))
    exact hDH ⟨chart_code_upper hX ⟨hzH,hzB.1⟩,hGood.mapsTo hzB.1⟩
  have hEqA : EqOn (a.zipChart t∘L.embed) (A.f∘J) (onSphere N.outer.inside) := by
    rintro _ ⟨z,hz,rfl⟩
    have hzH := hInterior z hz
    have hLive := hLA hzH
    have hUp := hFm hzH
    have hAp : A.f (pt (P (D (primCode X z))))=pt (localCoord A.f (P (D (primCode X z)))) :=
      (N4_5.pt_value' (fun he=>hA.2.2.2.2.1 ⟨_,subset_closure (mem_image_of_mem pt (hPm hzH)),he⟩)).symm
    change a.zipChart t (L.embed (pt z))=A.f (pt (closedValue P (D (primCode X z))))
    rw [hLE (subset_closure (mem_image_of_mem pt hz)),show L₁ (primCode X (value (pt z)))=F (D (primCode X z)) by exact hFe hzH,
      hZipA.2.2.1 _ hUp,closedValue,if_pos hzH,hAp]
    exact congrArg pt (unzip_postForward haW ha0 hLive)
  have hEqB : EqOn (b.zipChart q∘M.embed) (B.f∘J) (onSphere N.outer.inside) := by
    rintro _ ⟨z,hz,rfl⟩
    have hzH := hInterior z hz
    have hLive := hLB hzH
    have hUp := hGm hzH
    have hBp : B.f (pt (P (D (primCode X z))))=pt (localCoord B.f (P (D (primCode X z)))) :=
      (N4_5.pt_value' (fun he=>hB.2.2.2.2.1 ⟨_,subset_closure (mem_image_of_mem pt (hPm hzH)),he⟩)).symm
    change b.zipChart q (M.embed (pt z))=B.f (pt (closedValue P (D (primCode X z))))
    rw [hME (subset_closure (mem_image_of_mem pt hz)),show L₂ (primCode X (value (pt z)))=G' (D (primCode X z)) by exact hGe hzH,
      hZipB.2.2.1 _ hUp,closedValue,if_pos hzH,hBp]
    exact congrArg pt (unzip_postForward hbW hb0 hLive)
  exact ⟨i,L,M,J,hL,hM,hSeg,hJc,hJm,hEqA,hEqB,havoidA,havoidB⟩

end IGBlueprint.Lib.N28_2
