import IGBlueprint.Lib.N4_1LaunchInverse
import IGBlueprint.Lib.N4_1ProtectedFilling
import IGBlueprint.Lib.N4_1ActualTargetRate
import IGBlueprint.Lib.N4_1RealEndpointFlow
import InteractingSLE.WangWu.ImgChartConstIdent
import IGBlueprint.Lib.N4_1ActualDriverData
import IGBlueprint.Lib.N4_1IntervalClearance

/-! Protected hull geometry depends only on the continuous stopped
driver and its compact containing cap, including inverse reference
records which need no probability law in the original coordinate. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

theorem launch_target_outer_hull {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x∈Ioo N.inner.r N.middle.r) :
    IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) := by
  let a := A.wall x
  have ha : 0<a := right_anchor_wall_pos hN hA hx
  let e := affHomeo a ha (-1)
  let D := localCoord A.embed '' points N.outer.inside
  have hD : D⊆H := by rintro _ ⟨z,hz,rfl⟩; exact (embed_pt hA hz).2
  have he : Sec7.targetChange a '' D=e '' (anchorMap a '' D) := by
    rw [image_image e (anchorMap a) D]
    exact EqOn.image_eq fun z hz => targetChange_eq_anchor_affine ha (Sec7.ne_ofReal_of_mem_H (hD hz) a)
  have hxmid : x∈N.middle.flat := ⟨hN.2.1.1.le.trans (hN.1.2.1.le.trans hx.1.le),hx.2.le⟩
  change IsHPHull (QuantumZipper.H \ Sec7.targetChange a '' D)
  rw [he]
  change IsHPHull (QuantumZipper.H \ affHomeo a ha (-1) '' (anchorMap a '' D))
  rw [← image_affHomeo_diff_H ha]
  exact (launch_retarget_hull hN hA (cap_real_mem_closure hN.2.1 hxmid)).image_affHomeo ha

theorem protected_launch_hull_data {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {P : Set ℂ} (hP : P⊆localCoord A.embed '' closure (points N.inner.inside)) :
    let a := A.wall x
    let l := A.wall L
    let r := A.wall R
    let E := H \ Sec7.targetChange a '' (localCoord A.embed '' points N.outer.inside)
    (a:ℂ)∉closure P ∧ (l:ℂ)∉closure P ∧ (r:ℂ)∉closure P ∧ IsHPHull E ∧
      Disjoint (closure E) (insert 0 (closure (Sec7.targetChange a '' P))) ∧
      (Sec7.targetChangeReal a l:ℂ)∉closure (Sec7.targetChange a '' P) ∧
      (Sec7.targetChangeReal a r:ℂ)∉closure (Sec7.targetChange a '' P) := by
  intro a l r E
  let C := localCoord A.embed '' closure (points N.inner.inside)
  obtain ⟨ha,hlr,hra,hC,hCH,hfill,hzero,hCU,hclear⟩ :=
    launch_initial_chart_data hN hA hx hL hLi hRi hRx
  have hPcl : closure P⊆C := closure_minimal hP hC.isClosed
  have hna : (a:ℂ)∉C := fun h => (hCU h).1 rfl
  have hnl : (l:ℂ)∉C := by
    intro h
    exact (lt_irrefl l) (show l<l from (hCU h).2.2.resolve_left (by simp) |>.1)
  have hnr : (r:ℂ)∉C := by
    intro h
    exact (lt_irrefl r) (show r<r from (hCU h).2.2.resolve_left (by simp) |>.2)
  have hm : ContinuousOn (Sec7.targetChange a) C := fun z hz =>
    (targetChange_differentiableAt (hCU hz).1).continuousAt.continuousWithinAt
  have hMC : IsCompact (Sec7.targetChange a '' C) := hC.image_of_continuousOn hm
  have hCl : closure (Sec7.targetChange a '' P)⊆Sec7.targetChange a '' C :=
    closure_minimal (image_mono hP) hMC.isClosed
  have hdis : Disjoint (closure E) (insert 0 (closure (Sec7.targetChange a '' P))) := by
    apply disjoint_left.2
    intro z hz hzP
    have hmem : z∈Sec7.targetChange a '' C := by
      rcases hzP with h|h
      · exact ⟨0,hzero,by simp [Sec7.targetChange,h]⟩
      · exact hCl h
    obtain ⟨w,hw,rfl⟩ := hmem
    exact (hCU hw).2.1 hz
  have he (p : ℝ) (hp : (p:ℂ)∉C) (hpa : p<a) :
      (Sec7.targetChangeReal a p:ℂ)∉closure (Sec7.targetChange a '' P) := by
    intro h
    obtain ⟨w,hw,he⟩ := hCl h
    rw [← Sec7.targetChange_ofReal] at he
    have h' := congrArg (Sec7.targetChangeInv a) he
    rw [Sec7.targetChangeInv_targetChange ha.ne' (hCU hw).1,Sec7.targetChangeInv_targetChange ha.ne'
      (Complex.ofReal_injective.ne hpa.ne)] at h'
    exact hp (h' ▸ hw)
  exact ⟨fun h => hna (hPcl h),fun h => hnl (hPcl h),fun h => hnr (hPcl h),
    launch_target_outer_hull hN hA hx,hdis,he l hnl (hlr.trans_lt hra),he r hnr hra⟩

/-- Passive retargeting through a finite protected hull, using the
same pull-data construction as a first-edge launch. -/
theorem passive_target_rate_of_hull {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {a : ℝ} (ha : 0<a) {T : ℝ≥0} (hT : 0<T)
    (hclear : (a:ℂ)∉closure (fwdHull W T)) :
    ∃ (S : ℝ≥0) (vk : ℝ≥0 → ℝ) (V : ℝ → ℝ), T<S ∧
      Zhan.Retarget.PullData (fun t => W t) vk a (S:ℝ≥0∞) ∧ Continuous V ∧ V 0=0 ∧
      (∀ r∈Icc 0 (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T),
        V r=Zhan.Retarget.newDrv a (fun t => W t) vk r.toNNReal) ∧
      fwdHull V (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T)=
        Sec7.targetChange a '' fwdHull W T := by
  obtain ⟨S,hTS,vk,hP⟩ := exists_passive_pullData_beyond hW hW0 ha hT hclear
  obtain ⟨R,hTR,hRS⟩ := exists_between hTS
  have hRS' : (R : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hRS
  have hTS' : (T : ℝ≥0∞) < (S : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hTS
  obtain ⟨U,V,hUc,hVc,hU0,hV0,hUeq,hVeq,-⟩ := hP.local_hull hRS'
  have hRate := (hP.sep.isSep_of_lt hRS').isRate ha
  have htR : (T : ℝ) < R := by exact_mod_cast hTR
  have hclock : Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T <
      Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) R :=
    hRate.clk_lt ⟨T.coe_nonneg,htR.le⟩ ⟨R.coe_nonneg,le_rfl⟩ htR
  have hreal : fwdHull (fun s : ℝ => W s.toNNReal) T=fwdHull W T :=
    InteractingSLE.fwdHull_eq_of_eqOn T.coe_nonneg htR fun r hr => by rw [Real.coe_toNNReal _ hr.1]
  have hret := hP.fwdHull_newDrv_eq hTS'
  have heq : fwdHull V (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T)=
      fwdHull (fun r : ℝ => Zhan.Retarget.newDrv a (fun t => W t) vk r.toNNReal)
        (Zhan.Retarget.clk (Zhan.Retarget.rate a (fun t => W t) vk) T) :=
    InteractingSLE.fwdHull_eq_of_eqOn (hRate.clk_nonneg ⟨T.coe_nonneg,htR.le⟩) hclock hVeq
  exact ⟨S,vk,V,hTS,hP,hVc,hV0,fun r hr => hVeq _ ⟨hr.1,hr.2.trans hclock.le⟩,
    heq.trans (hret.trans (congrArg (fun K => Sec7.targetChange a '' K) hreal))⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.protected_launch_hull_data

/-! Geometric force reads stay between surviving buffer endpoints, and
all omitted labels stay separated from the driver. These bounds hold
for an arbitrary continuous generated driver as well as for SLE. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
open InteractingSLE QuantumZipper ConformalImage
namespace IGBlueprint.Lib.N4_1
open InteractingSLE.MartChar.RealFlow

theorem canonical_force_bounds {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0)
    {T l r : ℝ} (hT : 0≤T) (hl : l<0) (hr : 0<r)
    {uL uR : ℝ → ℂ} (hL : IsForwardSol W (l:ℂ) T uL)
    (hR : IsForwardSol W (r:ℂ) T uR) :
    let gL := fun t => (gmap W t l).re
    let gR := fun t => (gmap W t r).re
    (∀ t∈Icc 0 T, W t∈Ioo (gL t) (gR t)) ∧
    (∀ p∈Icc l 0, ∀ t∈Icc 0 T, -rightImg (fun s => -W s) (-p) t∈Icc (gL t) (W t)) ∧
    (∀ p∈Icc 0 r, ∀ t∈Icc 0 T, rightImg W p t∈Icc (W t) (gR t)) ∧
    (∃ δ>0, ∀ t∈Icc 0 T,
      (∀ p≤l, δ≤W t+rightImg (fun s => -W s) (-p) t) ∧
      ∀ p≥r, δ≤rightImg W p t-W t) := by
  intro gL gR
  have hL' : ∀ t∈Icc 0 T, -rightImg (fun s => -W s) (-l) t=gL t := by
    intro t ht
    have he := WangWu.neg_rightImg_neg_sub_eq_re_fwdMap hW hW0 ht.1 hl (isForwardSol_restrict hL ht.1 ht.2)
    change _=(fwdMap W t l+W t).re
    rw [add_re,ofReal_re]
    linarith
  have hR' : ∀ t∈Icc 0 T, rightImg W r t=gR t := by
    intro t ht
    have he := WangWu.rightImg_sub_eq_re_fwdMap hW hW0 ht.1 hr (isForwardSol_restrict hR ht.1 ht.2)
    change _=(fwdMap W t r+W t).re
    rw [add_re,ofReal_re]
    linarith
  have hgap : ∀ t∈Icc 0 T, W t∈Ioo (gL t) (gR t) := by
    intro t ht
    have hl0 : l<W 0 := hl.trans_eq hW0.symm
    have hr0 : W 0<r := hW0.trans_lt hr
    have hl' := QuantumZipper.re_neg_isForwardSol_real hW hT hL hl0 t ht
    have hr' := QuantumZipper.re_pos_isForwardSol_real hW hT hR hr0 t ht
    change (fwdMap W t l+W t).re<W t ∧ W t<(fwdMap W t r+W t).re
    rw [fwdMap_eq_of_isForwardSol hW hL ht,fwdMap_eq_of_isForwardSol hW hR ht]
    simp only [add_re,ofReal_re]
    exact ⟨by linarith,by linarith⟩
  have hLc := (real_endpoint_flow hW hT hL).1
  have hRc := (real_endpoint_flow hW hT hR).1
  obtain ⟨u,hu,humin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) (hW.continuousOn.sub hLc)
  obtain ⟨v,hv,hvmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT) (hRc.sub hW.continuousOn)
  let δ := min (W u-gL u) (gR v-W v)
  refine ⟨hgap,?_,?_,δ,lt_min (sub_pos.2 (hgap u hu).1) (sub_pos.2 (hgap v hv).2),?_⟩
  · intro p hp t ht
    rw [← hL' t ht]
    exact ⟨neg_le_neg (rightImg_mono_index hW.neg ht.1 (neg_le_neg hp.1)),
      by
        have h := le_rightImg hW.neg (-p) ht.1
        change -W t≤rightImg (fun s => -W s) (-p) t at h
        linarith⟩
  · intro p hp t ht
    rw [← hR' t ht]
    exact ⟨le_rightImg hW p ht.1,rightImg_mono_index hW ht.1 hp.2⟩
  · intro t ht
    refine ⟨fun p hp => ?_,fun p hp => ?_⟩
    · have h := rightImg_mono_index hW.neg ht.1 (neg_le_neg hp)
      change rightImg (fun s => -W s) (-l) t≤rightImg (fun s => -W s) (-p) t at h
      have h' := hL' t ht
      have hm : W u-gL u≤W t-gL t := humin ht
      exact (min_le_left _ _).trans (hm.trans (by linarith))
    · have h := rightImg_mono_index hW ht.1 hp
      have h' := hR' t ht
      have hm : gR v-W v≤gR t-W t := hvmin ht
      exact (min_le_right _ _).trans (hm.trans (by linarith))

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.canonical_force_bounds

/-! A finite protected stopped driver admits the actual retargeted
and obstacle-removal geometry for both forward and inverse records. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage Zhan.Retarget
namespace IGBlueprint.Lib.N4_1

structure ProtectedChartGeometry (W : ℝ → ℝ) (T : ℝ≥0) (a l r : ℝ)
    (K : Set ℂ) (φ : ℂ → ℂ) where
  S : ℝ≥0
  vk : ℝ≥0 → ℝ
  V : ℝ → ℝ
  U : ℝ → ℝ
  s : ℝ → ℝ
  uL : ℝ → ℂ
  uR : ℝ → ℂ
  uA : ℝ → ℂ
  vL : ℝ → ℂ
  vR : ℝ → ℂ
  δ : ℝ
  hTS : T<S
  pull : PullData (fun t => W t) vk a (S:ℝ≥0∞)
  Vcont : Continuous V
  Vzero : V 0=0
  Ucont : Continuous U
  Veq : ∀ t∈Icc 0 (clk (rate a (fun t => W t) vk) T),
    V t=newDrv a (fun t => W t) vk t.toNNReal
  Vhull : fwdHull V (clk (rate a (fun t => W t) vk) T)=Sec7.targetChange a '' fwdHull W T
  disjoint : Disjoint (closure K) (closure (fwdHull V (clk (rate a (fun t => W t) vk) T)))
  leftFlow : IsForwardSol W (l:ℂ) T uL
  rightFlow : IsForwardSol W (r:ℂ) T uR
  anchorFlow : IsForwardSol W (a:ℂ) T uA
  targetLeft : IsForwardSol V (Sec7.targetChangeReal a l:ℂ) (clk (rate a (fun t => W t) vk) T) vL
  targetRight : IsForwardSol V (Sec7.targetChangeReal a r:ℂ) (clk (rate a (fun t => W t) vk) T) vR
  scont : ContinuousOn s (Icc 0 (clk (rate a (fun t => W t) vk) T))
  szero : s 0=0
  smono : StrictMonoOn s (Icc 0 (clk (rate a (fun t => W t) vk) T))
  imageHull : ∀ t∈Icc 0 (clk (rate a (fun t => W t) vk) T), fwdHull U (s t)=φ '' fwdHull V t
  conjugation : ∀ t∈Icc 0 (clk (rate a (fun t => W t) vk) T), ∀ z∈H\(K∪fwdHull V t),
    gmap U (s t) (φ z)=mapOut (obstacle V K t) (gmap V t z)
  obstacleHull : ∀ t∈Icc 0 (clk (rate a (fun t => W t) vk) T), IsHPHull (obstacle V K t)
  δpos : 0<δ
  clearance : ∀ t∈Icc 0 (clk (rate a (fun t => W t) vk) T),
    ∀ y∈Icc (fwdMap V t (Sec7.targetChangeReal a l)).re (fwdMap V t (Sec7.targetChangeReal a r)).re,
    ∀ z∈closure (fwdMap V t '' K), δ≤‖z-(y:ℂ)‖
  driver : ∀ t∈Icc 0 (T:ℝ),
    let C := clk (rate a (fun t => W t) vk)
    let F := reflectMapOut (mapOut (obstacle V K (C t))) ∘ mobC a (fun t => W t) vk t
    F (W t:ℂ)=(U (s (C t)):ℂ) ∧ 0<(deriv F (W t)).re ∧
      deriv F (W t)=((deriv F (W t)).re:ℂ)
  clock : ∀ t∈Ioo 0 (T:ℝ),
    let C := clk (rate a (fun t => W t) vk)
    let F := reflectMapOut (mapOut (obstacle V K (C t))) ∘ mobC a (fun t => W t) vk t
    HasDerivAt (s ∘ C) ((deriv F (W t)).re^2) t

set_option maxHeartbeats 500000 in
theorem exists_protected_chart_geometry {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0=0) {T : ℝ≥0} (hT : 0<T)
    (hP : fwdHull W T⊆localCoord A.embed '' closure (points N.inner.inside))
    {φ : ℂ → ℂ}
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) :
    Nonempty (ProtectedChartGeometry W T (A.wall x) (A.wall L) (A.wall R)
      (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ) := by
  let a := A.wall x
  let l := A.wall L
  let r := A.wall R
  let K := H \ Sec7.targetChange a '' (localCoord A.embed '' points N.outer.inside)
  obtain ⟨ha,hlr,hra,_,_,_,_,_,hclear⟩ := launch_initial_chart_data hN hA hx hL hLi hRi hRx
  obtain ⟨hna,hnl,hnr,hK,hd0,hnl',hnr'⟩ := protected_launch_hull_data hN hA hx hL hLi hRi hRx hP
  obtain ⟨S,vk,V,hTS,hpull,hVc,hV0,hVeq,hVhull⟩ := passive_target_rate_of_hull hW hW0 ha hT hna
  let C := clk (rate a (fun t => W t) vk)
  have hRate := (hpull.sep.isSep_of_lt (ENNReal.coe_lt_coe.2 hTS)).isRate ha
  have hCT : 0≤C T := hRate.clk_nonneg ⟨T.coe_nonneg,le_rfl⟩
  have hd : Disjoint (closure K) (insert (V 0:ℂ) (closure (fwdHull V (C T)))) := by
    rw [hV0,ofReal_zero,show C T=clk (rate a (fun t => W t) vk) T from rfl,hVhull]
    exact hd0
  obtain ⟨s,U,hUc,hs0,hsm,hsc,himage⟩ := ConformalImageFull.exists_loewner_image_rate hVc hCT hK hφ hd
  have hE : ∀ t∈Icc 0 (C T), IsHPHull (obstacle V K t) := by
    intro t ht
    have h := (ConformalImageFull.gmap_isMapOut hVc hV0 ht.1).isHPHull_image_of_disjoint_closure
      (isHPHull_fwdHull hVc ht.1) hK
      ((hd.mono_right (subset_insert _ _)).symm.mono_left (closure_mono ((QuantumZipper.fwdHull_mono (W := V)).1 ht.2)))
    exact h
  have heq := fun t ht => ((himage t ht).2.2 _ (isMapOut_mapOut (hE t ht))).1
  have hlim := fun t ht => ((himage t ht).2.2 _ (isMapOut_mapOut (hE t ht))).2.1
  have hrate := fun t ht δ hδ R hRd hRe =>
    (((himage t ht).2.2 _ (isMapOut_mapOut (hE t ht))).2.2.2 δ hδ R hRd hRe).2.2
  have hl' : l<0 := by
    have h := (target_wall_interval_clear hN hA hx hL hLi hRi hRx).1
    have hl0 : l<a := hlr.trans_lt hra
    have hsgn : (0:ℝ)≤l → 0≤Sec7.targetChangeReal a l := fun h => Sec7.targetChangeReal_nonneg h hl0
    exact lt_of_not_ge fun hh => (not_le_of_gt h) (hsgn hh)
  have hr' : 0<r := by
    have h := (target_wall_interval_clear hN hA hx hL hLi hRi hRx).2.1
    by_contra! hn
    change 0<r/(a-r) at h
    exact h.not_ge (div_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.2 hra.le))
  have halive (w : ℝ → ℝ) (hw : Continuous w) {p t : ℝ} (ht : 0≤t)
      (hp : p≠w 0) (hcl : (p:ℂ)∉closure (fwdHull w t)) : ∃ u, IsForwardSol w (p:ℂ) t u := by
    obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hcl
    exact ZhanGT4.exists_isForwardSol_of_disjoint_ball_gen hw hp ht hδ
      (disjoint_left.2 fun z hz h => hball hz (subset_closure h))
  obtain ⟨uL,huL⟩ := halive W hW T.coe_nonneg (by rw [hW0]; exact hl'.ne) hnl
  obtain ⟨uR,huR⟩ := halive W hW T.coe_nonneg (by rw [hW0]; exact hr'.ne') hnr
  obtain ⟨uA,huA⟩ := halive W hW T.coe_nonneg (by rw [hW0]; exact ha.ne') hna
  obtain ⟨hlp,hrp,hKreal⟩ := target_wall_interval_clear hN hA hx hL hLi hRi hRx
  rw [←hVhull] at hnl' hnr'
  obtain ⟨vL,hvL⟩ := halive V hVc hCT (by rw [hV0]; exact hlp.ne) hnl'
  obtain ⟨vR,hvR⟩ := halive V hVc hCT (by rw [hV0]; exact hrp.ne') hnr'
  have hKc : IsCompact (closure K) := hK.2.1.isCompact_closure
  have hKH : closure K⊆Hbar := closure_minimal (fun z hz => QuantumZipper.H_subset_Hbar (hK.1 hz)) QuantumZipper.isClosed_Hbar
  have hKr : ∀ y : ℝ, (y:ℂ)∈closure K → y<Sec7.targetChangeReal a l ∨ Sec7.targetChangeReal a r<y := by
    intro y hy
    by_contra! hn
    exact hKreal y ⟨hn.1,hn.2⟩ hy
  have hδ : ∃ δ>0, ∀ t∈Icc 0 (C T), ∀ y∈Icc
      (fwdMap V t (Sec7.targetChangeReal a l)).re (fwdMap V t (Sec7.targetChangeReal a r)).re,
      ∀ z∈closure (fwdMap V t '' K), δ≤‖z-(y:ℂ)‖ := by
    by_cases hne : (closure K).Nonempty
    · obtain ⟨δ,hδ,hcl⟩ := real_interval_clearance hVc hCT hKc hKH (hd.mono_right (subset_insert _ _))
        (by rwa [hV0]) (by rwa [hV0]) ⟨vL,hvL⟩ ⟨vR,hvR⟩ hKr hne
      exact ⟨δ,hδ,fun t ht y hy z hz => hcl t ht y hy z (closure_mono (image_mono subset_closure) hz)⟩
    · have he : K=∅ := not_nonempty_iff_eq_empty.1 (fun h => hne (h.mono subset_closure))
      exact ⟨1,zero_lt_one,fun t ht y hy z hz => by rw [he,image_empty,closure_empty] at hz; exact hz.elim⟩
  obtain ⟨δ,hδ,hcl⟩ := hδ
  have hVbounds := (canonical_force_bounds hVc hV0 hCT hlp hrp hvL hvR).1
  have hdisc : ∀ t∈Icc 0 (C T), Disjoint (ball (V t:ℂ) δ) (obstacle V K t) := by
    intro t ht
    have hw := hVbounds t ht
    have hw' : (0:ℝ)∈Icc (fwdMap V t (Sec7.targetChangeReal a l)).re
        (fwdMap V t (Sec7.targetChangeReal a r)).re := by
      change (fwdMap V t (Sec7.targetChangeReal a l)).re+V t<V t ∧
        V t<(fwdMap V t (Sec7.targetChangeReal a r)).re+V t at hw
      exact ⟨by linarith [hw.1],by linarith [hw.2]⟩
    refine disjoint_left.2 ?_
    rintro _ hz ⟨z,hzK,rfl⟩
    have h := hcl t ht 0 hw' (fwdMap V t z) (subset_closure ⟨z,hzK,rfl⟩)
    change dist (fwdMap V t z+(V t:ℂ)) (V t:ℂ)<δ at hz
    rw [dist_eq_norm,add_sub_cancel_right] at hz
    exact hz.not_ge (by simpa using h)
  obtain ⟨hdr,hclk⟩ := actual_composite_driver_data hTS hpull hVeq hVhull hE hδ hdisc hlim hrate
  exact ⟨⟨S,vk,V,U,s,uL,uR,uA,vL,vR,δ,hTS,hpull,hVc,hV0,hUc,hVeq,hVhull,
    hd.mono_right (subset_insert _ _),huL,huR,huA,hvL,hvR,hsc,hs0,hsm,
    fun t ht => (himage t ht).2.1,heq,hE,hδ,hcl,hdr,hclk⟩⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_protected_chart_geometry
