import IGBlueprint.Lib.N4_1ProtectedHullData
import IGBlueprint.Lib.N4_1CanonicalForceBounds
import IGBlueprint.Lib.N4_1ActualDriverData
import IGBlueprint.Lib.N4_1IntervalClearance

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
