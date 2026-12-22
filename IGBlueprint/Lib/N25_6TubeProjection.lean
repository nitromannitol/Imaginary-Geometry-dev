import IGBlueprint.Lib.N25_6Generic24_1Proj
import IGBlueprint.Lib.N25_6Generic24_1
import IGBlueprint.Lib.N25_6PostCapAnchor
import IGBlueprint.Lib.N24_1SurvivorCond
import IGBlueprint.Lib.N25_6DiffExtLogs

/-! Arbitrary buffered cap projection, using the shared whole-domain
energy approximation and conditional-character arguments. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Bornology
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N24_1 InteractingSLE QuantumZipper ConformalImage

theorem tube_projection_data {o : Opening} {N : Nest} (hu : o.usable N)
    (q b : ℝ) {L : ℂ→ℂ} {χ : ℂ→ℝ}
    (hLc : ContinuousOn L (closure (points N.outer.inside)))
    (hLd : DifferentiableOn ℂ L (points N.outer.inside))
    (hLe : ∀ z∈closure (points N.outer.inside),Complex.exp (L z)=I*(z-o.z))
    (hLreal : ∀ x∈N.outer.flat,L x=Complex.log (I*((x:ℂ)-o.z)))
    (hχ : smooth χ) (hχK : HasCompactSupport χ)
    (hPlateau : ∃ ε>0,EqOn χ 1 (thickening ε (closure (points N.middle.inside))))
    (hSupp : tsupport χ∩H⊆points N.outer.inside)
    (hLoc : LocallyIntegrableOn (fun z=>χ z*tubeTargetDiff (o.a.strength q) b o.z L z) H)
    {W : ℝ→ℝ} (hW : Continuous W) (hW0 : W 0=0) {s : ℝ} (hs : 0≤ s)
    (hInner : fwdHull W s⊆closure (points N.inner.inside))
    {R : ℝ} (hR : 0<R) (hRbound : fwdHull W s⊆closedBall (0:ℂ) R) :
    let E := fwdHull W s
    let D_s := H\E
    let k := fun z=>fwdMap W s z+W s
    let S := fun z=>χ z*tubeTargetDiff (o.a.strength q) b o.z L z
    ∃ d : ℂ→ℝ,∃ T : ℝ,
      R<T ∧ Harmonic D_s d ∧
      (∀ z∈D_s,T<‖z‖→z.im<o.z.im→(k z).im<(k o.z).im→
        d z=targetDiff (o.a.strength q) b (k o.z) (k z)-targetDiff (o.a.strength q) b o.z z) ∧
      ∀ (ψ : HTest),tsupport (ψ : ℂ→ℝ)⊆D_s→∀ η : ℕ→HTest,
        (∀ n,tsupport (η n : ℂ→ℝ)⊆D_s)→
        Tendsto (fun n=>greenCov D_s (ψ-dirTest (η n)) (ψ-dirTest (η n))) atTop (𝓝 0)→
        Tendsto (fun n=>energy H (η n)) atTop (𝓝 (greenCov D_s ψ ψ)) ∧
        Tendsto (fun n=>∫ z,S z*dirTest (η n) z) atTop (𝓝 (∫ z,(S z+d z)*ψ z)) := by
  intro E D_s k S
  let a := o.z
  let u := o.a.strength q
  let F (w : ℂ) := fwdMapInv W s (w-W s)
  let G := reflectMapOut k
  let K := closure (points N.inner.inside)
  let Kmid := closure (points N.middle.inside)
  let C := points N.outer.inside
  have hN := hu.2.1
  have hE : IsHPHull E := isHPHull_fwdHull hW hs
  have hk : IsMapOut E k := isMapOut_fwdMap hW hW0 hs
  have hKmid : K⊆Kmid := closure_mono (N4_1.points_subset_of_onSphere hN.2.2.2.1.2.2.1)
  have hKC : Kmid⊆closure C := closure_mono (N4_1.middle_subset_outer hN)
  have ha : a∈D_s := ⟨show 0<o.z.im by linarith [hu.1.2.1,hu.1.2.2.1],fun he=>hu.2.2 (hKC (hKmid (hInner he)))⟩
  have ha' : 0<(k a).im := hk.1.2.mapsTo ha
  have hFD : MapsTo F H D_s := fun w hw=>by
    have hsub : w-(W s:ℂ)∈H := by change 0<(w-(W s:ℂ)).im;simpa [sub_im] using show 0<w.im from hw
    exact ⟨QuantumZipper.RS.fwdMapInv_mem_H hW hW0 hs hsub,
      (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hW hW0 hs hsub).2⟩
  have hkF : ∀ w∈H,k (F w)=w := by
    intro w hw
    have hsub : w-(W s:ℂ)∈H := by change 0<(w-(W s:ℂ)).im;simpa [sub_im] using show 0<w.im from hw
    dsimp [k,F];rw [QuantumZipper.RS.fwdMap_fwdMapInv hW hW0 hs hsub];ring
  have hFk : ∀ z∈D_s,F (k z)=z := by
    intro z hz
    dsimp [F,k];rw [add_sub_cancel_right];exact QuantumZipper.RS.fwdMapInv_fwdMap hW hW0 hs hz
  have hF : ContinuousOn F H := by
    intro w hw
    have hsub : w-(W s:ℂ)∈H := by change 0<(w-(W s:ℂ)).im;simpa [sub_im] using show 0<w.im from hw
    have h1 : ContinuousAt (fwdMapInv W s) (w-(W s:ℂ)) :=
      ((QuantumZipper.RS.differentiableOn_fwdMapInv hW hW0 hs _ hsub).differentiableAt
        (isOpen_H.mem_nhds hsub)).continuousAt
    exact (ContinuousAt.comp (g:=fwdMapInv W s) (f:=fun y : ℂ=>y-(W s:ℂ)) (x:=w) h1
      (continuous_id.sub continuous_const).continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩ := exists_norm_fwdMapInv_sub_le hW hW0 hs
  have hMove : ∀ w∈H,‖F w-w‖≤M+|W s| := by
    intro w hw
    have hsub : w-(W s:ℂ)∈H := by change 0<(w-(W s:ℂ)).im;simpa [sub_im] using show 0<w.im from hw
    calc
      ‖F w-w‖ = ‖(F w-(w-(W s:ℂ)))+(-(W s:ℂ))‖ := by congr 1;ring
      _ ≤ ‖F w-(w-(W s:ℂ))‖+‖-(W s:ℂ)‖ := norm_add_le _ _
      _ ≤ M+|W s| := by rw [norm_neg,Complex.norm_real,Real.norm_eq_abs];exact add_le_add (hM _ hsub) le_rfl
  obtain ⟨d,T₀,Cinf,L₁,L₂,hT₀,hCinf,hdH,-,hL₁d,hL₂d,hL₁e,hL₂e,hd,hL₁far,hL₂far,hRefl,hGrad⟩ :=
    exists_diffExt_with_logs u b hR hW hW0 hs hRbound ha
  have hL₂ := lower_log_of_mapOut hE hk ha hRbound hL₂d.continuousOn hL₂e hL₂far
  obtain ⟨ε₀,hε₀,hStrip⟩ := cap_exterior_strips hN.1 hN.2.2.2.1.1 hN.2.2.2.1.2.1
  let ε := min ε₀ (min (a.im/2) ((k a).im/2))
  have hε : 0<ε := lt_min hε₀ (lt_min (half_pos ha.1) (half_pos ha'))
  have hεa : ε<a.im := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ha.1)
  have hεk : ε<(k a).im := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self ha')
  have hεle : ε≤ε₀ := min_le_left _ _
  have hright : ∀ z∈E,N.middle.r<z.re→ε≤z.im :=
    fun z hz h=>hεle.trans (hStrip z (hInner hz) (Or.inr h))
  have hleft : ∀ z∈E,z.re<N.middle.l→ε≤z.im :=
    fun z hz h=>hεle.trans (hStrip z (hInner hz) (Or.inl h))
  have hL₁right := right_low_strip hE hk ha hε hright hL₁d.continuousOn hL₁e hL₁far hεa hεk
  have hL₁left := left_low_strip hE hk ha hε hleft hL₁d.continuousOn hL₁e hL₁far hεa hεk
  obtain ⟨U,hUo,hUc,hUb,hUH,hUJ,hFace,haU,P,hPc,hPd,hPe,hPr,hPost⟩ :=
    actual_post_cap hN.2.1 hN.2.2.1 hN.2.2.2.2 hW hW0 hs (hInner.trans hKmid) ha.1 hu.2.2
  let x := N.outer.r
  have hx : x∈N.outer.flat := right_mem_Icc.2 (hN.2.2.1.1.le.trans hN.2.2.1.2.1.le)
  have hxC := N4_1.cap_real_mem_closure hN.2.2.1 hx
  have hxK : (x:ℂ)∉K := by
    intro hm
    have hflat := N4_1.cap_real_mem_flat_of_closure hN.1 hm
    exact (not_le_of_gt (hN.2.2.2.1.2.1.trans hN.2.2.2.2.2.1)) hflat.2
  obtain ⟨r,hr,hrK⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hxK
  have hProtect : Disjoint (ball (x:ℂ) r) E :=
    Set.disjoint_left.2 fun _ hz hm=>hrK hz (hInner hm)
  have hGx : (G x).im=0 :=
    (N4_1.reflectMapOut_protected hE hk hr hProtect).2.2.2.2 _ (mem_ball_self (half_pos hr)) (by simp)
  have hPx : P (G x)=Complex.log (I*(G x-k a)) := by
    have he : G x=((G x).re:ℂ) := Complex.ext rfl (by simpa using hGx)
    change G x∈frontier U at hPost
    rw [he] at hPost ⊢
    exact hPr _ hPost
  obtain ⟨z₀,hz₀,hAnchor⟩ := post_cap_anchor hE hk hFk (N4_1.inside_le_hWin hN.2.2.1) hFace ha
    hPc hPe hLc hLe hxC hN.2.2.2.2.2.1 hε hr hProtect
    (fun z hz=>⟨hz.2.1,fun he=>(not_le_of_gt hz.2.2) (hright z he hz.1)⟩)
    hL₁right hPost hPx (hLreal x hx)
  have hL₁cap := post_cap_log_difference hE hk hF hFD hFk hkF hUc hUH hFace ha hu.2.2
    hL₁d.continuousOn hL₁e hPc hPe hLc hLe hz₀ hAnchor
  have hkU : MapsTo k (C∩D_s) U := fun z hz=>
    (hFace (k z) (hk.1.2.mapsTo hz.2)).1 (show F (k z)∈C by rw [hFk z hz.2];exact hz.1)
  have hCancel := target_diff_on_residual_cap ha.1 hu.2.2 ha' haU hkU
    (N4_1.inside_le_hWin hN.2.2.1) hUH hL₁cap hL₂ hPe hLe hd
  obtain ⟨v,hv,hOne⟩ := hPlateau
  obtain ⟨v',hv',hCap,-,-⟩ := tube_buffer hu
  let O := thickening (min v v') Kmid
  have hO : IsOpen O := isOpen_thickening
  have hKO : K⊆O := hKmid.trans (self_subset_thickening (lt_min hv hv') Kmid)
  have hOneO : ∀ z∈O,χ z=1 := fun z hz=>hOne (thickening_mono (min_le_left _ _) Kmid hz)
  have hOC : O∩H⊆C := fun z hz=>hCap ⟨thickening_mono (min_le_right _ _) Kmid hz.1,hz.2⟩
  have hEx : ∀ x : ℝ,(x:ℂ)∉O→∀ᶠ z in 𝓝[D_s] (x:ℂ),
      S z+d z=(χ z-1)*targetDiff u b a z+targetDiff u b (k a) (k z) := by
    intro y hy
    have hyMid : y∉N.middle.flat := fun hm=>hy
      (self_subset_thickening (lt_min hv hv') Kmid (N4_1.cap_real_mem_closure hN.2.1 hm))
    have hySide : y<N.middle.l∨N.middle.r<y := by
      by_contra! h;exact hyMid ⟨h.1,h.2⟩
    have hLow : ∀ᶠ z in 𝓝 (y:ℂ),z.im<ε :=
      continuous_im.continuousAt (Iio_mem_nhds (by simpa using hε))
    have hBranch : ∀ᶠ z in 𝓝[D_s] (y:ℂ),
        L₁ z=Complex.log (I*(k z-k a))-Complex.log (I*(z-a)) := by
      rcases hySide with h|h
      · have hside : ∀ᶠ z in 𝓝 (y:ℂ),z.re<N.middle.l :=
          continuous_re.continuousAt (Iio_mem_nhds (by simpa using h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds hside,mem_nhdsWithin_of_mem_nhds hLow,self_mem_nhdsWithin]
          with z hs hl hd
        exact hL₁left ⟨hs,hd.1,hl⟩
      · have hside : ∀ᶠ z in 𝓝 (y:ℂ),N.middle.r<z.re :=
          continuous_re.continuousAt (Ioi_mem_nhds (by simpa using h))
        filter_upwards [mem_nhdsWithin_of_mem_nhds hside,mem_nhdsWithin_of_mem_nhds hLow,self_mem_nhdsWithin]
          with z hs hl hd
        exact hL₁right ⟨hs,hd.1,hl⟩
    have hShift := (Filter.Eventually.filter_mono (nhdsWithin_mono (y:ℂ) (show D_s⊆H from fun _ h=>h.1))
      (cutoff_target_principal_near_real hN.2.2.1 ha.1 hLc hLe hLreal hSupp u b y))
    filter_upwards [hBranch,hShift,mem_nhdsWithin_of_mem_nhds hLow,self_mem_nhdsWithin]
      with z h₁ hS hl hzD
    have hD := diffExt_principal_formula ha.1 hzD.1 (hk.1.2.mapsTo hzD)
      (hl.trans hεa) ((hk.im_le hE hzD).trans_lt (hl.trans hεk)) h₁ (hL₂ hzD) (hd z hzD)
    change χ z*tubeTargetDiff u b a L z+d z=_
    rw [hS,hD];ring
  have hIn : ∀ w₀ : ℂ,w₀.im=0→(∀ᶠ w in 𝓝[H] w₀,F w∈O)→
      ∀ᶠ w in 𝓝[H] w₀,S (F w)+d (F w)=targetDiff u b (k a) w := by
    intro w₀ hw₀ hNear
    have hUev : ∀ᶠ w in 𝓝[H] w₀,w∈U := by
      filter_upwards [hNear,self_mem_nhdsWithin] with w hw hwH
      exact (hFace w hwH).1 (hOC ⟨hw,(hFD hwH).1⟩)
    haveI : (𝓝[H] w₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1
      (by change w₀∈closure QuantumZipper.H;rw [QuantumZipper.CA.Car.closure_H_eq_Hbar];exact hw₀.ge)
    have hwU : w₀∈closure U := mem_closure_of_tendsto continuousWithinAt_id hUev
    have hwfr : w₀∈frontier U := hUo.frontier_eq.symm ▸
      ⟨hwU,fun hm=>by have h:=hUH hm;change 0<w₀.im at h;linarith⟩
    have he : w₀=(w₀.re:ℂ) := Complex.ext rfl (by simpa using hw₀)
    have hP0 : P w₀=Complex.log (I*(w₀-k a)) := by
      rw [he] at hwfr ⊢
      exact hPr _ hwfr
    have hp := eventually_nhdsWithin_iff.1 (log_eq_near_anchor hPc
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn) hPe hwU
      (re_I_mul_sub_pos (by change w₀.im<(k a).im;rw [hw₀];exact ha')) hP0)
    filter_upwards [hNear,hUev,mem_nhdsWithin_of_mem_nhds hp,self_mem_nhdsWithin] with w ho hwU hp hwH
    have hzD := hFD hwH
    have hzC := hOC ⟨ho,hzD.1⟩
    have hc := hCancel ⟨hzC,hzD⟩
    have hPw : P w=Complex.log (I*(w-k a)) := hp (subset_closure hwU)
    beta_reduce at hc
    change χ (F w)*tubeTargetDiff u b a L (F w)+d (F w)=_
    rw [hOneO _ ho,one_mul,hc,hkF w hwH,tubeTargetDiff,hPw,lowerTargetLog,targetDiff,
      Complex.log_im,Complex.log_im]
  obtain ⟨B,hB⟩ := ((show IsCompact (tsupport χ) from hχK).isBounded.union
    ((N4_1.isCompact_closure_cap hN.2.1).isBounded.thickening (δ:=min v v'))).exists_norm_le
  let T := max T₀ (|B|+1)
  have hT : 4*R<T := lt_of_lt_of_le hT₀ (le_max_left _ _)
  have hTpos : 0<T := by linarith
  let ρ (z : ℂ) := Real.smoothTransition ((9*(2*T)^2-‖z‖^2)/(5*(2*T)^2))
  have hρ : smooth ρ := by
    unfold ρ smooth
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hρOne : ∀ z∈O,ρ z=1 := by
    intro z hz
    unfold ρ
    apply Real.smoothTransition.one_of_one_le
    have hnorm : ‖z‖≤T := (hB z (Or.inr hz)).trans (by dsimp [T];linarith [le_abs_self B,le_max_right T₀ (|B|+1)])
    have hsq := pow_le_pow_left₀ (norm_nonneg z) hnorm 2
    rw [one_le_div (by positivity)]
    nlinarith
  have hZero : ∀ z,4*T≤‖z‖→S z=0 := by
    intro z hz
    have hχz : χ z=0 := by
      by_contra hne
      have h := hB z (Or.inl (subset_tsupport _ hne))
      linarith [le_max_right T₀ (|B|+1),le_abs_self B]
    simp [S,hχz]
  have hLocal := projection_local_bounds_of_collars hE hk hFD hFk hkF
    (N4_1.isCompact_closure_cap hN.1) hInner hO hKO hMove ha u b hχ hρ hρOne hEx hIn
  have hProj := IGBlueprint.Lib.N25_6.Proj.exists_proj_approx_of_local_bounds hR hW hW0 hs hRbound hT hCinf hdH
    (fun z hz=>hRefl z ((le_max_left _ _).trans_lt hz))
    (fun z hz=>hGrad z (lt_of_le_of_lt (by linarith [le_max_left T₀ (|B|+1)]) hz))
    S (cutoff_target_smooth hN.2.2.1 ha.1 hu.2.2 hLc hLd hLe hLreal hχ hSupp u b)
    hLoc hZero hLocal
  refine ⟨d,T,by linarith,hdH,?_,?_⟩
  · intro z hz hFar hzlow hklow
    exact diffExt_far_anchor ha.1 hL₁far hL₂far hd hz
      ((le_max_left _ _).trans_lt hFar) hzlow (by simpa [k] using hklow)
      (by have h : 0<(k z).im := hk.1.2.mapsTo hz;simpa [k] using h)
  · intro ψ hψ η hη hLim
    exact tendsto_shift_dirTest_of_greenCov_zero hE.isOpen diff_subset hProj hψ hη hLim

end IGBlueprint.Lib.N25_6
