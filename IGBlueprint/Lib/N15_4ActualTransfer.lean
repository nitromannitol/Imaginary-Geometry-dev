import IGBlueprint.Lib.N15_4StrictHit
import IGBlueprint.Lib.N15_4LocalWord
import IGBlueprint.Lib.N15_4StageRead
import IGBlueprint.Lib.N15_4PositiveStop
import IGBlueprint.Lib.N15_4StoppedActive
import IGBlueprint.Lib.N15_4StoppedLanding
import IGBlueprint.Lib.N15_4AmbientRecords
import IGBlueprint.Lib.N15_4FrozenPrefix
import IGBlueprint.Lib.N15_4MergePrefix
import IGBlueprint.Lib.N15_4ConditionalPositive

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_4
open IGBlueprint InteractingSLE N5_2 N2_3KK N4_6Gen N4_6RestartGen N4_6ClosedHit N4_6PrefixStop

/-- Complete transfer on the original common field: stop the actual test at
its successful compact target, apply the fixed-chart conditional landing,
and use equal-angle agreement to carry the bound to the original line. -/
theorem actual_transfer {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k x b r R H₀ : ℝ} (hk : flowing k)
    (h41 : ∀ q,flowing q → N4_6.Launch41 q) (hr : 0<r) (hx : r<x) (hR : r<R) (hH : r<H₀)
    (hb : b∈Ioo 0 (2*lam k)) {D : Steps} (hD : D.valid) (hleg : (D.word k 0 0).legal)
    (hh : ∀ y∈Ioo (x-R) (x+R),D.value y=b-lam k)
    {H : Ω→HField} (hHfield : IsGFFWithBoundaryData P H D.value D.changes)
    {C L : Ω→Curve} (hC : BoundaryLine k D 0 0 P H C) (hL : BoundaryLine k D x 0 P H L)
    {E : Set ℝ} (he : IsCompact E) (hE : E⊆Ioo x (x+r))
    (hpos : 0<P {ω | ∃ s∈unitInterval,(L ω).run s∈realPt '' E ∧
      (L ω).run '' Icc 0 s⊆pt '' closedBall (x:ℂ) r}) :
    0<P {ω | ∃ s∈unitInterval,(C ω).run s∈realPt '' E ∧ (C ω).run '' Icc 0 s⊆pt '' {z : ℂ | z.im<H₀}} := by
  let v := D.word k x 0
  let w := D.word k 0 0
  have hw := ready_of_legal hleg
  have hv : v.ready := local_seed_ready hk.1 hD hb ⟨by linarith,by linarith⟩ hh
  obtain ⟨Fset,hFc,hFset,G,hG,hAmbient⟩ := ambient_records hk (h41 k hk) hw hC
  obtain ⟨-,ηA,ζA,hFA,hCA⟩ := hC
  obtain ⟨-,ηB,ζB,hFB,hLB⟩ := hL
  have hStrict := ae_strict_test_hit hk hb hR hD hh hHfield hFB hv hE (U := closedBall (x:ℂ) r)
  have hAreg := ae_continuousOn hFA
  have hAtrans := ae_transient hk.1 hleg.1 hFA
  have hAi := Theorem15.ae_injOn_of_isFlowLine Theorem15.aux25Statement hk.1 hk.2 hFA
  have hAtop := ae_life_top hk.1 hleg hFA
  have hAgree := ae_agree hk hD hHfield hFA hFB
  have hBcompletion := ae_flow_completion hk hv hFB
  obtain ⟨H',F,W,VL,VR,Br,hTranslate,hCoupling,hgen⟩ := hFB
  let X := flowStage W VL VR ζB ηB x
  have hS : SignedCoupling k v P F X Br H' := signed_flow hCoupling hgen
  obtain ⟨-,hCv,hgen'⟩ := hS
  let W' := fun t ω=>(X ω).W t
  let VL' := fun i t ω=>(X ω).toDrive.left v i t
  let VR' := fun j t ω=>(X ω).toDrive.right v j t
  let A := stageOfC v W' VL' VR' ζB
  have hCv' : IsOptionalHullCoupling k v.xL v.xR v.ρL v.ρR P F W' VL' VR' Br ζB H' := hCv
  have hX : IsMeasurableKilledDriving W' VL' VR' ζB := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hCv'.1
  have hread := ae_stage_read hk.1 hv.1 hCv' hgen'
  have hgood := ae_good_stageOfC hk.1 hCv'
  have hSimple : ∀ᵐ ω ∂P,(A ω).generated ∧ Continuous (A ω).W ∧ (A ω).W 0=0 ∧ N2_8.SimpleStage (A ω) := by
    filter_upwards [hread,hBcompletion] with ω hread hBcomp
    obtain ⟨hG,hη,-⟩ := hread
    have hi : InjOn (A ω).η {t : ℝ≥0 | (t:ℝ≥0∞)≤(A ω).life} := by
      intro s hs t ht he
      apply hBcomp.2.1 hs ht
      rw [show (A ω).η s=ηB ω s-x from hη s hs,show (A ω).η t=ηB ω t-x from hη t ht] at he
      exact he
    have hg := generated_of_mem hG
    exact ⟨hg,hG.1.1.1,hG.1.2.1,N2_8.simpleStage_of hg.1 hG.1.1.1 hG.1.2.1 hi⟩
  let K := realPt '' ((fun y : ℝ=>y-x) '' E)
  let U := closedBall (0:ℂ) r
  have hK : IsClosed K := ((he.image (continuous_id.sub continuous_const)).image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have h0K : pt 0∉K := by
    rintro ⟨z,⟨y,hy,hyz⟩,he⟩
    have hz : z=0 := Complex.ofReal_injective (OnePoint.coe_injective he)
    have h := (hE hy).1
    linarith
  let Etest := {ω | ∃ t : ℝ≥0,(t:ℝ≥0∞)<(A ω).life ∧ pt ((A ω).η t)∈K ∧ (A ω).track t⊆U}
  have hTest : 0<P Etest := by
    refine hpos.trans_le (measure_mono_ae ?_)
    filter_upwards [hStrict,hLB,hread] with ω hstrict hL hread hhit
    rw [hL] at hhit
    obtain ⟨t,ht,htL,⟨y,hy,hη⟩,htrack⟩ := hstrict hhit
    refine ⟨t,htL,?_,?_⟩
    · rw [hread.2.1 t htL.le]
      change pt (ηB ω t-x)∈K
      rw [hη,←Complex.ofReal_sub]
      exact ⟨y-x,⟨y,hy,rfl⟩,rfl⟩
    · rintro _ ⟨u,hu,rfl⟩
      have huL : (u:ℝ≥0∞)≤ζB ω := (ENNReal.coe_le_coe.2 hu.2).trans htL.le
      rw [hread.2.1 u huL]
      change ηB ω u-x∈U
      have h := htrack ⟨u,hu,rfl⟩
      simpa [U,mem_closedBall,dist_eq_norm] using h
  obtain ⟨n,hNpos⟩ := positive_target_stop hK h0K hSimple hTest
  let T := fun ω=>aliveHitN (closedHit K) (n:ℝ≥0) (A ω)
  let Succ := {ω | 0<T ω ∧ (T ω:ℝ≥0∞)<(A ω).life ∧ pt ((A ω).η (T ω))∈K ∧ (A ω).track (T ω)⊆U}
  have hSucc : 0<P Succ := hNpos
  have hT : IsStoppingTime (drivingFiltration P hX) fun ω=>(T ω:WithTop ℝ≥0) :=
    isStoppingTime_aliveHitN hk.1 hCv' hX (closedHit_valid hK) (n:ℝ≥0)
  have hAct := ae_stopped_active hk.1 hCv' hX hT
  have hTr : H'=fun ω=>pullAdd hWin (fun z=>z+x) (fun _=>0) (H ω) := by
    funext ω
    simpa only [zero_mul] using translate_eq_pullAdd (hTranslate ω)
  rw [hTr] at hAct
  have hFrozen := ae_frozen_prefix hCv' hgen' hX hT
  have hAmbQ := CondKernelAe.ae_ae_condExpKernel (m:=hT.measurableSpace) hAmbient
  have hMergeQ := CondKernelAe.ae_ae_condExpKernel (m:=hT.measurableSpace)
    (hAreg.and (hAtrans.and (hAi.and (hAtop.and (hAgree.and hCA)))))
  let Event := {ω | ∃ s∈unitInterval,(C ω).run s∈realPt '' E ∧ (C ω).run '' Icc 0 s⊆pt '' {z : ℂ | z.im<H₀}}
  apply positive_from_stopped (m:=hT.measurableSpace) (A:=Succ) hSucc
  filter_upwards [hSimple,hread,hgood,hAct,hFrozen,hAmbQ,hMergeQ] with ω₀ hs hgRead hgd hAct hFreeze hAmb hMerge hsucc
  obtain ⟨hT0,hTL,hTip,hTrack⟩ := hsucc
  let Q := condExpKernel P hT.measurableSpace ω₀
  let a := A ω₀
  let τ := T ω₀
  haveI : IsProbabilityMeasure Q := inferInstance
  obtain ⟨z,⟨y,hy,he⟩,hz⟩ := hTip
  have hy' := hE hy
  have hz0 : 0<z := by rw [←he]; linarith [hy'.1]
  have hη : a.η τ=(z:ℂ) := (OnePoint.coe_injective hz).symm
  let j : Fin v.left.length := ⟨0,by rw [word_left_length]; unfold flowLineNL; omega⟩
  have hj : v.xL j=0 := by rw [word_xL]; rfl
  have hj₀ (i : Fin v.left.length) : j ≤ i := Nat.zero_le _
  have hLocal := stopped_landing hk hr hx hH h41 hD hw hs.1 hs.2.1 hgd.2.1 hs.2.2.2.1 hj hj₀ hT0 hTL hz0 hη hTrack
    hFc hFset G hG (hAct hTL) hAmb
  refine hLocal.trans_le (measure_mono_ae ?_)
  filter_upwards [hFreeze hTL,hMerge] with ω hfreeze hm hcontact
  obtain ⟨hTω,hTωL,hprefix⟩ := hfreeze
  obtain ⟨hAc,hAt,hAinj,hAlife,hmerge,hCAω⟩ := hm
  have hBprefix (u : ℝ≥0) (hu : u≤τ) : ηB ω u=a.η u+x := by
    have hread := hgRead.2.1 u ((ENNReal.coe_le_coe.2 hu).trans hTL.le)
    have hsame := hprefix u hu
    change ηB ω u-x=ηB ω₀ u-x at hsame
    rw [hread]
    change ηB ω u=(ηB ω₀ u-x)+x
    rw [←hsame,sub_add_cancel]
  have hBU : ηB ω '' Icc 0 τ⊆{z : ℂ | z.im<H₀} := by
    rintro _ ⟨u,hu,rfl⟩
    rw [hBprefix u hu.2]
    have hh := hTrack ⟨u,hu,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hh
    change (a.η u+x).im < H₀
    simp only [Complex.add_im,Complex.ofReal_im,add_zero]
    exact ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hh)).trans_lt hH
  have hBK : pt (ηB ω τ)∈realPt '' E := by
    rw [hBprefix τ le_rfl,hη,←he,show (((y-x:ℝ):ℂ)+x)=(y:ℂ) by push_cast; ring]
    exact ⟨y,hy,rfl⟩
  have hcontact' : ∃ s∈unitInterval,(completedTrace (ηA ω) ⊤).run s∈pt '' (ηB ω '' Icc 0 τ) ∧
      (completedTrace (ηA ω) ⊤).run '' Icc 0 s⊆pt '' {z : ℂ | z.im<H₀} := by
    rw [hCAω,hAlife] at hcontact
    obtain ⟨s,hs,⟨z,⟨z',⟨u,hu,rfl⟩,rfl⟩,he⟩,hsub⟩ := hcontact
    exact ⟨s,hs,⟨ηB ω u,⟨u,hu,rfl⟩,by rw [hBprefix u hu.2]; exact he⟩,hsub⟩
  have hAreg' : Regular (ηA ω) ⊤ := by rw [←hAlife]; exact ⟨hAc,hAt⟩
  have hiA : Function.Injective (ηA ω) := fun s t e=>hAinj (by change (s:ℝ≥0∞)≤ζA ω; rw [hAlife]; exact le_top) (by change (t:ℝ≥0∞)≤ζA ω; rw [hAlife]; exact le_top) e
  have hmerge' : ∀ s t : ℝ≥0,(t:ℝ≥0∞)≤ζB ω → ηA ω s=ηB ω t → AgreeAsCurvesAfter (ηA ω) ⊤ s (ηB ω) (ζB ω) t := by
    intro s t ht he
    rw [←hAlife]
    exact hmerge s t (by rw [hAlife]; exact le_top) ht he
  have hτle : (τ:ℝ≥0∞)≤ζB ω := by
    change (T ω₀:ℝ≥0∞)≤ζB ω
    rw [←hTω]
    exact hTωL.le
  have hres := merge_from_prefix hAreg' hiA hmerge' hτle hBU hBK hcontact'
  change ∃ s∈unitInterval,(C ω).run s∈realPt '' E ∧ (C ω).run '' Icc 0 s⊆pt '' {z : ℂ | z.im<H₀}
  rw [hCAω,hAlife]
  exact hres

end IGBlueprint.Lib.N15_4
