import IGBlueprint.Lib.N25_6TerminalFiberAssembly
import IGBlueprint.Lib.N25_6MaxRayReadMeas
import IGBlueprint.Lib.N25_6FreshRayEvent
import IGBlueprint.Lib.N25_6LandingMeas
import IGBlueprint.Lib.N25_6MaxCutGrounded

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_3 N22_1

/-- At every fixed surviving rational cut the terminal inequalities
are valid almost surely for the actual chart-independent angle read.
The restricted history kernel is integrated on the original maximal
law, using a genuinely measurable failure event. -/
theorem maximal_cut_terminal {z : ℂ} (hz : z∈H) {x k : ℝ} (hk : flowing k)
    {d : Steps} (hd : d.valid)
    (hInt : InteriorTests k)
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    {P : Measure (MaxPair (around hWin z))}
    (hMax : Maximal (Seed.flow k 0 0) (around hWin z) (fun u=>d.mean (u+z))
      (exhauster (around hWin z)) P)
    (hPres : ∀ j,ExitPrescription (Seed.flow k 0 0) (fun u=>d.mean (u+z))
      (exhauster (around hWin z) j)
      (exitJoint (Seed.flow k 0 0) (fun u=>d.mean (u+z)) (exhauster (around hWin z) j) (around hWin z)))
    (hAd : ∀ᵐ y∂P,∀ j,(y.1 j).admissibleTo (Ray.endTime (around hWin z) y.1 j))
    (hCont : ∀ᵐ y∂P,∀ j,y.1 j∈planeCont)
    (n : ℕ) (s : ℝ)
    (hSep : ∀ᵐ y∂P,Ray.live (around hWin z) y.1 s→
      (Ray.atClock (around hWin z) y.1 s).X s∈Ioo 0 fullTurn) :
    let hL:=limUnder (𝓝[<] x) d.value
    let hR:=limUnder (𝓝[>] x) d.value
    ∀ᵐ y∂P,s<Ray.endTime (around hWin z) y.1 n→
      terminalFresh z s y.1→terminalLands z x y.1→
      (hR-hL)/lam k≤-2∧
      avoid k≤ -(hR-chi k*(terminalRayAngle z x s y.1-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*terminalRayAngle z x s y.1)/lam k-1 := by
  intro hL hR
  let U := around hWin z
  let p := Seed.flow k 0 0
  let m (u:ℂ):=d.mean (u+z)
  let R (y:MaxPair U):=levelCut U s n y.1
  let E:=beforeLevel (exhauster U n)
  let Q:=P.restrict (R ⁻¹' E)
  let ν:=Q.map (Prod.fst : MaxPair U→Ray)
  letI : IsProbabilityMeasure P:=hMax.1
  have hRm : AEMeasurable R P:=aemeasurable_levelCut hCont n s
  have hEm : MeasurableSet E:=measurableSet_beforeLevel _
  have hRE : NullMeasurableSet (R ⁻¹' E) P:=hRm.nullMeasurableSet_preimage hEm
  have hSurvEq : ∀ᵐ y∂P,R y∈E↔s<Ray.endTime U y.1 n := by
    filter_upwards [hMax.2.1,hAd,hCont] with y hy hA hC
    exact (levelCut_common hEx hy hA hC (n:=n) (j:=n) le_rfl s).1
  have hSurv : ∀ᵐ y∂Q,s<Ray.endTime U y.1 n := by
    filter_upwards [ae_restrict_of_ae hSurvEq,ae_restrict_mem₀ hRE] with y hy hE
    exact hy.1 hE
  have hcQ : ∀ᵐ y∂Q,∀ j,y.1 j∈planeCont:=ae_restrict_of_ae hCont
  have hCν : ∀ᵐ γ∂ν,∀ j,γ j∈planeCont := ae_ray_of_maxPair hcQ hcQ
  have hConsν : ∀ᵐ γ∂ν,Ray.consistent (exhauster U) γ :=
    ae_ray_of_maxPair hcQ (ae_restrict_of_ae hMax.2.1)
  have hAdν : ∀ᵐ γ∂ν,∀ j,(γ j).admissibleTo (Ray.endTime U γ j) :=
    ae_ray_of_maxPair hcQ (ae_restrict_of_ae hAd)
  have hLiveν : ∀ᵐ γ∂ν,Ray.live U γ s :=
    ae_ray_of_maxPair hcQ (hSurv.mono fun y hy=>⟨n,hy.le⟩)
  have hEν : ∀ᵐ γ∂ν,StrictMono (Ray.endTime U γ) := by
    filter_upwards [hConsν,hAdν] with γ hC hA
    exact strictMono_nat_of_lt_succ fun j=>(adjacent_strict_record hEx hC hA j).1
  have hGeoν : ∀ᵐ γ∂ν,let e:=Ray.atClock U γ s
      GoodRay e∧reciprocalDisk (e.trace s) s (e.inv s) := by
    filter_upwards [hCν,hAdν,hLiveν] with γ hc hA hS
    have hg:=atClock_geometric hA hS
    exact ⟨⟨(hc (sInf {j | s≤Ray.endTime U γ j})).1.2.comp
        (continuous_const.min continuous_id),hg.1⟩,
      ((hg.2.2.2 s le_rfl).2.1).1⟩
  have hχ : chi k≠0 := by
    unfold chi QuantumZipper.chiC
    have hsq:=Real.sq_sqrt hk.1.le
    have hp:=Real.sqrt_pos.2 hk.1
    intro h
    field_simp [hp.ne'] at h
    nlinarith [hk.2]
  obtain ⟨a,ha,hReadν⟩:=exists_terminal_ray_read z x s k hk hχ hCν hLiveν hEν hGeoν
  obtain ⟨F,hFm,hFreshν⟩:=exists_fresh_ray_event z s hCν hConsν hAdν hLiveν hEx
  let L:=landingEvent hWin z (realPt x)
  have hLm : MeasurableSet L:=measurableSet_landingEvent _ _ _
  have hLandν : ∀ᵐ γ∂ν,γ∈L↔terminalLands z x γ := by
    filter_upwards [hCν,hConsν,hAdν] with γ hc hC hA
    exact landingEvent_iff hc hEx hC hA
  have hFreshQ : ∀ᵐ y∂Q,y.1∈F↔terminalFresh z s y.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hFreshν
  have hLandQ : ∀ᵐ y∂Q,y.1∈L↔terminalLands z x y.1 :=
    ae_of_ae_map measurable_fst.aemeasurable hLandν
  have hReadQ := ae_of_ae_map (μ:=Q) measurable_fst.aemeasurable hReadν
  have hp := ordinary_seed_good hk
  obtain ⟨K,hKinst,hK,hTests⟩:=maximal_cut_tests hp (proper_seed_steps hd hz) hInt hEx hMax hPres hAd hCont n s
  letI := hKinst
  have hSupport := maximal_cut_support hMax hEx hAd hCont n s hK
  have hGround := maximal_cut_grounded (proper_seed_steps hd hz) hMax n s (hPres n) hK
  have hQmap : Q.map R=(P.map R).restrict E:=
    (Measure.restrict_map_of_aemeasurable hRm hEm).symm
  have hRcont : ∀ᵐ y∂P,(R y).2∈planeCont := by
    filter_upwards [hCont] with y hy
    exact ⟨⟨(hy n).1.1.comp (continuous_const.min continuous_id),
      (hy n).1.2.comp (continuous_const.min continuous_id)⟩,
      (hy n).2.comp (continuous_const.min continuous_id)⟩
  have hYcont : ∀ᵐ r∂P.map R,r.2∈planeCont :=
    (ae_map_iff hRm (measurableSet_planeCont.preimage measurable_snd)).2 hRcont
  have hCode := given_concentrated_code hK measurable_historyCode
  have hExact : ∀ᵐ r∂P.map R,∀ᵐ y∂K r,R y=r := by
    filter_upwards [hYcont,hCode,given_full_ae hK hRcont] with r hr hC hRc
    filter_upwards [hC,hRc] with y hy hrc
    have hh := congrArg historyDecode hy
    rwa [historyDecode_code hrc,historyDecode_code hr] at hh
  have hGlobal := given_full_ae hK (hMax.2.1.and (hAd.and (hCont.and (hSep.and hSurvEq))))
  have hLocalAE := (ae_restrict_iff'₀ hRE).1
    (hFreshQ.and (hLandQ.and hReadQ))
  have hLocal := given_full_ae hK hLocalAE
  let Good (y:MaxPair U):Prop :=
    s<tailEndVersion U y.1 n→y.1∈F→y.1∈L→
      (hR-hL)/lam k≤ -2∧
      avoid k≤ -(hR-chi k*(a y.1-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*a y.1)/lam k-1
  have hGoodm : MeasurableSet {y:MaxPair U | Good y} := by
    have hSurvm : MeasurableSet {y:MaxPair U|s<tailEndVersion U y.1 n}:=
      measurableSet_lt measurable_const ((measurable_tailEndVersion U n).comp measurable_fst)
    have hAread : Measurable (fun y:MaxPair U=>a y.1):=ha.comp measurable_fst
    have hLbound : MeasurableSet {y:MaxPair U | avoid k≤(hL-chi k*a y.1)/lam k-1}:=
      measurableSet_le measurable_const (((measurable_const.sub (measurable_const.mul hAread)).div_const _).sub_const _)
    have hRbound : MeasurableSet {y:MaxPair U | avoid k≤ -(hR-chi k*(a y.1-fullTurn))/lam k-1}:=
      measurableSet_le measurable_const ((((measurable_const.sub (measurable_const.mul
        (hAread.sub_const _))).neg).div_const _).sub_const _)
    have hh : {y:MaxPair U|Good y} =
        {y:MaxPair U|s<tailEndVersion U y.1 n}ᶜ ∪
        (Prod.fst ⁻¹' F)ᶜ ∪ (Prod.fst ⁻¹' L)ᶜ ∪
        ({y:MaxPair U|(hR-hL)/lam k≤ -2}∩
         {y:MaxPair U|avoid k≤ -(hR-chi k*(a y.1-fullTurn))/lam k-1}∩
         {y:MaxPair U|avoid k≤ (hL-chi k*a y.1)/lam k-1}) := by
      ext y; simp [Good,← not_lt];tauto
    rw [hh]
    exact ((hSurvm.compl.union (hFm.preimage measurable_fst).compl).union
      (hLm.preimage measurable_fst).compl).union
      (((MeasurableSet.const _).inter hRbound).inter hLbound)
  have hInner : ∀ᵐ r∂Q.map R,∀ᵐ y∂K r,Good y := by
    have hAC : Q.map R≪P.map R := by
      rw [hQmap];exact Measure.absolutelyContinuous_restrict
    filter_upwards [hTests,hSupport,hAC.ae_le hGround,hAC.ae_le hExact,
      hAC.ae_le hGlobal,hAC.ae_le hLocal,
      (by rw [hQmap];exact ae_restrict_mem hEm : ∀ᵐ r∂Q.map R,r∈E)]
        with r ht ⟨hr,hRc,hSup⟩ ⟨M,hM,hRes,hField⟩ hEq hGlob hLoc hrE
    letI : IsProbabilityMeasure (K r):=inferInstance
    have hSupp' : ∀ᵐ y∂K r,Ray.consistent (exhauster U) y.1∧
        (∀ j,(y.1 j).admissibleTo (Ray.endTime U y.1 j))∧
        (∀ j,y.1 j∈planeCont)∧∀ i:ℕ,s<Ray.endTime U y.1 (n+i)∧(y.1 (n+i)).absolute s=r.2 := by
      filter_upwards [hGlob,hSup] with y hg hs
      exact ⟨hg.1,hg.2.1,hg.2.2.1,fun i=>⟨(hs i).2.2.1,(hs i).2.2.2.2⟩⟩
    have hSep' : ∀ᵐ y∂K r,(Ray.atClock U y.1 s).X s∈Ioo 0 fullTurn := by
      filter_upwards [hGlob,hSupp'] with y hg hs
      exact hg.2.2.2.1 ⟨n+0,(hs.2.2.2 0).1.le⟩
    have hLoc' : ∀ᵐ y∂K r,(y.1∈F↔terminalFresh z s y.1)∧
        (y.1∈L↔terminalLands z x y.1)∧
        (let old:=Ray.atClock U y.1 s
         let η (u:ℝ):=if u<1 then Ray.atPoint hWin z y.1
          (tailClock (Ray.endTime U y.1) s u) else (x:ℂ)
         (x:ℂ)-z∈old.exterior s→(∀ u∈Ioo 0 1,η u-z∈old.exterior s)→
         a y.1=terminalRayAngle z x s y.1) := by
      filter_upwards [hLoc,hEq] with y hL hY
      exact hL (by
        have hY' : R y=r:=hY
        change R y∈E
        rw [hY'];exact hrE)
    have hT := terminal_fiber_assembly hz hk hd (e:=r.2) (A:=cutResidual U r)
      (by simpa [hr] using hRes) (by simpa [p,m,hr] using hM) hEx n hSupp' hSep'
      (by rw [show (s,r.2)=r from Prod.ext hr.symm rfl];simpa [p] using ht) hField (aRead:=fun y=>a y.1)
      (hLoc'.mono fun _ h=>h.2.2)
    filter_upwards [hT,hLoc'] with y hy hL hs hF hL'
    exact hy (hL.1.1 hF) (hL.2.1.1 hL')
  have hBoth : ∀ᵐ r∂P.map R,∀ᵐ y∂K r,Good y := by
    rw [hQmap] at hInner
    have hIn := (ae_restrict_iff' hEm).1 hInner
    filter_upwards [hIn,hExact,hGlobal] with r hi hEq hG
    by_cases h:r∈E
    · exact hi h
    · filter_upwards [hEq,hG] with y hy hg hs
      have hh : s<Ray.endTime U y.1 n := by
        rwa [tailEndVersion_eq hg.2.2.1] at hs
      exact False.elim (h (hy ▸ hg.2.2.2.2.2 hh))
  have hGood := ae_of_identity_given hK hGoodm hBoth
  have hLifted := (ae_restrict_iff'₀ hRE).1
    (hFreshQ.and (hLandQ.and hReadQ))
  filter_upwards [hGood,hSurvEq,hLifted,hCont,hMax.2.1,hAd] with y hy hS hL hc hC hA hs hFresh hLand
  have hL' := hL (hS.2 hs)
  have hI := hy (by rwa [tailEndVersion_eq hc]) (hL'.1.2 hFresh) (hL'.2.1.2 hLand)
  obtain ⟨η,hηc,hηi,hη0,hη1,hηExt,hηH,hηRead,hLaunch⟩:=
    actual_fresh_centered_arc hz hEx hC hA hc hFresh.1 hFresh.2.1 hFresh.2.2 hLand
  have hxExt : (x:ℂ)-z∈(Ray.atClock U y.1 s).exterior s := by
    rw [←hη1,add_sub_cancel_right]
    exact hηExt (by norm_num)
  have hActual := hL'.2.2 hxExt (by
    intro u hu
    dsimp only
    rw [if_pos hu.2,←hηRead u ⟨hu.1.le,hu.2⟩,add_sub_cancel_right]
    exact hηExt ⟨hu.1,hu.2.le⟩)
  change a y.1=terminalRayAngle z x s y.1 at hActual
  rwa [hActual] at hI

end IGBlueprint.Lib.N25_6
