import IGBlueprint.Lib.N25_6FixedHistoryTerminal
import IGBlueprint.Lib.N25_6TerminalRayRead
import IGBlueprint.Lib.N25_6ProperSeed

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- The two exact frozen landing and freshness predicates, written
locally to keep the proof dependencies before S25Interior. -/
def terminalLands (z : ℂ) (x : ℝ) (γ : Ray) : Prop :=
  ∀ ε : ℝ,0<ε→∃ i,∀ t,Ray.live (around hWin z) γ t→
    Ray.endTime (around hWin z) γ i<t→sdist (pt (Ray.atPoint hWin z γ t)) (realPt x)<ε

def terminalFresh (z : ℂ) (s : ℝ) (γ : Ray) : Prop :=
  Ray.live (around hWin z) γ s ∧
  InjOn (Ray.atPoint hWin z γ) {t | s≤t∧Ray.live (around hWin z) γ t}∧
  ∀ t∈{t | s≤t∧Ray.live (around hWin z) γ t},s<t→
    Ray.atPoint hWin z γ t∉(Ray.front hWin z γ s).finiteTrace

def terminalRayAngle (z : ℂ) (x s : ℝ) (γ : Ray) : ℝ :=
  let e:=Ray.atClock (around hWin z) γ s
  let W := -e.U s
  let η (u:ℝ) := if u<1 then
    Ray.atPoint hWin z γ (tailClock (Ray.endTime (around hWin z) γ) s u) else (x:ℂ)
  let V (u:ℝ) := if u=0 then cis W else e.jCoord s (η u-z)
  terminalAngleRead (exteriorPhase e s (x-z)) W V η x

/-- No geometric assumptions about a fixed history have to be
introduced as separate premises of the conditional comparison.
If a supported successful sample exists, its actual recorded
geometry supplies compactness, the marked access, the residual's
nonemptiness and the receiving exterior point. -/
theorem terminal_fiber_assembly {z : ℂ} (hz : z∈H) {x s k : ℝ} (hk : flowing k)
    {d : Steps} (hd : d.valid) {e : PlaneRay} {A : Window}
    (hRes : points A=points (around hWin z)\e.trace s)
    {M : Fld (around hWin z)}
    (hM : e.grounded (Seed.flow k 0 0) (fun u=>d.mean (u+z)) s M)
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    {μ : Measure (MaxPair (around hWin z))} [IsProbabilityMeasure μ] (n : ℕ)
    (hSupp : ∀ᵐ y∂μ,Ray.consistent (exhauster (around hWin z)) y.1∧
      (∀ j,(y.1 j).admissibleTo (Ray.endTime (around hWin z) y.1 j))∧
      (∀ j,y.1 j∈planeCont)∧
      ∀ i:ℕ,s<Ray.endTime (around hWin z) y.1 (n+i)∧(y.1 (n+i)).absolute s=e)
    (hSep : ∀ᵐ y∂μ,(Ray.atClock (around hWin z) y.1 s).X s∈Ioo 0 fullTurn)
    (hTest : ∀ i:ℕ,cutTested (Seed.flow k 0 0) (exhauster (around hWin z) (n+i)) (s,e)
      (μ.map (maxLevelRead (n+i))))
    (hField : ∀ g : ℂ→ℝ,Harmonic (points A) g→Represents M (points A) g→
      (μ.map Prod.snd).map (restrictField A)=gffLaw A g)
    {aRead : MaxPair (around hWin z)→ℝ}
    (hRead : ∀ᵐ y∂μ,
      let old:=Ray.atClock (around hWin z) y.1 s
      let η (u:ℝ):=if u<1 then Ray.atPoint hWin z y.1
        (tailClock (Ray.endTime (around hWin z) y.1) s u) else (x:ℂ)
      (x:ℂ)-z∈old.exterior s→
      (∀ u∈Ioo 0 1,η u-z∈old.exterior s)→
      aRead y=terminalRayAngle z x s y.1) :
    let hL:=limUnder (𝓝[<] x) d.value
    let hR:=limUnder (𝓝[>] x) d.value
    ∀ᵐ y∂μ,terminalFresh z s y.1→terminalLands z x y.1→
      (hR-hL)/lam k≤-2∧
      avoid k≤ -(hR-chi k*(aRead y-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*aRead y)/lam k-1 := by
  intro hL hR
  let U:=around hWin z
  let Support (y:MaxPair U):Prop :=
    Ray.consistent (exhauster U) y.1∧
      (∀ j,(y.1 j).admissibleTo (Ray.endTime U y.1 j))∧
      (∀ j,y.1 j∈planeCont)∧
      ∀ i:ℕ,s<Ray.endTime U y.1 (n+i)∧(y.1 (n+i)).absolute s=e
  have hAEs : ∀ᵐ y∂μ,Support y∧(Ray.atClock U y.1 s).X s∈Ioo 0 fullTurn :=
    hSupp.and hSep
  by_cases hExists : ∃ y:MaxPair U,Support y∧
      (Ray.atClock U y.1 s).X s∈Ioo 0 fullTurn∧
      terminalFresh z s y.1∧terminalLands z x y.1
  · obtain ⟨y,hy,hSepy,hFresh,hLand⟩:=hExists
    have hLive : Ray.live U y.1 s:=hFresh.1
    have hHist : Ray.atClock U y.1 s=e :=
      (actual_level_absolute hEx hy.1 hy.2.1 (hy.2.2.2 0).1.le).symm.trans (hy.2.2.2 0).2
    have hGeo := atClock_geometric hy.2.1 hLive
    rw [hHist] at hGeo hSepy
    have hAt := (hGeo.2.2.2 s le_rfl).2.1
    have hTip : e.inv s (pt (cis (-e.U s)))=pt (e.η s) := by
      simpa [cpt,PlaneRay.w,N29_1.cis_neg_fracTurn] using hAt.2
    obtain ⟨hK,hFront⟩:=actual_front_clearance hz hEx hy.1 hy.2.1 hy.2.2.1 hLive
    rw [hHist] at hK hFront
    have hKU : e.trace s⊆points U := by
      intro w hw
      apply N30_1.mem_around_iff.2
      change 0<(w+z).im
      rw [Complex.add_im]
      linarith [hFront w hw]
    obtain ⟨η,hηc,hηi,hη0,hη1,hηExt,hηH,hηRead,hLaunch⟩:=
      actual_fresh_centered_arc hz hEx hy.1 hy.2.1 hy.2.2.1 hLive hFresh.2.1 hFresh.2.2 hLand
    rw [hHist] at hη0 hηExt hLaunch
    have hxExt : (x:ℂ)-z∈e.exterior s:=by
      have h:=hηExt (show (1:ℝ)∈Ioc 0 1 by norm_num)
      rw [←hη1,add_sub_cancel_right]
      exact h
    have hAU : A≤U:=by rw [hRes];exact diff_subset
    have hU : Greenian U:=(proper_seed_steps hd hz).1
    have hA : Greenian A := by
      refine ⟨⟨η (1/2),?_⟩,LQGMetric.zbAdmissible_mono hAU hU.2⟩
      rw [hRes]
      refine ⟨N30_1.mem_around_iff.2 ?_,?_⟩
      · change 0<(η (1/2)+z).im
        rw [Complex.add_im]
        linarith [hηH (1/2) (by norm_num)]
      · have h:=hηExt (show (1/2:ℝ)∈Ioc 0 1 by norm_num)
        exact fun ht=> (connectedComponentIn_subset _ _ h) ⟨_,ht,rfl⟩
    have hActualRead : ∀ᵐ y∂μ,∀ η : ℝ→ℂ,η 1+z=(x:ℂ)→
        (∀ u∈Ico 0 1,η u=(Ray.atClock U y.1
          (tailClock (Ray.endTime U y.1) s u)).η
          (tailClock (Ray.endTime U y.1) s u))→
        MapsTo η (Ioc 0 1) (e.exterior s)→
        aRead y=terminalAngleRead (exteriorPhase e s ((x:ℂ)-z)) (-(e.U s))
          (fun t=>if t=0 then cis (-e.U s) else e.jCoord s (η t)) (fun t=>η t+z) x := by
      filter_upwards [hSupp,hRead] with w hw hread η h1 hActual hExt
      have hEq : Ray.atClock U w.1 s=e:=
        (actual_level_absolute hEx hw.1 hw.2.1 (hw.2.2.2 0).1.le).symm.trans (hw.2.2.2 0).2
      let path (u:ℝ):=if u<1 then
        Ray.atPoint hWin z w.1 (tailClock (Ray.endTime U w.1) s u) else (x:ℂ)
      have hPath : EqOn path (fun u=>η u+z) (Icc 0 1) := by
        intro u hu
        rcases hu.2.lt_or_eq with hu1|rfl
        · rw [path,if_pos hu1,hActual u ⟨hu.1,hu1⟩]
          rfl
        · simpa [path,h1]
      have hFull : aRead w=terminalRayAngle z x s w.1 := by
        apply hread
        · rw [hEq]; exact hxExt
        · intro u hu
          change path u-z∈(Ray.atClock U w.1 s).exterior s
          rw [hEq,hPath (Ioo_subset_Icc_self hu),add_sub_cancel_right]
          exact hExt ⟨hu.1,hu.2.le⟩
      rw [hFull]
      unfold terminalRayAngle
      rw [hEq]
      apply terminalAngleRead_congr _ hPath
      intro u hu
      simp only
      by_cases h:u=0
      · simp [h]
      · rw [if_neg h,if_neg h,hPath hu,add_sub_cancel_right]
    have h := fixed_history_terminal hz hk hAt.1 hSepy hTip hFront hK hAU hU hA hRes hKU hxExt hd hM
      hEx n hSupp hTest hField hActualRead
    filter_upwards [h] with w hw hFr hLa
    exact hw hFr.2.1 hFr.2.2 hLa
  · filter_upwards [hAEs] with y hy hFr hLa
    exact False.elim (hExists ⟨y,hy.1,hy.2,hFr,hLa⟩)

end IGBlueprint.Lib.N25_6
