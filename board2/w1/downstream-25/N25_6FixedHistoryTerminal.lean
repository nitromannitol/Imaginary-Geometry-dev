import IGBlueprint.Lib.N25_6FixedTubeTerminal
import IGBlueprint.Lib.N25_6ActualTailArc
import IGBlueprint.Lib.N25_6FixedTubeFamily

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped unitInterval
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- A fixed genuine earlier history has a countable comparison
family covering every fresh landing continuation. Each tube's
inequalities use the same measurable full terminal read. -/
theorem fixed_history_terminal {z : ℂ} (hz : z∈H) {x s k : ℝ} (hk : flowing k)
    {e : PlaneRay} (he : reciprocalDisk (e.trace s) s (e.inv s))
    (hX : e.X s∈Ioo 0 fullTurn)
    (hTip : e.inv s (pt (cis (-e.U s)))=pt (e.η s))
    (hFront : ∀ w∈e.trace s,-z.im<w.im)
    (hK : IsCompact (e.trace s))
    {A : Window} (hAU : A≤around hWin z)
    (hU : Greenian (around hWin z)) (hA : Greenian A)
    (hRes : points A=points (around hWin z)\e.trace s)
    (hKU : e.trace s⊆points (around hWin z))
    (hxExt : (x:ℂ)-z∈e.exterior s)
    {d : Steps} (hd : d.valid) {M : Fld (around hWin z)}
    (hM : e.grounded (Seed.flow k 0 0) (fun u=>d.mean (u+z)) s M)
    (hEx : Exhausts (around hWin z) (exhauster (around hWin z)))
    {μ : Measure (MaxPair (around hWin z))} [IsProbabilityMeasure μ] (n : ℕ)
    (hSupp : ∀ᵐ y∂μ,Ray.consistent (exhauster (around hWin z)) y.1∧
      (∀ j,(y.1 j).admissibleTo (Ray.endTime (around hWin z) y.1 j))∧
      (∀ j,y.1 j∈planeCont)∧
      ∀ i:ℕ,s<Ray.endTime (around hWin z) y.1 (n+i)∧(y.1 (n+i)).absolute s=e)
    (hTest : ∀ i:ℕ,cutTested (Seed.flow k 0 0) (exhauster (around hWin z) (n+i)) (s,e)
      (μ.map (maxLevelRead (n+i))))
    (hField : ∀ g : ℂ→ℝ,Harmonic (points A) g→Represents M (points A) g→
      (μ.map Prod.snd).map (restrictField A)=gffLaw A g)
    {aRead : MaxPair (around hWin z)→ℝ}
    (hRead : ∀ᵐ y∂μ,∀ η : ℝ→ℂ,η 1+z=(x:ℂ)→
      (∀ u∈Ico 0 1,η u=(Ray.atClock (around hWin z) y.1
        (tailClock (Ray.endTime (around hWin z) y.1) s u)).η
        (tailClock (Ray.endTime (around hWin z) y.1) s u))→
      MapsTo η (Ioc 0 1) (e.exterior s)→
      aRead y=terminalAngleRead (exteriorPhase e s ((x:ℂ)-z)) (-(e.U s))
        (fun t=>if t=0 then cis (-e.U s) else e.jCoord s (η t)) (fun t=>η t+z) x) :
    let hL:=limUnder (𝓝[<] x) d.value
    let hR:=limUnder (𝓝[>] x) d.value
    ∀ᵐ y∂μ,
      (InjOn (Ray.atPoint hWin z y.1) {t | s≤t∧Ray.live (around hWin z) y.1 t})→
      (∀ t∈{t | s≤t∧Ray.live (around hWin z) y.1 t},s<t→
        Ray.atPoint hWin z y.1 t∉(Ray.front hWin z y.1 s).finiteTrace)→
      (∀ ε : ℝ,0<ε→∃ i,∀ t,Ray.live (around hWin z) y.1 t→
        Ray.endTime (around hWin z) y.1 i<t→sdist (pt (Ray.atPoint hWin z y.1 t)) (realPt x)<ε)→
      (hR-hL)/lam k≤-2∧
      avoid k≤ -(hR-chi k*(aRead y-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*aRead y)/lam k-1 := by
  intro hL hR
  have hUPhys : points (around hWin z)={w:ℂ|w+z∈H}:=by
    ext w;exact N30_1.mem_around_iff
  obtain ⟨tubes,hCover⟩:=fixed_tube_family he hFront
    (hK.image OnePoint.continuous_coe).isClosed hTip
  let J := {i : N21_1Pair.DiskBasisIndex // (tubes i).isSome}
  let T (i:J):TerminalTube e s z x := (tubes i.1).get i.2
  have hT (i:J) : ∀ᵐ y∂μ,Nonempty (TubeTail (T i) (around hWin z) y.1)→
      (hR-hL)/lam k≤-2∧avoid k≤ -(hR-chi k*(aRead y-fullTurn))/lam k-1∧
      avoid k≤ (hL-chi k*aRead y)/lam k-1 := by
    apply fixed_tube_terminal hAU hk he hX hFront (T i) hU hA hRes hUPhys hK hKU hxExt hd hM
      hEx n hSupp hTest hField
    filter_upwards [hRead] with y hy c
    exact hy c.η c.receive c.actual c.exterior
  filter_upwards [hSupp,ae_all_iff.2 hT] with y hy hTy hInj hFresh hLand
  have hs : Ray.live (around hWin z) y.1 s:=⟨n+0,(hy.2.2.2 0).1.le⟩
  have hHist : Ray.atClock (around hWin z) y.1 s=e:=
    (actual_level_absolute hEx hy.1 hy.2.1 (hy.2.2.2 0).1.le).symm.trans (hy.2.2.2 0).2
  obtain ⟨η,hηc,hηi,hη₀,hη₁,hηExt,hηH,hηRead,hLaunch⟩:=
    actual_fresh_centered_arc hz hEx hy.1 hy.2.1 hy.2.2.1 hs hInj hFresh hLand
  rw [hHist] at hη₀ hηExt hLaunch
  rw [PlaneRay.w,N29_1.cis_neg_fracTurn] at hLaunch
  obtain ⟨i,T',hi,hTail⟩:=hCover η hηc hηi hη₀ hη₁ hηExt hηH hLaunch
  let j : J:=⟨i,by simp [hi]⟩
  have hEq : T j=T':=by simp [T,j,hi]
  apply hTy j
  rw [hEq]
  refine ⟨⟨η,hηc,hηi,hη₀,hη₁,hηExt,hηH,hLaunch,hTail,?_⟩⟩
  intro u hu
  have hh := hηRead u hu
  unfold Ray.atPoint at hh
  exact add_right_cancel hh

end IGBlueprint.Lib.N25_6
