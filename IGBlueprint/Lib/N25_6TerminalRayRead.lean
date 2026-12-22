import IGBlueprint.Lib.N25_6TailClockRead
import IGBlueprint.Lib.N25_6TerminalRead
import IGBlueprint.Lib.N25_6JointChartRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Complex
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N20_0 N21_3

/-- The measurable terminal angle at a fixed proper cut. On the
full geometric event its expression uses only the absolute old
record and the actual physical tail. -/
theorem exists_terminal_ray_read {P : Measure Ray} (z : ℂ) (x s k : ℝ)
    (hk : flowing k) (hχ : chi k≠0)
    (hc : ∀ᵐ γ∂P,∀ n,γ n∈planeCont)
    (hLive : ∀ᵐ γ∂P,Ray.live (around hWin z) γ s)
    (hE : ∀ᵐ γ∂P,StrictMono (Ray.endTime (around hWin z) γ))
    (hgeo : ∀ᵐ γ∂P,let e:=Ray.atClock (around hWin z) γ s
      GoodRay e∧reciprocalDisk (e.trace s) s (e.inv s)) :
    ∃ a : Ray→ℝ,Measurable a ∧
      ∀ᵐ γ∂P, let e:=Ray.atClock (around hWin z) γ s
        let W := -e.U s
        let η (u:ℝ) := if u<1 then
          Ray.atPoint hWin z γ (tailClock (Ray.endTime (around hWin z) γ) s u) else (x:ℂ)
        let V (u:ℝ) := if u=0 then cis W else e.jCoord s (η u-z)
        ((x:ℂ)-z∈e.exterior s) →
        (∀ u∈Ioo 0 1,η u-z∈e.exterior s) →
        a γ=terminalAngleRead (exteriorPhase e s (x-z)) W V η x := by
  let e := tailRecordVersion (around hWin z) s
  have hem := measurable_tailRecordVersion (around hWin z) s
  have heEq : ∀ᵐ γ∂P,e γ=Ray.atClock (around hWin z) γ s := by
    filter_upwards [hc,hLive] with γ hγ hs
    exact tailRecordVersion_eq hγ hs
  have hgeom : ∀ᵐ γ∂P,GoodRay (e γ)∧reciprocalDisk ((e γ).trace s) s ((e γ).inv s) := by
    filter_upwards [heEq,hgeo] with γ he hγ
    simpa [he] using hγ
  obtain ⟨J,C,hJ,hC,hJC⟩:=exists_compact_terminal_chart_read hem s hk.1 hχ hgeom
  let W (γ:Ray):= -(e γ).U s
  let η := physicalTailVersion hWin z (x:ℂ) s
  let V (γ:Ray) (u:ℝ) := if u=0 then cis (W γ) else J (γ,η γ u-z)
  have hW : Measurable W := ((measurable_pi_apply s).comp (N21_3.measurable_planeU.comp hem)).neg
  have hη (u:ℝ) : Measurable (fun γ=>η γ u) := measurable_physicalTailVersion hWin z x s u
  have hV (u:ℝ) : Measurable (fun γ=>V γ u) := by
    by_cases hu : u=0
    · simpa [V,hu,Function.comp_def] using N21_2.continuous_cis.measurable.comp hW
    · simpa [V,hu,Function.comp_def] using hJ.comp (measurable_id.prodMk ((hη u).sub_const z))
  let a (γ:Ray) := terminalAngleRead (C (γ,(x:ℂ)-z)) (W γ) (V γ) (η γ) x
  have hCx : Measurable (fun γ => C (γ,(x:ℂ)-z)) :=
    hC.comp (measurable_id.prodMk (measurable_const (a:=(x:ℂ)-z)))
  have ha : Measurable a :=
    measurable_terminalAngleRead hCx hW (measurable_const (a:=x)) hV hη
  refine ⟨a,ha,?_⟩
  filter_upwards [hc,hLive,hE,heEq,hJC] with γ hγ hs hE' he hJC'
  dsimp
  intro hx hExt
  let η' (u:ℝ) := if u<1 then
    Ray.atPoint hWin z γ (tailClock (Ray.endTime (around hWin z) γ) s u) else (x:ℂ)
  let V' (u:ℝ) := if u=0 then cis (-((Ray.atClock (around hWin z) γ s).U s))
    else (Ray.atClock (around hWin z) γ s).jCoord s (η' u-z)
  have hηe : EqOn (η γ) η' (Icc 0 1) := by
    intro u hu
    rcases hu.2.lt_or_eq with hu1|rfl
    · show _ = if u<1 then _ else _
      rw [if_pos hu1]
      exact physicalTailVersion_eq hγ hE' hs ⟨hu.1,hu1⟩
    · simp [η,η',physicalTailVersion]
  have hVe : EqOn (V γ) V' (Icc 0 1) := by
    intro u hu
    by_cases hu0 : u=0
    · simp [V,V',hu0,W,he]
    · have hExt' : η' u-z∈(Ray.atClock (around hWin z) γ s).exterior s := by
        rcases hu.2.lt_or_eq with hu1|rfl
        · exact hExt u ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0),hu1⟩
        · simpa [η'] using hx
      simp only [V,V',if_neg hu0,hηe hu]
      have hm : η' u-z∈(e γ).exterior s := by rw [he]; exact hExt'
      exact ((hJC' (η' u-z) hm).1).trans (by show (e γ).jCoord s _ = _; rw [he])
  have hmx : (x:ℂ)-z∈(e γ).exterior s := by rw [he]; exact hx
  have hCe := (hJC' ((x:ℂ)-z) hmx).2
  have hEq : terminalAngleRead (C (γ,(x:ℂ)-z)) (W γ) (V γ) (η γ) x=
      terminalAngleRead (C (γ,(x:ℂ)-z)) (W γ) V' η' x := by
    apply terminalAngleRead_congr hVe hηe
  have hW' : W γ = -((Ray.atClock (around hWin z) γ s).U s) := by
    show -((e γ).U s) = _
    rw [he]
  have hCe' : C (γ,(x:ℂ)-z) = exteriorPhase (Ray.atClock (around hWin z) γ s) s ((x:ℂ)-z) := by
    rw [←he]; exact hCe
  show a γ = terminalAngleRead (exteriorPhase (Ray.atClock (around hWin z) γ s) s ((x:ℂ)-z))
    (-((Ray.atClock (around hWin z) γ s).U s)) V' η' x
  rw [← hCe', ← hW']
  exact hEq

end IGBlueprint.Lib.N25_6
