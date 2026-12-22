import IGBlueprint.Lib.N25_6TerminalLocalField
import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.Lib.N22_1GroundClip

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Real
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1 N21_3

/-- The exterior chart and its normalized logarithms depend on the
absolute history through the cut, even when the original record
extends to a later compact exit. -/
theorem exterior_chart_absolute {e : PlaneRay} {s T : ℝ} (hs : s≤T) (p : Seed) :
    (e.absolute T).inv s=e.inv s∧
    (e.absolute T).chartTerm p s=e.chartTerm p s := by
  have htrace : (e.absolute T).trace s=e.trace s:=by rw [trace_absolute,min_eq_right hs]
  have hinv : (e.absolute T).inv s=e.inv s:=by unfold PlaneRay.inv;rw [htrace]
  have hj : (e.absolute T).jCoord s=e.jCoord s:=by unfold PlaneRay.jCoord PlaneRay.j;rw [hinv]
  have hext : (e.absolute T).exterior s=e.exterior s:=by rw [exterior_absolute,min_eq_right hs]
  have hlog : (e.absolute T).extLog s=e.extLog s:=by unfold PlaneRay.extLog;rw [hext]
  exact ⟨hinv,funext fun z=>by simp only [PlaneRay.chartTerm,hlog,hj]⟩

/-- The lifted disk opening of an ordinary flow seed has exactly twice
the imaginary-geometry coefficient in its compact window term. -/
theorem ordinary_opening_strength {k : ℝ} (hk : flowing k) {e : PlaneRay} {s : ℝ}
    {o : Opening} (ho : o.a=e.lifted (Seed.flow k 0 0).ρ s) :
    o.a.strength k=2*chi k := by
  have hs := Real.sqrt_pos.2 hk.1
  have hsq := Real.sq_sqrt hk.1.le
  rw [ho]
  unfold CircleWord.strength PlaneRay.lifted CircleWord.total
  change chi k+(2+(∑ i:Fin 1,(Seed.flow k 0 0).ρ))/(2*Real.sqrt k)=2*chi k
  simp only [Fin.sum_univ_one,Seed.flow,mul_zero,zero_div,add_zero]
  change chi k+(2+(2-k))/(2*Real.sqrt k)=2*chi k
  unfold chi QuantumZipper.chiC
  field_simp [hs.ne']
  nlinarith

/-- The exact proper field correction in a tested disk opening is
minus χ times the calibrated physical derivative branch. -/
theorem ordinary_opening_field_term {k : ℝ} (hk : flowing k)
    {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    {o : Opening} {N : Nest} (ho : o.a=e.lifted (Seed.flow k 0 0).ρ s)
    (hu : o.usable N) {w : ℂ} (hw : w∈points N.outer.inside) :
    let P := localCoord (e.inv s)∘o.f
    let δ := Opening.sameBranch N o.f o.a.w
    let θ := Opening.sameBranch N (deriv o.f) (o.a.w+π/2)
    o.windowTerm N k (Seed.flow k 0 0).b w-
      e.chartTerm (Seed.flow k 0 0) s (P w)=
      -chi k*(exteriorPhase e s (P w)-2*δ w+θ w) := by
  intro P δ θ
  unfold Opening.windowTerm
  rw [ordinary_opening_strength hk ho,flow_chartTerm_eq k hk.1]
  simp only [Seed.flow,mul_zero,zero_add]
  change 2*chi k*δ w+0*Real.log ‖o.f w‖-chi k*θ w-chi k*exteriorPhase e s (P w)=_
  ring

/-- The fromExit field read on the actual later compact record is
identical to the read of its fixed earlier absolute prefix. -/
theorem fromExit_field_absolute {U : Window} {x : ExitPair U} {s : ℝ}
    {e : PlaneRay} (he : x.1.absolute s=e) (p : Seed) (o : Opening) (N : Nest) :
    (o.fromExit N p s x).2=
      pullAdd N.middle.inside (localCoord (e.inv s)∘o.f)
        (fun z=>o.windowTerm N p.q p.b z-e.chartTerm p s ((localCoord (e.inv s)∘o.f) z)) x.2 := by
  have h := exterior_chart_absolute (e:=x.1) (s:=s) (T:=s) le_rfl p
  rw [he] at h
  simp only [Opening.fromExit,h.1,h.2]

end IGBlueprint.Lib.N25_6
