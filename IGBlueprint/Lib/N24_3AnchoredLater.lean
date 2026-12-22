import IGBlueprint.Lib.N22_1IndexedGiven
import IGBlueprint.Lib.N22_1ExitClock
import IGBlueprint.Lib.N22_1AnchoredLift
import IGBlueprint.Lib.N24_3RightGermStop
import IGBlueprint.Lib.N21_2LaterRecord
import IGBlueprint.Lib.N22_1PlaneExit

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N20_0 N21_2 N21_1Pair N22_1
open InteractingSLE.Sec2.Assembly (enc)

/-- The Borel truncation of a supplied absolute prefix at its first
exit, leaving the prefix as it is when the first exit has not occurred. -/
def truncateAbsolutePrefix (V : Window) (t : ℝ) (e : PlaneRay) : PlaneRay :=
  (planeContinuous e).absolute (exitClockRead V t e)

theorem measurable_truncateAbsolutePrefix (V : Window) (t : ℝ) :
    Measurable (truncateAbsolutePrefix V t) :=
  measurable_absolute_cont measurable_planeContinuous planeContinuous_cont (measurable_exitClockRead V t)

theorem truncateAbsolutePrefix_eq {e : PlaneRay} {V : Window}
    (hc : e∈planeCont) (hHit : e.η (e.exitTime V)∉points V)
    (hBefore : ∀ u< e.exitTime V,e.η u∈points V) (t : ℝ) :
    truncateAbsolutePrefix V t (e.absolute t)=(e.exitRay V).absolute t := by
  have hc' : e.absolute t∈planeCont := ⟨⟨hc.1.1.comp (continuous_const.min continuous_id),
    hc.1.2.comp (continuous_const.min continuous_id)⟩,hc.2.comp (continuous_const.min continuous_id)⟩
  have hClock : exitClockRead V t (e.absolute t)=min t (e.exitTime V) := by
    unfold exitClockRead
    rw [hitPast_absolute_iff hc hHit hBefore]
    by_cases h : e.exitTime V≤ t
    · rw [if_pos h,min_eq_right h,planeContinuous,if_pos hc']
      exact exitTime_absolute_of_first h hHit hBefore
    · simp [h,min_eq_left (le_of_not_ge h)]
  rw [truncateAbsolutePrefix,planeContinuous,if_pos hc',hClock,absolute_absolute,min_eq_right (min_le_left _ _)]
  change e.absolute (min t (e.exitTime V))=(e.absolute (e.exitTime V)).absolute t
  rw [absolute_absolute,min_comm]

def encodeRadialPastRead (r : RadialPast) : RadialCode :=
  (enc r.1,fun i=>enc (r.2.1 i),r.2.2)

theorem measurable_encodeRadialPastRead : Measurable encodeRadialPastRead :=
  (OneStrong.measurable_enc.comp measurable_fst).prodMk
    ((measurable_pi_iff.2 fun i=>OneStrong.measurable_enc.comp ((measurable_pi_apply i).comp measurable_snd.fst)).prodMk measurable_snd.snd)

/-- At a given deterministic whole-plane cut, each later anchored
absolute prefix, clipped at the first exit, is a Borel function of
the initial quotient record, anchor integer, and radial prefix. -/
theorem exists_anchored_later_exit_read (p : Seed) (hp : p.good) (s : ℝ) (u : ℝ≥0)
    (V : Window) (hV0 : 0∈points V) (hVb : Bornology.IsBounded (points V)) :
    ∃ D : (PlanePastCode×ℤ)×RadialPast→ PlaneRay,Measurable D ∧
      ∀ i : ℤ,∀ᵐ e∂p.rayLaw,
        D ((encodePlanePast (e.past s),i),(e.inward s).past u)=
          ((anchoredRay s i e).exitRay V).absolute (s+u) := by
  obtain ⟨f,hfm,hfe⟩ := exists_later_record_read p hp s u
  choose G hGm hGe using fun i : ℤ=>exists_anchored_history_read s (s+(u:ℝ))
    (le_add_of_nonneg_right u.coe_nonneg) i
  let E (x : (PlanePastCode×ℤ)×RadialPast) :=
    (f (x.1.1,encodeRadialPastRead x.2)).2.1
  have hEm : Measurable E := measurable_snd.fst.comp
    (hfm.comp (measurable_fst.fst.prodMk (measurable_encodeRadialPastRead.comp measurable_snd)))
  have hG : Measurable (fun x : (PlanePastCode×ℤ)×RadialPast=>G x.1.2 (E x)) :=
    measurable_select measurable_fst.snd fun i=>(hGm i).comp hEm
  refine ⟨fun x=>truncateAbsolutePrefix V (s+u) (G x.1.2 (E x)),
    (measurable_truncateAbsolutePrefix V _).comp hG,?_⟩
  intro i
  filter_upwards [hfe,(N21_3.rayLaw_planeLaw p hp).2.1] with e he hg
  have hc : e∈planeCont := ⟨continuous_of_generated hg.1,hg.2.1⟩
  have hEh : E ((encodePlanePast (e.past s),i),(e.inward s).past u)=e.past (s+u) := by
    change (f (encodePlanePast (e.past s),encodePast (e.inward s) u)).2.1=_
    rw [he]
    rfl
  rw [hEh,hGe i e hc]
  let e' := anchoredRay s i e
  have hc' : e'∈planeCont := liftRay_cont hc _
  have hgeom : ∀ t,e'.η t=e.η t := fun _=>rfl
  have hHit : ∃ t,e'.η t∉points V := generated_has_exit (e:=e) hg.1 hV0 hVb
  obtain ⟨hT,hStop⟩ := exitRay_stopped_of_hit hV0 hc'.1.2 (show Tendsto e'.η atBot (𝓝 0) from (hg.1 0).1) hHit
  have hHit' : e'.η (e'.exitTime V)∉points V := by
    have hh := hStop.1
    rw [hT] at hh
    simpa [PlaneRay.exitRay,PlaneRay.absolute] using hh
  have hBefore : ∀ t< e'.exitTime V,e'.η t∈points V := by
    intro t ht
    have hh := hStop.2.1 t (hT.symm ▸ ht)
    simpa [PlaneRay.exitRay,PlaneRay.absolute,min_eq_right ht.le] using hh
  exact truncateAbsolutePrefix_eq hc' hHit' hBefore _

end IGBlueprint.Lib.N24_3
