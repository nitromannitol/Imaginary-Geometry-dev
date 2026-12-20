import IGBlueprint.Lib.N21_3VisibleTransfer
import IGBlueprint.Lib.N21_3Meas

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real NNReal Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2 N20_0

abbrev WholeRec := ℝ × (ℝ → ℂ × ℝ × ℂ) × CircleWord

def driverAtRecord (z : WholeRec) (u : ℝ) :=
  (z.2.1 0).1.arg+if 0≤u then liftInc (fun v=>(z.2.1 v).1) 0 u else -liftInc (fun v=>(z.2.1 v).1) u (-u)

theorem measurable_driverAtRecord (u : ℝ) : Measurable (fun z=>driverAtRecord z u) := by
  have hP (v : ℝ) : Measurable (fun z : WholeRec=>z.2.1 v) :=
    (measurable_pi_apply v).comp measurable_snd.fst
  have hG : Measurable (fun z : WholeRec=>fun v : ℝ=>((z.2.1 v).1,(z.2.1 v).2.2)) :=
    Measurable.of_eval fun v=>(hP v).fst.prodMk (hP v).snd.snd
  unfold driverAtRecord
  apply (Complex.measurable_arg.comp (hP 0).fst).add
  split_ifs
  · have h := (measurable_liftInc 0 u).comp hG
    change Measurable (fun z : WholeRec=>liftInc (fun w=>(z.2.1 w).1) 0 u) at h
    exact h
  · have h := (measurable_liftInc u (-u)).comp hG
    change Measurable (fun z : WholeRec=>liftInc (fun w=>(z.2.1 w).1) u (-u)) at h
    exact h.neg

theorem driverAtRecord_eq {e : PlaneRay} (he : e.normalized) (hU : Continuous e.U)
    {t u : ℝ} (ht : 0≤t) (hu : u≤t) (ρ : ℝ) :
    driverAtRecord (e.record ρ t) u=e.U u := by
  have hc : Continuous (fun v=>e.U (min v t)) := hU.comp (continuous_id.min continuous_const)
  unfold driverAtRecord
  change (cis (e.U (min 0 t))).arg+(if 0≤u then liftInc (fun v=>cis (e.U (min v t))) 0 u else
    -liftInc (fun v=>cis (e.U (min v t))) u (-u))=_
  rw [min_eq_left ht,show (cis (e.U 0)).arg=e.U 0 from he.symm]
  split_ifs with h
  · rw [liftInc_eq hc 0 h,zero_add,min_eq_left ht,min_eq_left hu]
    ring
  · rw [liftInc_eq hc u (neg_nonneg.2 (le_of_not_ge h)),add_neg_cancel,min_eq_left ht,min_eq_left hu]
    ring

def allVisibleRecords (p : Seed) (x : PlanePair p) (n : ℕ) := VisibleRecord p n x

theorem measurable_allVisibleRecords (p : Seed) : Measurable (allVisibleRecords p) :=
  Measurable.of_eval fun n=>measurable_visibleRecord p n

def decodeVisibleHistory (z : ℕ→WholeRec) : PlaneRay :=
  decodePlane (encodeRealPath (fun u=>driverAtRecord (z ⌈u⌉₊) u),
    encodeRealPath (fun u=>(z ⌈u⌉₊).2.1 u |>.2.1),
    encodeRealPath (fun u=>((z ⌈u⌉₊).2.1 u |>.2.2).re),
    encodeRealPath (fun u=>((z ⌈u⌉₊).2.1 u |>.2.2).im))

theorem measurable_decodeVisibleHistory : Measurable decodeVisibleHistory := by
  have hP (u : ℝ) : Measurable (fun z : ℕ→WholeRec=>(z ⌈u⌉₊).2.1 u) :=
    (measurable_pi_apply u).comp (measurable_snd.fst.comp (measurable_pi_apply _))
  unfold decodeVisibleHistory
  exact measurable_decodePlane.comp ((measurable_encodeRealPath.comp
    (Measurable.of_eval fun u=>(measurable_driverAtRecord u).comp (measurable_pi_apply _))).prodMk
    ((measurable_encodeRealPath.comp (Measurable.of_eval fun u=>(hP u).snd.fst)).prodMk
      ((measurable_encodeRealPath.comp (Measurable.of_eval fun u=>Complex.measurable_re.comp (hP u).snd.snd)).prodMk
        (measurable_encodeRealPath.comp (Measurable.of_eval fun u=>Complex.measurable_im.comp (hP u).snd.snd)))))

theorem decodeVisibleHistory_actual {p : Seed} {x : PlanePair p} (hx : x.1.admissible) :
    decodeVisibleHistory (allVisibleRecords p x)=visibleRay p x.1 := by
  let e := visibleRay p x.1
  have he : e∈planeCont := by
    have hc := admissible_cont hx
    by_cases hr : p.ρ=0
    · change visibleRay p x.1∈planeCont
      simp only [visibleRay,if_pos hr,PlaneRay.forget]
      exact ⟨hc.1,continuous_const⟩
    · simpa [e,visibleRay,hr] using hc
  have hn : e.normalized := by
    by_cases hr : p.ρ=0 <;> simpa [e,visibleRay,hr,PlaneRay.normalized,PlaneRay.forget] using hx.1
  have hD : (fun u=>driverAtRecord (allVisibleRecords p x ⌈u⌉₊) u)=e.U := by
    funext u
    exact driverAtRecord_eq hn he.1.1 (Nat.cast_nonneg _) (Nat.le_ceil u) p.ρ
  have hX : (fun u=>(allVisibleRecords p x ⌈u⌉₊).2.1 u |>.2.1)=e.X := by
    funext u
    change e.X (min u (⌈u⌉₊:ℝ))=e.X u
    rw [min_eq_left (Nat.le_ceil u)]
  have hη : (fun u=>(allVisibleRecords p x ⌈u⌉₊).2.1 u |>.2.2)=e.η := by
    funext u
    change e.η (min u (⌈u⌉₊:ℝ))=e.η u
    rw [min_eq_left (Nat.le_ceil u)]
  unfold decodeVisibleHistory
  rw [hD,hX]
  change decodePlane (encodeRealPath e.U,encodeRealPath e.X,
    encodeRealPath (fun u=>((fun u=>(allVisibleRecords p x ⌈u⌉₊).2.1 u |>.2.2) u).re),
    encodeRealPath (fun u=>((fun u=>(allVisibleRecords p x ⌈u⌉₊).2.1 u |>.2.2) u).im))=e
  rw [hη]
  exact decodePlane_encode he

end IGBlueprint.Lib.N21_3
