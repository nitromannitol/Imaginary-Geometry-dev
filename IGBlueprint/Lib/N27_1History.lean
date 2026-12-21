import IGBlueprint.Arrivals
import IGBlueprint.Lib.N22_1AbsoluteRead
import IGBlueprint.Lib.N21_3CutNoise
import IGBlueprint.Lib.N22_1MarkedRecord
import IGBlueprint.Lib.N22_1LiftGeometry
import IGBlueprint.Lib.N22_1ExitRead
import IGBlueprint.Lib.N22_1Posterior

/-! Node 27.1 (board draft, igc-c2), S-d input h′: a jointly measurable reading of the ray history.
For a bounded window the history has no index shift. On admissible rays `planeContinuous` is the
identity, so the history at time `t` agrees with the Borel reading
`(r, t) ↦ (i ↦ (planeContinuous (r i)).absolute t)`, which `N22_1.measurable_absolute_cont` makes
jointly measurable. This is the `h′` of `exists_factor_of_recovers`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

theorem planeRay_addIndex_zero (e : PlaneRay) : e.addIndex 0 = e := by
  cases e
  simp [PlaneRay.addIndex]

/-- The Borel history reading. -/
def historyRead (q : Ray × ℝ) : ℕ → PlaneRay :=
  fun i => (N20_0.planeContinuous (q.1 i)).absolute q.2

theorem measurable_historyRead : Measurable historyRead :=
  Measurable.of_eval fun i =>
    N22_1.measurable_absolute_cont (R := fun q : Ray × ℝ => N20_0.planeContinuous (q.1 i))
      (N20_0.measurable_planeContinuous.comp ((measurable_pi_apply i).comp measurable_fst))
      (fun q => N20_0.planeContinuous_cont _) measurable_snd

/-- On a bounded window and admissible rays, the history is the Borel reading. -/
theorem history_eq_historyRead {U : Window} (hU : U ≠ ⊤) {r : Ray}
    (hr : ∀ i, (r i).admissible) (t : ℝ) : Ray.history U r t = historyRead (r, t) := by
  funext i
  simp only [Ray.history, if_neg hU, neg_zero, planeRay_addIndex_zero, historyRead,
    N21_3.planeContinuous_eq_of_admissible (hr i)]

theorem absolute_mem_planeCont {e : PlaneRay} (hc : e ∈ N20_0.planeCont) (t : ℝ) :
    e.absolute t ∈ N20_0.planeCont :=
  ⟨⟨hc.1.1.comp (continuous_const.min continuous_id), hc.1.2.comp (continuous_const.min continuous_id)⟩,
    hc.2.comp (continuous_const.min continuous_id)⟩

/-- The index shift of the history, read in a Borel way: for the whole plane, the bank index of ray
0 at the clock `min t (exit from the first exhaustion window)`. -/
def historyShift (U : Window) (q : Ray × ℝ) : ℤ :=
  if U = ⊤ then
    N22_1.historyIndex (min q.2 ((N20_0.planeContinuous (q.1 0)).exitTime (exhauster U 0)), q.1 0)
  else 0

/-- The Borel history reading for any window. -/
def historyReadW (U : Window) (q : Ray × ℝ) : ℕ → PlaneRay :=
  fun i => ((N20_0.planeContinuous (q.1 i)).absolute q.2).addIndex (-historyShift U q)

theorem measurable_historyShift (U : Window) : Measurable (historyShift U) := by
  by_cases hU : U = ⊤
  · have h0 : Measurable fun q : Ray × ℝ => q.1 0 := (measurable_pi_apply 0).comp measurable_fst
    have hm : Measurable fun q : Ray × ℝ =>
        N22_1.historyIndex (min q.2 ((N20_0.planeContinuous (q.1 0)).exitTime (exhauster U 0)), q.1 0) :=
      N22_1.measurable_historyIndex.comp
        ((measurable_snd.min ((N22_1.measurable_exitTime_version (exhauster U 0)).comp h0)).prodMk h0)
    have e : historyShift U = fun q : Ray × ℝ =>
        N22_1.historyIndex (min q.2 ((N20_0.planeContinuous (q.1 0)).exitTime (exhauster U 0)), q.1 0) := by
      funext q
      simp only [historyShift, if_pos hU]
    rw [e]
    exact hm
  · have e : historyShift U = fun _ => 0 := by
      funext q
      simp only [historyShift, if_neg hU]
    rw [e]
    exact measurable_const

theorem measurable_historyReadW (U : Window) : Measurable (historyReadW U) :=
  Measurable.of_eval fun i =>
    (N22_1.measurable_liftRay
      (E := fun q : Ray × ℝ => (N20_0.planeContinuous (q.1 i)).absolute q.2)
      (N22_1.measurable_absolute_cont (R := fun q : Ray × ℝ => N20_0.planeContinuous (q.1 i))
        (N20_0.measurable_planeContinuous.comp ((measurable_pi_apply i).comp measurable_fst))
        (fun q => N20_0.planeContinuous_cont _) measurable_snd)
      (fun q => absolute_mem_planeCont (N20_0.planeContinuous_cont _) _)
      ((measurable_of_countable fun n : ℤ => -n).comp (measurable_historyShift U)) :)

theorem planeContinuous_eq_of_mem {e : PlaneRay} (he : e ∈ N20_0.planeCont) :
    N20_0.planeContinuous e = e :=
  if_pos he

/-- On continuous rays the history is the Borel reading, for any window. -/
theorem history_eq_historyReadW (U : Window) {r : Ray} (hr : ∀ i, r i ∈ N20_0.planeCont) (t : ℝ) :
    Ray.history U r t = historyReadW U (r, t) := by
  funext i
  by_cases hU : U = ⊤
  · simp only [Ray.history, Ray.endTime, historyReadW, historyShift, if_pos hU, N22_1.historyIndex,
      planeContinuous_eq_of_mem (hr _)]
  · simp only [Ray.history, historyReadW, historyShift, if_neg hU, planeContinuous_eq_of_mem (hr _)]

/-- Under a law whose ray coordinates are exit laws (as in `Maximal`), every ray is continuous a.s.
This discharges the hypothesis of `history_eq_historyReadW` (via `N22_1.exit_continuous`). -/
theorem ae_planeCont_of_exitLaws {U : Window} {J : Measure (MaxPair U)} {p : Seed} {m : ℂ → ℝ}
    {V : ℕ → Window} (hlaw : ∀ i, HasLawOn J (fun x => (x.1 i, x.2)) (exitJoint p m (V i) U))
    (hspec : ∀ i, ExitPrescription p m (V i) (exitJoint p m (V i) U)) :
    ∀ᵐ x ∂J, ∀ i, x.1 i ∈ N20_0.planeCont := by
  rw [ae_all_iff]
  intro i
  have h := N22_1.exit_continuous (hspec i)
  rw [← (hlaw i).2] at h
  exact ae_of_ae_map (hlaw i).1 (p := fun z : ExitPair U => z.1 ∈ N20_0.planeCont) h

end IGBlueprint.Lib.N27_1
