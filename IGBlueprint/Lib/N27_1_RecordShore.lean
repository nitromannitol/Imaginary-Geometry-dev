import IGBlueprint.Lib.N27_1Pieces
import IGBlueprint.Lib.N27_1_CutHelpers
import IGBlueprint.Lib.N27_1HullRead
import IGBlueprint.Lib.N20_0PlaneMeas
import IGBlueprint.Lib.N22_1RayMeas

/-! Node 27.1, piece 8.06: the seen shore is recorded at the cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open N22_1 InteractingSLE.GFF
open N25_2

namespace Items

attribute [local instance] N21_3.ncSigma N21_3.ncBorel

/-- The ray tail of a record, replaced by zero off the continuous records. -/
def tailOf (a : PlaneRay) (u : ℝ) : ℂ :=
  if Continuous a.U ∧ Continuous a.η then a.η u else 0

theorem continuous_tailOf (a : PlaneRay) : Continuous (tailOf a) := by
  by_cases h : Continuous a.U ∧ Continuous a.η
  · have he : tailOf a = a.η := funext fun u => if_pos h
    rw [he]
    exact h.2
  · have he : tailOf a = fun _ => (0 : ℂ) := funext fun u => if_neg h
    rw [he]
    exact continuous_const

theorem measurableSet_contRec :
    MeasurableSet {a : PlaneRay | Continuous a.U ∧ Continuous a.η} := by
  have h : Measurable fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η) :=
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp
      N20_0.measurable_planeTuple
  have h' := h (measurableSet_singleton true)
  have he : {a : PlaneRay | Continuous a.U ∧ Continuous a.η} =
      (fun a : PlaneRay => decide (Continuous a.U ∧ Continuous a.η)) ⁻¹' {true} := by
    ext a
    simp
  rw [he]
  exact h'

theorem measurable_tailShift :
    Measurable (fun q : ℝ × PlaneRay => fun u : ℝ => tailOf q.2 (u + q.1)) := by
  have hmw : ∀ w : ℝ, Measurable fun a : PlaneRay => tailOf a w := fun w =>
    Measurable.ite measurableSet_contRec (N24_5.measurable_rayη w) measurable_const
  have hj : StronglyMeasurable (Function.uncurry fun (w : ℝ) (a : PlaneRay) => tailOf a w) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (fun a => continuous_tailOf a) (fun w => (hmw w).stronglyMeasurable)
  refine measurable_pi_iff.2 fun u => ?_
  exact hj.measurable.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)

/-- The chart shore of a record, read from the stop time and the stopped ray. -/
theorem exists_shore_read (c : ℚ) :
    ∃ R : ℝ × PlaneRay → ℂ → ℂ, Measurable R ∧
      ∀ (U : Window) (b : PlaneRay) (T : ℝ), ExitReg U b T →
        shore b T c = R (T, b.absolute T) := by
  obtain ⟨F, hF, hFe⟩ := N23_1.exists_compact_chart
  let K (q : ℝ × PlaneRay) : TopologicalSpace.NonemptyCompacts ℂ :=
    N23_1.traceHullRead 0 (fun u : ℝ => tailOf q.2 (u + q.1))
  have hK : Measurable K := (N23_1.measurable_traceHullRead 0).comp measurable_tailShift
  refine ⟨fun q v => if v ∈ IGBlueprint.H then
    value (F (K q, Complex.exp (Complex.I * ((c:ℂ) + v)))) else 0, ?_, ?_⟩
  · refine measurable_pi_iff.2 fun v => ?_
    by_cases hv : v ∈ IGBlueprint.H
    · simp only [if_pos hv]
      exact N1_1.measurable_value.comp (hF.comp (hK.prodMk measurable_const))
    · simp only [if_neg hv]
      exact measurable_const
  · intro U b T h
    have hg := h.1.1
    have hUc : Continuous (b.absolute T).U :=
      hg.2.1.comp_continuous (continuous_const.min continuous_id)
        fun s => (min_le_left T s : min T s ≤ T)
    have hηc : Continuous (b.absolute T).η :=
      hg.2.2.1.comp_continuous (continuous_const.min continuous_id)
        fun s => (min_le_left T s : min T s ≤ T)
    have htail : (fun u : ℝ => tailOf (b.absolute T) (u + T)) = fun u => b.η (min T (u + T)) := by
      funext u
      exact if_pos ⟨hUc, hηc⟩
    let e : PlaneRay := ⟨fun _ => 0, fun _ => 0, fun u => b.η (min T (u + T))⟩
    have he : N21_3.GoodRay e := by
      refine ⟨?_, ?_⟩
      · exact hg.2.2.1.comp_continuous
          (continuous_const.min (continuous_id.add continuous_const))
          fun s => (min_le_left T (s + T) : min T (s + T) ≤ T)
      · have h1 : Tendsto (fun u : ℝ => min T (u + T)) atBot atBot := by
          have h2 : Tendsto (fun u : ℝ => u + T) atBot atBot :=
            tendsto_atBot_add_const_right _ T tendsto_id
          exact tendsto_atBot_mono (fun u => min_le_right _ _) h2
        exact hg.1.comp h1
    have htr : e.trace 0 = b.trace T := by
      unfold PlaneRay.trace
      congr 1
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hu' : u + T ≤ T := by
          have : u ≤ 0 := hu
          linarith
        refine ⟨u + T, hu', ?_⟩
        show b.η (u + T) = b.η (min T (u + T))
        rw [min_eq_right hu']
      · rintro ⟨w, hw, rfl⟩
        have hw' : w ≤ T := hw
        refine ⟨w - T, show w - T ≤ 0 by linarith, ?_⟩
        show b.η (min T (w - T + T)) = b.η w
        rw [sub_add_cancel, min_eq_right hw']
    have hKe : (K (T, b.absolute T) : Set ℂ) = b.trace T := by
      show (N23_1.traceHullRead 0 (fun u : ℝ => tailOf (b.absolute T) (u + T)) : Set ℂ) = _
      rw [htail]
      exact (N23_1.traceHullRead_eq he 0).trans htr
    have hrec : reciprocalDisk (K (T, b.absolute T) : Set ℂ) T
        (exteriorInverse (K (T, b.absolute T) : Set ℂ) T) := by
      rw [hKe]
      exact (hg.2.2.2 T le_rfl).2.1.1
    have h0 : (0 : ℂ) ∈ (K (T, b.absolute T) : Set ℂ) := by
      rw [hKe]
      exact mem_insert _ _
    funext v
    unfold shore
    by_cases hv : v ∈ IGBlueprint.H
    · simp only [if_pos hv]
      have hz : Complex.exp (Complex.I * ((c:ℂ) + v)) ∈ closure D := by
        refine subset_closure ?_
        have him : 0 < v.im := hv
        rw [D, mem_ball_zero_iff, Complex.norm_exp]
        refine Real.exp_lt_one_iff.2 ?_
        simpa using him
      rw [hFe _ ⟨h0, T, hrec⟩ _ hz, N27_1.hullChart_eq hrec h0, hKe]
      rfl
    · simp only [if_neg hv]

theorem recordShore {U : Window} {k : ℝ} {m : ℂ → ℝ} {J : Measure (ExitPair U)}
    {t : PlaneRay → ℝ} {M₁ : ExitPair U → Fld U}
    (h : CutMean k m J t M₁) (c : ℚ) :
    Recorded J (cutG J t) (seenShore t c) := by
  obtain ⟨R, hR, hRe⟩ := exists_shore_read c
  refine recorded_of_oldObs h.2.2.1 hR ?_
  filter_upwards [h.2.2.2.2.1] with x hx
  exact hRe U x.1 (t x.1) hx

end Items
end IGBlueprint.Lib.N27_1.Q025
