import IGBlueprint.Lib.N29_1HistoryRead
import IGBlueprint.Lib.OneStrong
import IGBlueprint.Lib.N20_1T
import IGBlueprint.Lib.N29_2AnalyticRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal Classical

namespace IGBlueprint.Lib.N29_1
open IGBlueprint IGBlueprint.Lib

/-- The normalized driving angle of a recorded cut. -/
def historyW (h : History) (s : ℝ) : ℝ := -fracTurn (historyDriver h s)

def historyV (h : History) (s : ℝ) : ℝ := historyW h s - (h s).2.1

theorem measurable_historyW (s : ℝ) : Measurable fun h => historyW h s := by
  unfold historyW fracTurn
  exact (Complex.measurable_arg.comp (N21_2.continuous_cis.measurable.comp (measurable_historyDriver s))).neg

theorem measurable_historyV (s : ℝ) : Measurable fun h => historyV h s :=
  (measurable_historyW s).sub (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply s)))

theorem historyW_past {e : PlaneRay} (he : e.generated) (hN : e.normalized) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : historyW (e.past t) s = e.w s := by
  unfold historyW PlaneRay.w
  rw [historyDriver_past he hN hs hst]

theorem historyV_past {e : PlaneRay} (he : e.generated) (hN : e.normalized) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : historyV (e.past t) s = e.v s := by
  unfold historyV PlaneRay.v
  rw [historyW_past he hN hs hst]
  change e.w s-e.X (min s t) = e.w s-e.X s
  rw [min_eq_left hst]

/-- Read the whole continuous driving segment up to the later deterministic
cut, extending it constantly beyond the interval. -/
def historyTransition (s : ℝ) (T : ℝ≥0) (h : History) : C(ℝ≥0,ℝ) :=
  N20_1T.toC (fun u => historyW h s-(historyDriver h (s+((min u T : ℝ≥0) : ℝ))-historyDriver h s))

theorem measurable_historyTransition (s : ℝ) (T : ℝ≥0) : Measurable (historyTransition s T) := by
  unfold historyTransition
  exact N20_1T.measurable_toC.comp (Measurable.of_eval fun u =>
    (measurable_historyW s).sub ((measurable_historyDriver (s+(min u T : ℝ≥0))).sub (measurable_historyDriver s)))

theorem historyTransition_past {e : PlaneRay} (he : e.generated) (hN : e.normalized)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (T : ℝ≥0) (hT : s+(T : ℝ) = t)
    {u : ℝ≥0} (hu : u ≤ T) : historyTransition s T (e.past t) u = (e.inward s).W u := by
  have hst' (b : ℝ≥0) : s+((min b T : ℝ≥0) : ℝ) ≤ t := by rw [← hT]; linarith [show ((min b T : ℝ≥0) : ℝ) ≤ T from NNReal.coe_le_coe.2 (min_le_right b T)]
  have H (b : ℝ≥0) : historyDriver (e.past t) (s+((min b T : ℝ≥0) : ℝ)) = e.U (s+((min b T : ℝ≥0) : ℝ)) :=
    historyDriver_past he hN (by positivity) (hst' b)
  have hh : (fun b : ℝ≥0 => historyW (e.past t) s -
      (historyDriver (e.past t) (s+((min b T : ℝ≥0) : ℝ))-historyDriver (e.past t) s)) =
      fun b => e.w s-(e.U (s+((min b T : ℝ≥0) : ℝ))-e.U s) := by
    funext b
    rw [historyW_past he hN hs hst,historyDriver_past he hN hs hst,H b]
  have hc : Continuous (fun b : ℝ≥0 => e.w s-(e.U (s+((min b T : ℝ≥0) : ℝ))-e.U s)) :=
    continuous_const.sub (((N24_5.continuous_U_of_generated he).comp
      (continuous_const.add (NNReal.continuous_coe.comp (continuous_id.min continuous_const)))).sub continuous_const)
  unfold historyTransition
  rw [hh,N20_1T.toC_of_continuous hc]
  change e.w s-(e.U (s+((min u T : ℝ≥0) : ℝ))-e.U s) = _
  rw [min_eq_left hu]
  rfl

/-- Equality of drivers during the capacity interval identifies their inverse
radial maps at each interior point. -/
theorem radialInv_eqOn_driver {W W' : Angle} {T : ℝ≥0}
    (hW : ContinuousOn (fun r : ℝ => W r.toNNReal) (Icc 0 (T : ℝ)))
    (hW' : ContinuousOn (fun r : ℝ => W' r.toNNReal) (Icc 0 (T : ℝ)))
    (heq : ∀ u ≤ T, W u = W' u) : EqOn (radialInv W T) (radialInv W' T) D := by
  intro z hz
  obtain ⟨hy,hend⟩ := radialInv_spec hW hz
  obtain ⟨a,ha⟩ := hy
  have ha' : DiskSol W' T (radialInv W T z) a := by
    refine ⟨ha.1,ha.2.1,fun u hu => ?_⟩
    rw [← heq u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)]
    exact ha.2.2 u hu
  have hmap : radialMap W' T (radialInv W T z) = z := (radialMap_eq ha').trans ((radialMap_eq ha).symm.trans hend)
  calc
    radialInv W T z = radialInv W' T (radialMap W' T (radialInv W T z)) := (radialInv_radialMap ⟨a,ha'⟩).symm
    _ = _ := by rw [hmap]

/-- The inverse radial transition as a Borel function of the history. Its values
outside the open disk can be set to zero, since all tests are interior. -/
def historyInverse (s : ℝ) (T : ℝ≥0) (h : History) (z : ℂ) : ℂ :=
  if z ∈ D then radialInv (historyTransition s T h) T z else 0

theorem measurable_historyInverse (s : ℝ) (T : ℝ≥0) : Measurable (historyInverse s T) := by
  refine Measurable.of_eval fun z => ?_
  by_cases hz : z ∈ D
  · simp only [historyInverse,if_pos hz]
    exact ((N20_1T.continuous_radialInv_point T (mem_ball_zero_iff.1 hz)).measurable).comp
      (measurable_historyTransition s T)
  · simp only [historyInverse,if_neg hz]
    exact measurable_const

theorem historyInverse_past {e : PlaneRay} (he : e.generated) (hN : e.normalized)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (T : ℝ≥0) (hT : s+(T : ℝ) = t) :
    EqOn (historyInverse s T (e.past t)) (radialInv (e.inward s).W T) D := by
  let W := historyTransition s T (e.past t)
  have hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T : ℝ)) :=
    (W.continuous.comp continuous_real_toNNReal).continuousOn
  have hW' : ContinuousOn (fun u : ℝ => (e.inward s).W u.toNNReal) (Icc 0 (T : ℝ)) := by
    change ContinuousOn (fun u : ℝ => e.w s-(e.U (s+(u.toNNReal : ℝ))-e.U s)) _
    exact (continuous_const.sub (((N24_5.continuous_U_of_generated he).comp
      (continuous_const.add (NNReal.continuous_coe.comp continuous_real_toNNReal))).sub continuous_const)).continuousOn
  have h := radialInv_eqOn_driver hW hW' (fun u hu => historyTransition_past he hN hs hst T hT hu)
  intro z hz
  simp only [historyInverse,if_pos hz]
  exact h hz

end IGBlueprint.Lib.N29_1
