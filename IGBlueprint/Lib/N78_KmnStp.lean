import IGBlueprint.Lib.N4_1StopFacts
import IGBlueprint.Lib.PathLimitMeas
import IGBlueprint.Lib.N51_4FinThr
import IGBlueprint.Lib.N5_2

/-!
# Node 78.1, sub-part E0: stopping a stage on a closed set

`stop_limit_all`: the paths stopped at the first visit of a closed set, or at an announcing time, converge, and the
limit has the stopped path of the stage. This is `N4_1.stop_limit` without the hypothesis that a path which lives
forever visits the set. `mem_through`: the points before the first visit are on the stopped path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N78_Kmn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.PathMeasurable
open IGBlueprint.Lib.N4_1 IGBlueprint.Lib.N4_1Cut

attribute [local instance] sphMetric sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

theorem path_stopped {a : Stage} (ℓ : ℝ≥0) : (stopSt (stopF a.η ℓ) ℓ).path = (RootData.stopped a ℓ).path :=
  path_congr rfl rfl

theorem stop_limit_all {Ω : Type} {u : ℝ≥0 → Ω → Sph} {ω : Ω} {a : Stage} (ha : a.generated)
    (hu : ∀ t, u t ω = pt (a.η t)) {E : Set Sph} (hE : IsClosed E)
    {R : ℕ → Ω → ℝ≥0∞} (hRl : ∀ n, R n ω < a.life) (hRn : ∀ n, R n ω ≤ n)
    (hRt : Tendsto (fun n => R n ω) atTop (𝓝 a.life)) :
    ∃ Q : Curve, Tendsto (fun n => (stopSt (stopF a.η (lev u E R n ω)) (lev u E R n ω)).path)
      atTop (𝓝 Q) ∧ Q.through E = a.path.through E := by
  by_cases h : a.life = ⊤ → ∃ t : ℝ≥0, pt (a.η t) ∈ E
  · exact stop_limit ha hu hE h hRl hRn hRt
  push Not at h
  obtain ⟨hl, hno⟩ := h
  have hlev : ∀ n, ((lev u E R n ω : ℝ≥0) : ℝ≥0∞) = R n ω := by
    intro n
    unfold lev
    rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
    refine min_eq_right ?_
    have hex : ¬ ∃ j ∈ Icc (0 : ℝ≥0) n, u j ω ∈ E := fun ⟨j, _, hj⟩ => hno j (by rwa [← hu])
    rw [hittingBtwn, ite_eq_right hex]
    exact hRn n
  have hg := good_of_generated ha
  refine ⟨a.path, ?_, rfl⟩
  have h1 := PathLimitMeas.tendsto_raw_stopped hg (fun t ht => ha.2.2.1 t ht) (s := fun n => lev u E R n ω)
    (by simp only [hlev]; exact hRt)
  have h2 := (continuous_ofRaw.tendsto (raw a)).comp h1
  rw [path_eq_raw hg]
  refine h2.congr fun n => ?_
  rw [path_stopped, path_eq_raw (PathLimitMeas.stopped_good hg.1 _)]
  rfl

theorem mem_through {a : Stage} (ha : a.generated) {E : Set Sph} {t : ℝ≥0}
    (h : ∀ r < t, pt (a.η r) ∉ E) : pt (a.η t) ∈ (a.path.through E).trace := by
  have hF : ContinuousOn a.fromTime (Icc 0 1) := fromTime_continuousOn_good (good_of_generated ha)
  have hm := N51_4Fin.fst1_mem (F := a.fromTime) (A := E)
  set v := N51_4Fin.fst1 a.fromTime E with hv
  have hG : ContinuousOn (fun s => a.fromTime (v * s)) unitInterval :=
    hF.comp (by fun_prop) fun s hs => ⟨mul_nonneg hm.1 hs.1, N51_4Fin.unit_mul hm.2 hs⟩
  have e : (a.path.through E).trace = (fun s => a.fromTime (v * s)) '' unitInterval := by
    rw [show a.path = Curve.ofFun a.fromTime from rfl, N51_4Fin.through_ofFun hF, N5_2.trace_ofFun hG]
  rw [e]
  have h1 : (0 : ℝ) < 1 + t := by positivity
  set u : ℝ := t / (1 + t) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one h1]; linarith
  have hFu : a.fromTime u = pt (a.η t) := by
    unfold Stage.fromTime
    rw [ite_eq_left hu1]
    congr 2
    rw [show u / (1 - u) = (t : ℝ) by rw [hu]; field_simp; ring, Real.toNNReal_coe]
  have huv : u ≤ v := by
    refine le_csInf (insert_nonempty _ _) ?_
    rintro s (rfl | ⟨hs, hsE⟩)
    · exact hu1.le
    by_contra hc
    have hsu : s < u := not_le.1 hc
    have hs1 : s < 1 := hsu.trans hu1
    have h2 : a.fromTime s = pt (a.η (s / (1 - s)).toNNReal) := by
      unfold Stage.fromTime
      rw [ite_eq_left hs1]
    refine h (s / (1 - s)).toNNReal ?_ (h2 ▸ hsE)
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (div_nonneg hs.1 (by linarith)), div_lt_iff₀ (by linarith)]
    rw [hu, lt_div_iff₀ h1] at hsu
    linarith
  rcases hu0.eq_or_lt with h0 | h0
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp only [mul_zero]; rw [← hFu, ← h0]⟩
  · have hv0 : 0 < v := h0.trans_le huv
    refine ⟨u / v, ⟨by positivity, (div_le_one hv0).2 huv⟩, ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hv0.ne', hFu]

end IGBlueprint.Lib.N78_Kmn
