import IGBlueprint.Lib.N47_3FinRun
import IGBlueprint.Lib.N42_1FinTest

/-!
# Node 72.8, `CutSample`: the first hit after a fixed time

`tq q A`: the first time from `q` on at which the image of the strand under the chart of the log is in the closed set `A`. It is a test which is decided by the past, for all
logs and stages. `tq_le_iff`: for the strands of a walk it is the first hit after the time `q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Tcs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N47_3Fin

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The first hit of `A` from the time `q` on. -/
def tq (q : ℝ≥0) (A : Set Sph) (l : WordLog) (X : Stage) : ℝ≥0∞ := q + robT A (logG id l) fun r => X.η (q + r)

theorem measurable_tq (q : ℝ≥0) (A : Set Sph) : Measurable (Function.uncurry (tq q A)) := by
  have h1 : Measurable fun p : WordLog × Stage => robT A (logG id p.1) fun r => p.2.η (q + r) :=
    measurable_robT (F := fun p : WordLog × Stage => logG id p.1) (Z := fun p r => p.2.η (q + r))
      (fun z => (measurable_logG continuousOn_id z).comp measurable_fst) (fun p => continuous_logG continuousOn_id _)
      fun t => (PathMeasurable.measurable_eta_at _).comp measurable_snd
  exact (measurable_const (a := (q : ℝ≥0∞))).add h1

theorem measurable_tqc {Ω : Type*} [MeasurableSpace Ω] (q : ℝ≥0) (A : Set Sph) {f : Ω → WordLog} {g : Ω → Stage} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => tq q A (f ω) (g ω) := by
  have h1 : Measurable fun ω => robT A (logG id (f ω)) fun r => (g ω).η (q + r) :=
    measurable_robT (F := fun ω => logG id (f ω)) (Z := fun ω r => (g ω).η (q + r))
      (fun z => (measurable_logG continuousOn_id z).comp hf) (fun p => continuous_logG continuousOn_id _)
      fun t => (PathMeasurable.measurable_eta_at _).comp hg
  exact (measurable_const (a := (q : ℝ≥0∞))).add h1

theorem add_le_coe {q t : ℝ≥0} {r : ℝ≥0∞} : (q : ℝ≥0∞) + r ≤ t ↔ q ≤ t ∧ r ≤ (t - q : ℝ≥0) := by
  constructor
  · intro h
    have h1 : q ≤ t := ENNReal.coe_le_coe.1 (le_self_add.trans h)
    refine ⟨h1, ?_⟩
    rw [ENNReal.coe_sub]
    exact ENNReal.le_sub_of_add_le_left ENNReal.coe_ne_top h
  · rintro ⟨h1, h2⟩
    refine (add_le_add_right h2 _).trans ?_
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le h1]

theorem meas_tq (q : ℝ≥0) (A : Set Sph) (l : WordLog) : Measurable (tq q A l) := by
  have h1 : Measurable fun X : Stage => robT A (logG id l) fun r => X.η (q + r) :=
    measurable_robT (F := fun _ : Stage => logG id l) (Z := fun X r => X.η (q + r))
      (fun z => measurable_const) (fun p => continuous_logG continuousOn_id _) fun t => PathMeasurable.measurable_eta_at _
  exact (measurable_const (a := (q : ℝ≥0∞))).add h1

theorem read_tq (q : ℝ≥0) (A : Set Sph) (l : WordLog) (a c : Stage) (t : ℝ≥0) (h : ∀ s ≤ t, a.η s = c.η s) : tq q A l a ≤ t ↔ tq q A l c ≤ t := by
  unfold tq
  rw [add_le_coe, add_le_coe]
  refine and_congr_right fun hq => robT_congr (continuous_logG continuousOn_id l) fun s hs => h _ ?_
  calc q + s ≤ q + (t - q) := by gcongr
    _ = t := add_tsub_cancel_of_le hq

theorem eta_of_read {a c : Stage} {t : ℝ≥0} (h : Stage.readAt a t = c.readAt t) {s : ℝ≥0} (hs : s ≤ t) : a.η s = c.η s := by
  have h1 : a.η ∘ min t = c.η ∘ min t := congrArg (fun p => p.2.2.1) h
  have h2 := congrFun h1 s
  simpa [min_eq_right hs] using h2

theorem ownT_tq (q : ℝ≥0) (A : Set Sph) (l : WordLog) : OwnT (tq q A l) where
  meas := meas_tq q A l
  read a c t h := read_tq q A l a c t fun _ hs => eta_of_read h hs

variable {k : ℝ} {b : Steps} {u : BoundaryPlan} {h : HField} {v : Word} {X : Stage} {A : Set Sph} {q t : ℝ≥0}

/-- **For a strand of a walk it is the first hit after the time `q`.** -/
theorem tq_le_iff (P : Path k b u h) {n : ℕ} (hd : (Outward.atStage k b u h n).state.done = false) (hX : Reg v X) (hA : IsClosed A) (ht : (t : ℝ≥0∞) ≤ X.life) :
    tq q A (Outward.atStage k b u h n).log X ≤ t ↔ ∃ s ∈ Icc q t, (Outward.atStage k b u h n).state.chart (pt (X.η s)) ∈ A := by
  set c := Outward.atStage k b u h n with hc
  have hg := ((P.st n).live hd).1.geo
  unfold tq
  rw [add_le_coe]
  constructor
  · rintro ⟨h1, h2⟩
    rw [robT_le (continuous_logG continuousOn_id _), hitBy_congr (Y := fun r => X.η (min t (q + r))) (fun s hs => ?_),
      hitBy_iff (Γ := fun z => c.state.chart (pt z)) hA ?_ ?_ ?_ ?_] at h2
    · obtain ⟨s, hs, h3⟩ := h2
      have h4 : q + s ≤ t := (add_le_add_right hs q).trans_eq (add_tsub_cancel_of_le h1)
      rw [min_eq_right h4] at h3
      exact ⟨q + s, ⟨le_self_add, h4⟩, h3⟩
    · exact hg.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => N4_5.pt_mem_closure_half hz
    · exact fun z => by unfold logG; exact mv_run P n hd z
    · exact hX.cont.comp (continuous_const.min (continuous_const.add continuous_id))
    · exact fun r => hX.gen.2.1 _ ((ENNReal.coe_le_coe.2 (min_le_left _ _)).trans ht)
    · rw [min_eq_right ((add_le_add_right hs q).trans_eq (add_tsub_cancel_of_le h1))]
  · rintro ⟨s, ⟨h1, h2⟩, h3⟩
    refine ⟨h1.trans h2, ?_⟩
    rw [robT_le (continuous_logG continuousOn_id _), hitBy_congr (Y := fun r => X.η (min t (q + r))) (fun s hs => ?_),
      hitBy_iff (Γ := fun z => c.state.chart (pt z)) hA ?_ ?_ ?_ ?_]
    · refine ⟨s - q, tsub_le_tsub_right h2 q, ?_⟩
      show c.state.chart (pt (X.η (min t (q + (s - q))))) ∈ A
      rw [add_tsub_cancel_of_le h1, min_eq_right h2]; exact h3
    · exact hg.cont.comp OnePoint.continuous_coe.continuousOn fun z hz => N4_5.pt_mem_closure_half hz
    · exact fun z => by unfold logG; exact mv_run P n hd z
    · exact hX.cont.comp (continuous_const.min (continuous_const.add continuous_id))
    · exact fun r => hX.gen.2.1 _ ((ENNReal.coe_le_coe.2 (min_le_left _ _)).trans ht)
    · rw [min_eq_right ((add_le_add_right hs q).trans_eq (add_tsub_cancel_of_le (h1.trans h2)))]

/-- The first hit at a given time. -/
theorem tq_eq (P : Path k b u h) {n : ℕ} (hd : (Outward.atStage k b u h n).state.done = false) (hX : Reg v X) (hA : IsClosed A) (ht : (t : ℝ≥0∞) ≤ X.life) (hq : q ≤ t)
    (h1 : (Outward.atStage k b u h n).state.chart (pt (X.η t)) ∈ A)
    (h2 : ∀ s, q ≤ s → s < t → (Outward.atStage k b u h n).state.chart (pt (X.η s)) ∉ A) : tq q A (Outward.atStage k b u h n).log X = t := by
  refine le_antisymm ((tq_le_iff P hd hX hA ht).2 ⟨t, ⟨hq, le_rfl⟩, h1⟩) (not_lt.1 fun hlt => ?_)
  have hne := ne_top_of_lt hlt
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ≥0∞) = tq q A (Outward.atStage k b u h n).log X := ⟨_, ENNReal.coe_toNNReal hne⟩
  rw [← hr] at hlt
  have hrt := ENNReal.coe_lt_coe.1 hlt
  obtain ⟨s, hs, h3⟩ := (tq_le_iff (t := r) P hd hX hA ((ENNReal.coe_le_coe.2 hrt.le).trans ht)).1 hr.ge
  exact h2 s hs.1 (hs.2.trans_lt hrt) h3

end IGBlueprint.Lib.N72_8Fin.Tcs
