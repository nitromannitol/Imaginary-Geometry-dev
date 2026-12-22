import IGBlueprint.Lib.N40_2RepGood
import IGBlueprint.Lib.N20_1Z

/-!
# Node 40.2, repaired form: the time of the next change on the radial path

`stopT`: the time after a state at which the next change occurs, cut off at `n`. It is measurable in the state and the
path, and for a fixed state it is a stopping time of the radial path: whether the change occurs before the time `s+v` is
read from the ray stopped at `s+v`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N20_0 (exteriorTipM)
open IGBlueprint.Lib.N21_2Fin (radC)

variable {S : List (ℝ × ℤ)} {j : ℕ} {y : St} {e : PlaneRay} {d : Radial}

/-- The stop `T` is read by `h` on the set `E`. -/
structure Reads (T : PlaneStop) (h : Instructions × Crd → ℝ) (E : Set (Instructions × Crd)) : Prop where
  mh : Measurable h
  mE : MeasurableSet E
  read : ∀ l e, e ∈ N22_1Fin.Good → ∀ s, T l e = some s ↔ (l, crd e) ∈ E ∧ h (l, crd e) = s

/-- The coordinates stopped at the time `v` after the state. -/
def froC (j : ℕ) (y : St) (d : Radial) (v : ℝ≥0) : Crd :=
  (froU y d v, froX j y d v, fun r => exteriorTipM (froU y d v) (min r (y.2.2.1 + v)))

/-- The set of the states whose next change is at most `v` after the state. -/
def early (h : Instructions × Crd → ℝ) (E : Set (Instructions × Crd)) (j : ℕ) (y : St) (d : Radial) (v : ℝ≥0) : Prop :=
  (y.2.2.2.1, froC j y d v) ∈ E ∧ h (y.2.2.2.1, froC j y d v) ≤ y.2.2.1 + v

theorem froC_eq (h : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) (v : ℝ≥0) :
    froC j y d v = crd ((glued j e y.2.2.1 d).absolute (y.2.2.1 + v)) := by
  have h1 := h.next hj hd 0 0 v
  have hU : froU y d v = (glued j e y.2.2.1 d).U ∘ min (y.2.2.1 + v) := by
    funext t; rw [Function.comp_apply, min_comm]; exact h1.U t
  have hX : froX j y d v = (glued j e y.2.2.1 d).X ∘ min (y.2.2.1 + v) := by
    funext t; rw [Function.comp_apply, min_comm]; exact h1.X t
  refine Prod.ext hU (Prod.ext hX (funext fun t => ?_))
  show exteriorTipM (froU y d v) (min t (y.2.2.1 + v)) = (glued j e y.2.2.1 d).η (min (y.2.2.1 + v) t)
  have hg := h.glued_gen hd
  have hc := N20_0.continuous_of_generated hg
  rw [min_comm (y.2.2.1 + (v:ℝ)) t]
  refine N20_0.exteriorTipM_of_prefix hg ?_ fun r hr => ?_
  · rw [hU]; exact hc.1.comp (continuous_const.min continuous_id)
  · rw [hU, Function.comp_apply, min_eq_right (hr.trans (min_le_right _ _))]

theorem good_absolute (h : e ∈ N22_1Fin.Good) (t : ℝ) : e.absolute t ∈ N22_1Fin.Good :=
  ⟨h.1.comp (continuous_const.min continuous_id), h.2.1.comp (continuous_const.min continuous_id),
    h.2.2.comp (continuous_const.min continuous_id)⟩

theorem past_absolute (e : PlaneRay) (t : ℝ) : (e.absolute t).past t = e.past t := by
  funext s
  show (cis (e.U (min t (min s t))), e.X (min t (min s t)), e.η (min t (min s t))) = _
  rw [min_eq_right (min_le_right s t)]; rfl

variable {T : PlaneStop} {h : Instructions × Crd → ℝ} {E : Set (Instructions × Crd)}

theorem byTime_iff (hR : Reads T h E) (l : Instructions) (he : e ∈ N22_1Fin.Good) (t : ℝ) :
    T.byTime l e t ↔ (l, crd e) ∈ E ∧ h (l, crd e) ≤ t := by
  constructor
  · rintro ⟨s, hs, h1⟩
    obtain ⟨h2, h3⟩ := (hR.read l e he s).1 h1
    exact ⟨h2, h3 ▸ hs⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h2, (hR.read l e he _).2 ⟨h1, rfl⟩⟩

theorem early_iff (hT : T.valid) (hR : Reads T h E) (hy : Held S j y e) (hj : j < S.length)
    (hd : From S j y.2.2.2.2 d) (v : ℝ≥0) :
    early h E j y d v ↔ T.byTime y.2.2.2.1 (glued j e y.2.2.1 d) (y.2.2.1 + v) := by
  have hc := hy.glued_cont hj hd
  unfold early
  rw [froC_eq hy hj hd, ← byTime_iff hR _ (good_absolute hc _)]
  exact hT.2.2 _ _ _ _ (past_absolute _ _)

open Classical in
/-- The time after the state `y` of the next change, cut off at `n`. -/
def stopT (h : Instructions × Crd → ℝ) (E : Set (Instructions × Crd)) (j n : ℕ) (y : St) (d : Radial) : ℝ≥0 :=
  let x := (y.2.2.2.1, extC j y d)
  if x ∈ E ∧ y.2.2.1 < h x ∧ h x ≤ y.2.2.1 + n then (h x - y.2.2.1).toNNReal else n

theorem measurable_stopT {Ω : Type} [MeasurableSpace Ω] (hR : Reads T h E) (n : ℕ) {Y : Ω → St} {D : Ω → Radial}
    (hY : Measurable Y) (hD : Measurable D) : Measurable fun ω => stopT h E j n (Y ω) (radC (D ω)) := by
  classical
  have hx : Measurable fun ω => ((Y ω).2.2.2.1, extC j (Y ω) (radC (D ω))) :=
    hY.snd.snd.snd.fst.prodMk (measurable_extC j hY hD)
  have hh := hR.mh.comp hx
  have hs : Measurable fun ω => (Y ω).2.2.1 := hY.snd.snd.fst
  exact Measurable.ite ((hx hR.mE).inter ((measurableSet_lt hs hh).inter (measurableSet_le hh (hs.add_const _))))
    (hh.sub hs).real_toNNReal measurable_const

theorem stopT_le (n : ℕ) (y : St) (d : Radial) : stopT h E j n y d ≤ n := by
  unfold stopT
  dsimp only
  split_ifs with h1
  · rw [Real.toNNReal_le_iff_le_coe]
    have := h1.2.2
    push_cast; linarith
  · exact le_rfl

/-- At a change the cut off time is the time of the change. -/
theorem stopT_eq (hR : Reads T h E) (hy : Held S j y e) (hj : j < S.length) (hd : From S j y.2.2.2.2 d) {n : ℕ} {t : ℝ}
    (ht : T y.2.2.2.1 (glued j e y.2.2.1 d) = some t) (h1 : y.2.2.1 < t) (h2 : t ≤ y.2.2.1 + n) :
    y.2.2.1 + (stopT h E j n y d : ℝ) = t := by
  obtain ⟨h3, h4⟩ := (hR.read _ _ (hy.glued_cont hj hd) _).1 ht
  rw [← hy.extC_eq hd] at h3 h4
  unfold stopT
  dsimp only
  rw [ite_eq_left ⟨h3, by rw [h4]; exact h1, by rw [h4]; exact h2⟩, h4,
    Real.coe_toNNReal _ (by linarith)]
  ring

theorem stopT_le_iff (hT : T.valid) (hR : Reads T h E) (hy : Held S j y e) (hj : j < S.length)
    (hd : From S j y.2.2.2.2 d) {n : ℕ} {v : ℝ≥0} (hv : v < n) :
    stopT h E j n y d ≤ v ↔ early h E j y d v ∧ ¬ early h E j y d 0 := by
  have hc := hy.glued_cont hj hd
  rw [early_iff hT hR hy hj hd, early_iff hT hR hy hj hd, byTime_iff hR _ hc, byTime_iff hR _ hc,
    ← hy.extC_eq hd]
  unfold stopT
  dsimp only
  have hv' : (v : ℝ) < n := by exact_mod_cast hv
  split_ifs with h1
  · rw [Real.toNNReal_le_iff_le_coe]
    refine ⟨fun h2 => ⟨⟨h1.1, by linarith⟩, fun h3 => ?_⟩, fun h2 => by linarith [h2.1.2]⟩
    have := h3.2
    simp only [NNReal.coe_zero, add_zero] at this
    exact absurd h1.2.1 (not_lt.2 this)
  · refine ⟨fun h2 => absurd h2 (not_le.2 hv), fun h2 => absurd ⟨h2.1.1, ?_, by linarith [h2.1.2]⟩ h1⟩
    by_contra h3
    exact h2.2 ⟨h2.1.1, by simpa using not_lt.1 h3⟩

/-! ### The stop is read from the path before it -/

/-- The path before the time `t`, as raw data. -/
abbrev PastR := (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞

/-- The stopped coordinates from the past of the path. -/
def froP (j : ℕ) (y : St) (v : ℝ≥0) (z : PastR) : Crd :=
  let U := fun t => if t < y.2.2.1 then y.1 t else -z.1 (min (t - y.2.2.1).toNNReal v)
  (U, fun t => if t < y.2.2.1 then y.2.1 t else
      z.1 (min (t - y.2.2.1).toNNReal v) - z.2.1 j (min (t - y.2.2.1).toNNReal v),
    fun r => exteriorTipM U (min r (y.2.2.1 + v)))

theorem froP_past (y : St) (d : Radial) {v t : ℝ≥0} (hv : v ≤ t) : froP j y v (d.past t) = froC j y d v := by
  have h1 (x : ℝ≥0) : min t (min x v) = min x v := min_eq_right ((min_le_right _ _).trans hv)
  unfold froP froC froU froX Radial.past
  simp only [h1]

theorem measurable_froP (y : St) (v : ℝ≥0) : Measurable (froP j y v) := by
  have hU : Measurable fun z : PastR => (fun t => if t < y.2.2.1 then y.1 t else
      -z.1 (min (t - y.2.2.1).toNNReal v) : ℝ → ℝ) := by
    refine Measurable.of_eval fun t => ?_
    by_cases ht : t < y.2.2.1
    · simp only [ht, ite_true]; exact measurable_const
    · simp only [ht, ite_false]; exact ((measurable_pi_apply _).comp measurable_fst).neg
  refine hU.prodMk (Measurable.prodMk (Measurable.of_eval fun t => ?_) (Measurable.of_eval fun t => ?_))
  · by_cases ht : t < y.2.2.1
    · simp only [ht, ite_true]; exact measurable_const
    · simp only [ht, ite_false]
      exact ((measurable_pi_apply _).comp measurable_fst).sub
        ((measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_snd.fst))
  · exact (N20_0.measurable_exteriorTipM _).comp hU

/-- **The cut off time of the next change is a stopping time of the path.** -/
theorem stopT_stop (hT : T.valid) (hR : Reads T h E) (hy : Held S j y e) (hj : j < S.length) (n : ℕ) {ν : Measure Radial}
    (hν : ∀ᵐ d ∂ν, From S j y.2.2.2.2 d) : RecordStop ν Radial.past (stopT h E j n y) := by
  refine ⟨?_, fun t => ?_⟩
  · refine (measurable_stopT (Y := fun _ : Radial => y) (D := id) (j := j) hR n measurable_const
      measurable_id).aemeasurable.congr ?_
    filter_upwards [hν] with d hd
    show stopT h E j n y (radC d) = _
    rw [N21_2Fin.radC_of_mem hd.reg.cont]
  · rcases le_or_gt (n : ℝ≥0) t with hn | hn
    · exact ⟨univ, @MeasurableSet.univ _ (observed fun d : Radial => d.past t),
        ae_of_all _ fun d => ⟨fun _ => trivial, fun _ => (stopT_le n y d).trans hn⟩⟩
    · let A (v : ℝ≥0) : Set PastR := {z | (y.2.2.2.1, froP j y v z) ∈ E ∧ h (y.2.2.2.1, froP j y v z) ≤ y.2.2.1 + v}
      have hA (v : ℝ≥0) : MeasurableSet (A v) := by
        have hm : Measurable fun z : PastR => (y.2.2.2.1, froP j y v z) :=
          measurable_const.prodMk (measurable_froP y v)
        exact (hm hR.mE).inter (measurableSet_le (hR.mh.comp hm) measurable_const)
      refine ⟨(fun d : Radial => d.past t) ⁻¹' (A t ∩ (A 0)ᶜ), ⟨_, (hA t).inter (hA 0).compl, rfl⟩, ?_⟩
      filter_upwards [hν] with d hd
      show stopT h E j n y d ≤ t ↔ _
      rw [stopT_le_iff hT hR hy hj hd hn]
      have hk {v : ℝ≥0} (hv : v ≤ t) : d.past t ∈ A v ↔ early h E j y d v := by
        show ((_, froP j y v (d.past t)) ∈ E ∧ h (_, froP j y v (d.past t)) ≤ _) ↔ _
        rw [froP_past y d hv]; rfl
      rw [← hk le_rfl, ← hk zero_le]
      rfl

end IGBlueprint.Lib.N40_2Rep
