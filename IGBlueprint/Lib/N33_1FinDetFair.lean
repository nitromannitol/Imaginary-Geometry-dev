import IGBlueprint.Lib.N33_1FinDefs
import IGBlueprint.Lib.N17_3FinClock
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 33.1: the area clock of a curve

`ν` is a finite measure without atoms on the sphere (the area of a window). For a curve whose multiple points are null and
whose time intervals have positive measure (`Fair`), the measure `ar ν c t` of the past at time `t` is continuous, strictly
increasing, and the measure of a time interval is the difference (`add`). `big` extends it to an increasing bijection
of `ℝ`, and `clk` is the curve on the inverse clock.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N33_1FinDet

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N33_1Fin

local notation "I" => unitInterval

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The curve grows for the measure `ν`. -/
structure Fair (ν : Measure Sph) (c : Curve) : Prop where
  null : ν c.multiple = 0
  pos : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (c.run '' Icc a b)
  full : ν c.traceᶜ = 0

/-- The measure of the past. -/
def ar (ν : Measure Sph) (c : Curve) (t : ℝ) : ℝ := ν.real (c.run '' Icc 0 t)

theorem mem_multiple {c : Curve} {x : Sph} : x ∈ c.multiple ↔ ∃ s ∈ I, ∃ t ∈ I, s ≠ t ∧ c.run s = x ∧ c.run t = x := by
  show 1 < (c.times x).encard ↔ _
  rw [Set.one_lt_encard_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩; exact ⟨a, ha.1, b, hb.1, hab, ha.2, hb.2⟩
  · rintro ⟨a, ha, b, hb, hab, h1, h2⟩; exact ⟨a, b, ⟨ha, h1⟩, ⟨hb, h2⟩, hab⟩

theorem meas_run (c : Curve) (a b : ℝ) : MeasurableSet (c.run '' Icc a b) :=
  (isCompact_Icc.image (N17_2Window.continuous_run c)).isClosed.measurableSet

variable {ν : Measure Sph} [IsFiniteMeasure ν] [NullSingletonClass ν] {c : Curve}

omit [IsFiniteMeasure ν] in
theorem ar_zero : ar ν c 0 = 0 := by
  unfold ar; rw [Icc_self, image_singleton, measureReal_def, measure_singleton]; rfl

omit [IsFiniteMeasure ν] [NullSingletonClass ν] in
theorem ar_one (h : Fair ν c) : ar ν c 1 = ν.real univ := by
  have h1 : ν c.trace = ν univ := measure_of_measure_compl_eq_zero h.full
  exact congrArg ENNReal.toReal h1

/-- The measure of a time interval. -/
theorem Fair.add (h : Fair ν c) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    ν.real (c.run '' Icc s t) = ar ν c t - ar ν c s := by
  have h1 : c.run '' Icc 0 t = c.run '' Icc 0 s ∪ c.run '' Icc s t := by rw [← image_union, Icc_union_Icc_eq_Icc hs hst]
  have h2 : ν (c.run '' Icc 0 s ∩ c.run '' Icc s t) = 0 := by
    refine measure_mono_null (t := c.multiple ∪ {c.run s}) ?_ (measure_union_null h.null (measure_singleton _))
    rintro x ⟨⟨a, ha, h1⟩, b, hb, h2⟩
    rcases eq_or_ne a b with rfl | hab
    · right; rw [← h1, le_antisymm ha.2 hb.1]; rfl
    · exact Or.inl (mem_multiple.2 ⟨a, ⟨ha.1, ha.2.trans (hst.trans ht)⟩, b, ⟨hs.trans hb.1, hb.2.trans ht⟩, hab, h1, h2⟩)
  have h3 := measureReal_union_add_inter (μ := ν) (s := c.run '' Icc 0 s) (meas_run c s t)
  rw [measureReal_def ν (_ ∩ _), h2, ENNReal.toReal_zero, add_zero, ← h1] at h3
  unfold ar; linarith

theorem Fair.lt (h : Fair ν c) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : ar ν c s < ar ν c t := by
  have h1 := h.add hs hst.le ht
  have h2 : 0 < ν.real (c.run '' Icc s t) := ENNReal.toReal_pos (h.pos s t hs hst ht).ne' (measure_ne_top _ _)
  linarith

omit [NullSingletonClass ν] in
/-- Near a closed set the measure is hardly larger. -/
theorem near_closed {S : Set Sph} (hS : IsCompact S) {r : ℝ} (hr : ν.real S < r) :
    ∃ δ > 0, ∀ A : Set Sph, (∀ x ∈ A, ∃ y ∈ S, dist x y < δ) → ν.real A < r := by
  have h0 : ν S < ENNReal.ofReal r := by
    rwa [← ENNReal.ofReal_toReal (measure_ne_top ν S), ENNReal.ofReal_lt_ofReal_iff (measureReal_nonneg.trans_lt hr)]
  obtain ⟨V, hV, hVo, hlt⟩ := S.exists_isOpen_lt_of_lt _ h0
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_thickening_subset_open hVo hV
  refine ⟨δ, hδ, fun A hA => ?_⟩
  have h1 : ν A < ENNReal.ofReal r := (measure_mono fun x hx => hsub (Metric.mem_thickening_iff.2 (hA x hx))).trans_lt hlt
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1 h1

theorem Fair.continuousOn (h : Fair ν c) : ContinuousOn (ar ν c) I := by
  refine Metric.continuousOn_iff.2 fun t ht ε hε => ?_
  have h0 : ν.real {c.run t} < ε := by rw [measureReal_def, measure_singleton]; exact hε
  obtain ⟨δ, hδ, hd⟩ := near_closed isCompact_singleton h0
  obtain ⟨η, hη, hr⟩ := Metric.continuous_iff.1 (N17_2Window.continuous_run c) t δ hδ
  refine ⟨η, hη, fun s hs hst => ?_⟩
  have key : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ r ∈ Icc a b, dist r t < η) → ar ν c b - ar ν c a < ε := by
    intro a b ha hab hb hin
    rw [← h.add ha hab hb]
    refine hd _ ?_
    rintro _ ⟨r, hr', rfl⟩
    exact ⟨_, rfl, hr r (hin r hr')⟩
  rw [Real.dist_eq, abs_lt] at hst ⊢
  rcases le_total s t with hle | hle
  · have h1 := key s t hs.1 hle ht.2 fun r hr => by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith [h.lt hs.1 hlt ht.2]⟩
  · have h1 := key t s ht.1 hle hs.2 fun r hr => by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith [h.lt ht.1 hlt hs.2], by linarith⟩

/-- The clock, extended to `ℝ` with unit speed. -/
def big (ν : Measure Sph) (c : Curve) (t : ℝ) : ℝ := min t 0 + ar ν c (projIcc 0 1 zero_le_one t) + max (t - 1) 0

omit [IsFiniteMeasure ν] [NullSingletonClass ν] in
theorem big_mem {t : ℝ} (ht : t ∈ I) : big ν c t = ar ν c t := by
  unfold big; rw [projIcc_of_mem _ ht, min_eq_right ht.1, max_eq_right (by linarith [ht.2])]; simp

omit [IsFiniteMeasure ν] in
theorem big_low {t : ℝ} (ht : t ≤ 0) : big ν c t = t := by
  unfold big; rw [projIcc_of_le_left _ ht, min_eq_left ht, max_eq_right (by linarith)]
  show t + ar ν c 0 + 0 = t
  rw [ar_zero]; ring

omit [IsFiniteMeasure ν] [NullSingletonClass ν] in
theorem big_high (h : Fair ν c) {t : ℝ} (ht : 1 ≤ t) : big ν c t = ν.real univ + (t - 1) := by
  unfold big; rw [projIcc_of_right_le _ ht, min_eq_right (by linarith), max_eq_left (by linarith)]
  show 0 + ar ν c 1 + (t - 1) = _
  rw [ar_one h]; ring

theorem Fair.strictMono (h : Fair ν c) : StrictMono (big ν c) := by
  intro s t hst
  have h1 : (projIcc 0 1 zero_le_one s : ℝ) ≤ projIcc 0 1 zero_le_one t := monotone_projIcc _ hst.le
  have h2 : ar ν c (projIcc 0 1 zero_le_one s) ≤ ar ν c (projIcc 0 1 zero_le_one t) := by
    rcases h1.eq_or_lt with h1 | h1
    · rw [h1]
    · exact (h.lt (projIcc 0 1 zero_le_one s).2.1 h1 (projIcc 0 1 zero_le_one t).2.2).le
  have h3 : min s 0 ≤ min t 0 := min_le_min_right _ hst.le
  have h4 : max (s - 1) 0 ≤ max (t - 1) 0 := max_le_max_right _ (by linarith)
  unfold big
  rcases lt_or_ge s 0 with hs | hs
  · have : min s 0 < min t 0 := by rw [min_eq_left hs.le]; exact lt_min hst hs
    linarith
  rcases lt_or_ge 1 t with ht | ht
  · have : max (s - 1) 0 < max (t - 1) 0 := by
      rw [max_eq_left (by linarith : 0 ≤ t - 1)]; exact max_lt (by linarith) (by linarith)
    linarith
  have h5 : ar ν c (projIcc 0 1 zero_le_one s) < ar ν c (projIcc 0 1 zero_le_one t) := by
    rw [projIcc_of_mem _ ⟨hs, hst.le.trans ht⟩, projIcc_of_mem _ ⟨hs.trans hst.le, ht⟩]
    exact h.lt hs hst ht
  linarith

theorem Fair.continuous (h : Fair ν c) : Continuous (big ν c) := by
  have h1 : Continuous fun t : ℝ => ar ν c (projIcc 0 1 zero_le_one t) :=
    h.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc 0 1 zero_le_one t).2
  exact ((continuous_id.min continuous_const).add h1).add ((continuous_id.sub continuous_const).max continuous_const)

theorem Fair.surjective (h : Fair ν c) : Function.Surjective (big ν c) := by
  refine h.continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [big_high h ht]; have := measureReal_nonneg (μ := ν) (s := univ); simp only [id]; linarith
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    exact (big_low ht).symm

end IGBlueprint.Lib.N33_1FinDet
