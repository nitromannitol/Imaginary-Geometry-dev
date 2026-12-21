import IGBlueprint.Lib.N6_3Pair
import IGBlueprint.Lib.N5_2MeasuredPocket
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.PathMeasurable

/-!
# Node 6.3: the measurable pieces of the cover

IG.tex 2390-2398. A piece of the cover is fixed by the parameters `M y e q1 q2`: the first line
`c` reaches the target, misses the small box over `[y-e, y]`, has an incident right pocket over
`y` whose open arc contains the times `q1 < q2`, and after time `q1` misses `I = [-M, y-e]`. The
pocket may close at the end of `c` (an infinite closing, advisor answer Q010): its field law then
comes from the completed-pocket lemma rather than from eligibility.

* `disjoint_tail_iff`: avoiding a closed set after a time, read on rational times;
* `coverSet`, `measurableSet_coverSet`;
* `pocket_of_coverSet`: on a piece, a simple `c` has the right pocket of node 6.3.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric

namespace IGBlueprint.Lib.N6_3CoverSet
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3Box IGBlueprint.Lib.N6_3Pair
  IGBlueprint.Lib.N5_2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Avoiding a closed set after time `a`, read on rational times. -/
def tailMiss (a : ℝ) (C : Set Sph) (c : Curve) : Prop :=
  ∃ n : ℕ, ∀ q : ℚ, (q : ℝ) ∈ Icc a 1 → 1 / ((n : ℝ) + 1) ≤ infDist (c.run q) C

/-- **Avoiding a closed set after a time, read on rational times.** -/
theorem disjoint_tail_iff {C : Set Sph} (hC : IsClosed C) (hne : C.Nonempty) {a : ℝ}
    (ha : a < 1) (c : Curve) : Disjoint (c.run '' Icc a 1) C ↔ tailMiss a C c := by
  have hrc : Continuous c.run := N17_2Window.continuous_run c
  have hf : Continuous fun s : ℝ => infDist (c.run s) C := (continuous_infDist_pt C).comp hrc
  constructor
  · intro hd
    have hK : IsCompact (c.run '' Icc a 1) := isCompact_Icc.image hrc
    have hpos : ∀ y ∈ c.run '' Icc a 1, 0 < infDist y C := fun y hy =>
      (hC.notMem_iff_infDist_pos hne).1 fun hyC => hd.ne_of_mem hy hyC rfl
    obtain ⟨y0, hy0, hmin⟩ := hK.exists_isMinOn ⟨c.run 1, 1, ⟨ha.le, le_rfl⟩, rfl⟩
      (continuous_infDist_pt C).continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos y0 hy0)
    exact ⟨n, fun q hq => hn.le.trans (hmin ⟨q, hq, rfl⟩)⟩
  · rintro ⟨n, hn⟩
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ htC
    have hS : IsClosed {s : ℝ | 1 / ((n : ℝ) + 1) ≤ infDist (c.run s) C} :=
      isClosed_le continuous_const hf
    have hsub : Ioo a 1 ∩ range ((↑) : ℚ → ℝ) ⊆ {s : ℝ | 1 / ((n : ℝ) + 1) ≤ infDist (c.run s) C} := by
      rintro _ ⟨hs, q, rfl⟩
      exact hn q ⟨hs.1.le, hs.2.le⟩
    have htcl : t ∈ closure (Ioo a 1 ∩ range ((↑) : ℚ → ℝ)) := by
      have h1 : t ∈ closure (Ioo a 1) := by
        rw [closure_Ioo ha.ne]
        exact ht
      exact closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
        isClosed_closure h1
    have hle : 1 / ((n : ℝ) + 1) ≤ infDist (c.run t) C := hS.closure_subset_iff.2 hsub htcl
    rw [infDist_zero_of_mem htC] at hle
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

theorem measurableSet_tailMiss (a : ℝ) (C : Set Sph) : MeasurableSet {c : Curve | tailMiss a C c} := by
  have e : {c : Curve | tailMiss a C c} =
      ⋃ n : ℕ, ⋂ q : ℚ, {c : Curve | (q : ℝ) ∈ Icc a 1 → 1 / ((n : ℝ) + 1) ≤ infDist (c.run q) C} := by
    ext c
    simp only [mem_setOf_eq, mem_iUnion, mem_iInter, tailMiss]
  rw [e]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun q => ?_
  by_cases hq : (q : ℝ) ∈ Icc a 1
  · have e2 : {c : Curve | (q : ℝ) ∈ Icc a 1 → 1 / ((n : ℝ) + 1) ≤ infDist (c.run q) C} =
        {c : Curve | 1 / ((n : ℝ) + 1) ≤ infDist (c.run q) C} := by
      ext c
      simp only [mem_setOf_eq]
      exact ⟨fun h => h hq, fun h _ => h⟩
    rw [e2]
    exact measurableSet_le measurable_const
      ((continuous_infDist_pt C).measurable.comp (N1_1.measurable_run _))
  · have e2 : {c : Curve | (q : ℝ) ∈ Icc a 1 → 1 / ((n : ℝ) + 1) ≤ infDist (c.run q) C} = univ := by
      ext c
      simp only [mem_setOf_eq, mem_univ, iff_true]
      exact fun h => absurd h hq
    rw [e2]
    exact MeasurableSet.univ

/-- **A piece of the cover.** -/
def coverSet (M y e q1 q2 : ℝ) : Set Curve :=
  {c | c.finish = pole ∧ c ∈ Miss (oneBox (y - e / 2) (2 * e)) ∧ Disjoint c.trace {realPt y} ∧
    incidentAvailable .right y c ∧ (incidentClock .right y c).1 < q1 ∧ q1 < q2 ∧
    q2 < (incidentClock .right y c).2 ∧ tailMiss q1 (realPt '' Icc (-M) (y - e)) c}

theorem measurableSet_coverSet (M y e q1 q2 : ℝ) : MeasurableSet (coverSet M y e q1 q2) := by
  have hClock := measurable_incidentClock .right y
  refine (N1_1.measurable_run 1 (measurableSet_singleton pole)).inter
    ((measurableSet_miss _).inter
    ((N4_1.measurableSet_disjoint_trace isCompact_singleton).inter
    ((measurable_incidentAvailable .right y).inter
    ((measurableSet_lt hClock.fst measurable_const).inter
    ((MeasurableSet.const (q1 < q2)).inter
    ((measurableSet_lt measurable_const hClock.snd).inter
    (measurableSet_tailMiss _ _)))))))

/-- **On a piece of the cover, a simple first line has the right pocket over `y`.** -/
theorem pocket_of_coverSet {M y e q1 q2 : ℝ} (hyM : -M ≤ y - e) {c : Curve}
    (hcs : c.Simple) (hc : c ∈ coverSet M y e q1 q2) :
    ∃ p : Pocket, p.ofChord c ∧ p.side = .right ∧ p.chart (realPt 1) = realPt y ∧
      p.first < q1 ∧ q1 < q2 ∧ q2 < p.last ∧ c.Simple ∧ c.finish = pole ∧
      realPt y ∉ c.trace ∧ Disjoint (c.run '' Icc q1 1) (realPt '' Icc (-M) (y - e)) := by
  obtain ⟨hcf, -, hy, hav, h1, h12, h2, htail⟩ := hc
  obtain ⟨p, hp, hs, -, h0, hfirst, hlast⟩ := incidentAvailable_spec hcs hav
  have hq1 : q1 < 1 := h12.trans (lt_of_lt_of_le (hlast ▸ h2) hp.2.2.1)
  have hIc : IsClosed (realPt '' Icc (-M) (y - e)) :=
    (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).isClosed
  have hIne : (realPt '' Icc (-M) (y - e)).Nonempty := ⟨realPt (-M), -M, ⟨le_rfl, hyM⟩, rfl⟩
  refine ⟨p, hp, hs, ?_, hfirst ▸ h1, h12, hlast ▸ h2, hcs, hcf,
    fun hm => Set.disjoint_left.1 hy hm rfl, (disjoint_tail_iff hIc hIne hq1 c).2 htail⟩
  have hsg : Side.right.sign = 1 := rfl
  rw [hsg] at h0
  exact h0

end IGBlueprint.Lib.N6_3CoverSet
