import IGBlueprint.Lib.N10_9CpFin
import IGBlueprint.Lib.N9_4FinStep
import IGBlueprint.Lib.N9_3FinCount
import IGBlueprint.Lib.WindSwapBase
import IGBlueprint.Story

/-!
# Node 10.9: Borel relations between curves

`measurableSet_over`, `measurableSet_covers`: inclusions of traces over an open set. `aft`: the rest of a curve
after a prefix is a Borel function of the two curves. `prefix_join`: the first factor of a join is a prefix.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal Classical

namespace IGBlueprint.Lib.N10_9Fin

open IGBlueprint
open IGBlueprint.Lib.N1_1 (Lc Lc_nonneg measurable_Lc)

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

local notation "I" => unitInterval

/-! ### Traces -/

theorem measurableSet_on : MeasurableSet {z : Sph × Curve | z.1 ∈ z.2.trace} := by
  have h1 : IsClosed {w : Sph × RawCurve | w.1 ∈ range w.2} :=
    N3_2.closed_hits (f := fun w : Sph × RawCurve => w.2) (g := fun w => w.1) (by fun_prop) (by fun_prop)
  have h2 := h1.measurableSet.preimage
    (measurable_fst.prodMk (CurveRepMeasurable.measurable_rep.comp (measurable_snd (α := Sph) (β := Curve))))
  convert h2 using 1
  ext z
  show z.1 ∈ z.2.trace ↔ z.1 ∈ range z.2.rep
  rw [N9_4Fin.range_rep]

theorem measurable_run (q : ℝ) : Measurable fun c : Curve => c.run q := by
  simp_rw [N17_2Window.run_eq]
  exact (ContinuousEvalConst.continuous_eval_const _).measurable.comp CurveRepMeasurable.measurable_rep

theorem run_mem (c : Curve) (t : ℝ) : c.run t ∈ c.trace := by
  rw [N17_2Window.run_eq]
  exact N17_2Chart.rep_mem_trace _ _

/-- **Inclusion of traces over an open set.** -/
theorem measurableSet_over {O F : Set Sph} (hO : IsOpen O) (hF : IsClosed F) :
    MeasurableSet {z : Curve × Curve | z.1.trace ∩ O ⊆ z.2.trace ∪ F} := by
  have e : {z : Curve × Curve | z.1.trace ∩ O ⊆ z.2.trace ∪ F} =
      ⋂ q : ℚ, ({z : Curve × Curve | z.1.run q ∈ O}ᶜ ∪
        ({z : Curve × Curve | z.1.run q ∈ z.2.trace} ∪ {z : Curve × Curve | z.1.run q ∈ F})) := by
    ext z
    simp only [mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h q
      by_cases h1 : z.1.run q ∈ O
      · exact Or.inr (h ⟨run_mem _ _, h1⟩)
      · exact Or.inl h1
    · rintro h _ ⟨⟨t, ht, rfl⟩, hO'⟩
      by_contra hn
      have h1 : ∀ᶠ r in 𝓝 t, z.1.run r ∈ O ∩ (z.2.trace ∪ F)ᶜ :=
        (N17_2Window.continuous_run z.1).continuousAt.eventually_mem
          ((hO.inter ((N9_8.isClosed_trace z.2).union hF).isOpen_compl).mem_nhds ⟨hO', hn⟩)
      obtain ⟨q, hq⟩ := (Rat.denseRange_cast (𝕜 := ℝ)).exists_mem_open isOpen_interior
        ⟨t, mem_interior_iff_mem_nhds.2 h1⟩
      have hq' := interior_subset hq
      rcases h q with h2 | h2
      · exact h2 hq'.1
      · exact hq'.2 h2
  rw [e]
  refine MeasurableSet.iInter fun q => ?_
  have hr : Measurable fun z : Curve × Curve => z.1.run q := (measurable_run q).comp measurable_fst
  exact (hr hO.measurableSet).compl.union
    (((hr.prodMk measurable_snd) measurableSet_on).union (hr hF.measurableSet))

/-- The curves which pass through a given set. -/
theorem measurableSet_covers (R : Set Sph) : MeasurableSet {c : Curve | R ⊆ c.trace} := by
  obtain ⟨D, hD, h1, h2⟩ := TopologicalSpace.exists_countable_dense_subset R
  have e : {c : Curve | R ⊆ c.trace} = ⋂ z ∈ D, {c : Curve | z ∈ c.trace} := by
    ext c
    simp only [mem_iInter]
    exact ⟨fun h z hz => h (h1 hz), fun h => h2.trans (closure_minimal h (N9_8.isClosed_trace c))⟩
  rw [e]
  exact MeasurableSet.biInter hD fun z _ => (measurable_const.prodMk measurable_id) measurableSet_on

theorem isOpen_near (e : End) (d : ℝ) : IsOpen (e.near d) := by
  have h : IsOpen {p : Sph | low (-d) p} := by
    have h1 := (isClosed_not_low (-d)).isOpen_compl
    convert h1 using 1
    ext p
    exact not_not.symm
  cases e
  · exact h
  · exact h.preimage N17_2Rev.continuous_exchange

/-! ### The rest of a curve after a prefix -/

/-- The rest of the first curve after the second one. -/
def aft (z : Curve × Curve) : Curve := Curve.ofRaw (N17_2Raw.piece z.1.rep (Lc z.2 / Lc z.1) 1)

theorem measurable_aft : Measurable aft := by
  have h1 : Measurable fun z : Curve × Curve => (z.1.rep, Lc z.2 / Lc z.1, (1 : ℝ)) :=
    (CurveRepMeasurable.measurable_rep.comp measurable_fst).prodMk
      (((measurable_Lc.comp measurable_snd).div (measurable_Lc.comp measurable_fst)).prodMk measurable_const)
  exact (CurveBorel.continuous_ofRaw.comp N17_2Step.continuous_piece).measurable.comp h1

theorem aft_eq (z : Curve × Curve) : aft z = z.1.part (Lc z.2 / Lc z.1) 1 := (N17_2Step.part_eq_piece _ _ _).symm

/-- A curve with vanishing clock is constant. -/
theorem run_const {c : Curve} (h : Lc c = 0) (t t' : ℝ) : c.run t = c.run t' := by
  rw [N17_2Window.run_eq, N17_2Window.run_eq, CurveRepMeasurable.const_of_cs (CurveRepMeasurable.rep_mem c) h,
    CurveRepMeasurable.const_of_cs (CurveRepMeasurable.rep_mem c) h (projIcc 0 1 zero_le_one t')]

/-- **The rest after a prefix.** -/
theorem after_eq {a b : Curve} (h : a.Prefix b) : b.after a = aft (b, a) := by
  obtain ⟨t, ht, rfl⟩ := h
  rw [aft_eq]
  rcases (Lc_nonneg b).lt_or_eq with hL | hL
  · rw [N1_1.after_part b ht hL]
    show _ = b.part (Lc (b.part 0 t) / Lc b) 1
    rw [N1_1.Lc_part b ht, mul_div_cancel_right₀ _ hL.ne']
  · have hex : ∃ e, ∃ t' ∈ I, b.part 0 t' = b.part 0 t ∧ b.part t' 1 = e := ⟨_, t, ht, rfl, rfl⟩
    obtain ⟨t', -, -, h2⟩ := Classical.epsilon_spec hex
    refine h2.symm.trans ?_
    exact N17_2Chart.ofFun_congr fun u => run_const hL.symm _ _

theorem aft_trace {a b : Curve} (h : a.Prefix b) : (b.after a).trace ⊆ b.trace := by
  rw [after_eq h, aft_eq]
  obtain ⟨t, ht, rfl⟩ := h
  rcases (Lc_nonneg b).lt_or_eq with hL | hL
  · rw [N1_1.Lc_part b ht, mul_div_cancel_right₀ _ hL.ne', N15_1.trace_part b ht.1 ht.2 le_rfl]
    rintro _ ⟨s, -, rfl⟩
    exact run_mem _ _
  · rw [show b.part (Lc (b.part 0 t) / Lc b) 1 = b.part 0 1 from
      N17_2Chart.ofFun_congr fun u => run_const hL.symm _ _, N1_1.part_zero_one]

/-- **The first factor of a join is a prefix.** -/
theorem prefix_join {a b : Curve} (hab : a.finish = b.start) : a.Prefix (a.join b) := by
  rw [WindSwap.join_eq hab]
  set p := WindSwap.pj hab with hp
  have hpa : ∀ u ∈ I, p (projIcc 0 1 zero_le_one (0 + (1 / 2 - 0) * u)) = a.run u := fun u hu => by
    have hm : 0 + (1 / 2 - 0) * u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [projIcc_of_mem zero_le_one hm]
    show WindSwap.gj a b (0 + (1 / 2 - 0) * u) = _
    unfold WindSwap.gj
    rw [ite_eq_left (by linarith [hu.2])]
    congr 1
    ring
  have ha : Curve.ofFun a.run = a := N1_2.ofFun_run (N4_3Rep.hasRep a)
  rcases (N4_3Rep.clock_nonneg p 1).lt_or_eq with hL | hL
  · refine ⟨StrongMarkov.phr p (1 / 2), StrongMarkov.phr_mem _ _, ?_⟩
    have h1 := StrongMarkov.part_ofRaw hL (α := 0) (β := 1 / 2) ⟨le_rfl, zero_le_one⟩
      ⟨by norm_num, by norm_num⟩ (by norm_num)
    rw [StrongMarkov.phr_zero hL] at h1
    rw [h1, ← ha]
    refine N17_2Chart.ofFun_congr fun u => ?_
    exact hpa u u.2
  · have hc : ∀ x : I, p x = p 0 := fun x => by
      refine (N4_3Rep.eq_of_clock_eq p (a := 0) (b := x) x.2.1 ?_).symm
      have h1 := N4_3Rep.clock_mono p (show x ≤ 1 from x.2.2)
      have h2 := N4_3Rep.clock_nonneg p x
      rw [N4_3Rep.clock_zero]
      linarith
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [N1_1.part_zero_one, ← ha]
    refine (N17_2Chart.ofFun_eq fun u => ?_).symm
    rw [← hpa u u.2, hc, hc (projIcc 0 1 zero_le_one _)]

end IGBlueprint.Lib.N10_9Fin
