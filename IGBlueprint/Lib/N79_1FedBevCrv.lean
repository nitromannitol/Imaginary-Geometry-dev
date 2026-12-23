import IGBlueprint.Lib.N79_1FedBevSep
import IGBlueprint.Lib.N79_1RulPstMovMea

/-!
# `BadEvent` of node 79.1: tests on curves

`run_meas`: the place of a curve at a random time. `trd`: the distance of a point to the image of a trace. `stay_meas`: on an interval of times one curve stays on the image of
the trace of another; rational times are enough.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal Real

namespace IGBlueprint.Lib.N79_1FedBev

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

local instance : BorelSpace Sph := ⟨rfl⟩

variable {Ω : Type} [MeasurableSpace Ω]

theorem run_meas {C : Ω → Curve} (hC : Measurable C) {t : Ω → ℝ} (ht : Measurable t) : Measurable fun ω => (C ω).run (t ω) := by
  have h : Measurable (Function.uncurry fun (t : ℝ) (C : Curve) => C.run t) :=
    measurable_uncurry_of_continuous_of_measurable (fun C => N17_2Window.continuous_run C) fun t => N1_1.measurable_run t
  exact h.comp (ht.prodMk hC)

/-- The distance to the image of a trace. -/
def trd (g : Sph → Sph) (C : Curve) (w : Sph) : ℝ := infDist w (g '' C.trace)

theorem trd_cont (g : Sph → Sph) (C : Curve) : Continuous (trd g C) := continuous_infDist_pt _

theorem img_compact {g : Sph → Sph} (hg : Continuous g) (C : Curve) : IsCompact (g '' C.trace) :=
  (isCompact_Icc.image (N17_2Window.continuous_run C)).image hg

theorem img_nonempty (g : Sph → Sph) (C : Curve) : (g '' C.trace).Nonempty := ⟨_, _, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩

theorem trd_nonneg (g : Sph → Sph) (C : Curve) (w : Sph) : 0 ≤ trd g C w := infDist_nonneg

theorem trd_zero {g : Sph → Sph} (hg : Continuous g) {C : Curve} {w : Sph} : trd g C w = 0 ↔ w ∈ g '' C.trace :=
  ((img_compact hg C).isClosed.mem_iff_infDist_zero (img_nonempty g C)).symm

theorem trd_le {g : Sph → Sph} (hg : Continuous g) {C : Curve} {w : Sph} : trd g C w ≤ 0 ↔ w ∈ g '' C.trace :=
  ⟨fun h => (trd_zero hg).1 (h.antisymm infDist_nonneg), fun h => ((trd_zero hg).2 h).le⟩

theorem trd_pos {g : Sph → Sph} (hg : Continuous g) {C : Curve} {w : Sph} : 0 < trd g C w ↔ w ∉ g '' C.trace :=
  ⟨fun h h1 => h.ne' ((trd_zero hg).2 h1), fun h => lt_of_le_of_ne infDist_nonneg fun h1 => h ((trd_zero hg).1 h1.symm)⟩

theorem trd_meas {g : Sph → Sph} (hg : Continuous g) {C : Ω → Curve} (hC : Measurable C) {w : Ω → Sph} (hw : Measurable w) :
    Measurable fun ω => trd g (C ω) (w ω) := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense unitInterval
  refine measurable_of_Iio fun a => ?_
  have e : (fun ω => trd g (C ω) (w ω)) ⁻¹' Iio a = ⋃ v ∈ D, {ω | dist (w ω) (g ((C ω).run v)) < a} := by
    ext ω
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq, exists_prop]
    unfold trd
    rw [infDist_lt_iff (img_nonempty g _)]
    constructor
    · rintro ⟨-, ⟨-, ⟨v, hv, rfl⟩, rfl⟩, h⟩
      have ho : IsOpen {u : unitInterval | dist (w ω) (g ((C ω).run u)) < a} :=
        isOpen_lt (continuous_const.dist (hg.comp ((N17_2Window.continuous_run _).comp continuous_subtype_val))) continuous_const
      obtain ⟨u, hu, huD⟩ := hd.inter_open_nonempty _ ho ⟨⟨v, hv⟩, h⟩
      exact ⟨u, huD, hu⟩
    · rintro ⟨v, -, h⟩
      exact ⟨_, ⟨_, ⟨v, v.2, rfl⟩, rfl⟩, h⟩
  rw [e]
  exact .biUnion hD fun v _ => measurableSet_lt (hw.dist (hg.measurable.comp (run_meas hC measurable_const))) measurable_const

/-- Rational times are enough for a closed condition. -/
theorem rat_closed {S : Set ℝ} (hS : IsClosed S) {a b : ℝ} (hab : a < b) (h : ∀ r : ℚ, a < r → (r : ℝ) < b → (r : ℝ) ∈ S) : Icc a b ⊆ S := by
  rw [← closure_Ioo hab.ne]
  refine closure_minimal (fun v hv => ?_) hS
  rw [← hS.closure_eq, mem_closure_iff_nhds]
  intro N hN
  obtain ⟨l, u, h1, h2⟩ := mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hN (Ioo_mem_nhds hv.1 hv.2))
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h1.2
  have h3 := h2 ⟨h1.1.trans hr1, hr2⟩
  exact ⟨r, h3.1, h r h3.2.1 h3.2.2⟩

/-- During `[a, b]` the curve `A` stays on the image of the trace of `N`. -/
def Stay (g : Sph → Sph) (A N : Curve) (a b : ℝ) : Prop := ∀ v ∈ Icc a b, A.run v ∈ g '' N.trace

theorem stay_iff {g : Sph → Sph} (hg : Continuous g) {A N : Curve} {a b : ℝ} (hab : a < b) :
    Stay g A N a b ↔ ∀ r : ℚ, a < r → (r : ℝ) < b → trd g N (A.run r) ≤ 0 := by
  refine ⟨fun h r h1 h2 => (trd_le hg).2 (h r ⟨h1.le, h2.le⟩), fun h v hv => (trd_le hg).1 ?_⟩
  exact rat_closed (S := {v | trd g N (A.run v) ≤ 0}) (isClosed_le ((trd_cont g N).comp (N17_2Window.continuous_run A)) continuous_const) hab h hv

theorem stay_meas {g : Sph → Sph} (hg : Continuous g) {A N : Ω → Curve} (hA : Measurable A) (hN : Measurable N) {a b : Ω → ℝ} (ha : Measurable a)
    (hb : Measurable b) : MeasurableSet {ω | ∀ r : ℚ, a ω < r → (r : ℝ) < b ω → trd g (N ω) ((A ω).run r) ≤ 0} := by
  simp only [ofPred_forall]
  refine .iInter fun r => ?_
  have h1 : MeasurableSet {ω | a ω < r} := measurableSet_lt ha measurable_const
  have h2 : MeasurableSet {ω | (r : ℝ) < b ω} := measurableSet_lt measurable_const hb
  have h3 : MeasurableSet {ω | trd g (N ω) ((A ω).run r) ≤ 0} := measurableSet_le (trd_meas hg hN (run_meas hA measurable_const)) measurable_const
  have : {ω | a ω < r → (r : ℝ) < b ω → trd g (N ω) ((A ω).run r) ≤ 0} = {ω | a ω < r}ᶜ ∪ ({ω | (r : ℝ) < b ω}ᶜ ∪ {ω | trd g (N ω) ((A ω).run r) ≤ 0}) := by
    ext ω; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
  have h4 := h1.compl.union (h2.compl.union h3)
  rw [← this] at h4
  exact h4

/-- `A` stays on the trace of `N` for a while before `t`. -/
theorem before_iff {g : Sph → Sph} (hg : Continuous g) {A N : Curve} {t : ℝ} : (∃ u, 0 ≤ u ∧ u < t ∧ ∀ v ∈ Icc u t, A.run v ∈ g '' N.trace) ↔
    ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) < t ∧ ∀ r : ℚ, (q : ℝ) < r → (r : ℝ) < t → trd g N (A.run r) ≤ 0 := by
  constructor
  · rintro ⟨u, h0, h1, h⟩
    obtain ⟨q, h2, h3⟩ := exists_rat_btwn h1
    exact ⟨q, h0.trans h2.le, h3, (stay_iff hg h3).1 fun v hv => h v ⟨h2.le.trans hv.1, hv.2⟩⟩
  · rintro ⟨q, h0, h1, h⟩
    exact ⟨q, h0, h1, (stay_iff hg h1).2 h⟩

/-- `A` stays on the trace of `N` for a while after `t`. -/
theorem after_iff {g : Sph → Sph} (hg : Continuous g) {A N : Curve} {t : ℝ} : (∃ w, t < w ∧ w < 1 ∧ ∀ v ∈ Icc t w, A.run v ∈ g '' N.trace) ↔
    ∃ q : ℚ, t < q ∧ (q : ℝ) < 1 ∧ ∀ r : ℚ, t < r → (r : ℝ) < q → trd g N (A.run r) ≤ 0 := by
  constructor
  · rintro ⟨w, h1, h2, h⟩
    obtain ⟨q, h3, h4⟩ := exists_rat_btwn h1
    exact ⟨q, h3, h4.trans h2, (stay_iff hg h3).1 fun v hv => h v ⟨hv.1, hv.2.trans h4.le⟩⟩
  · rintro ⟨q, h1, h2, h⟩
    exact ⟨q, h1, h2, (stay_iff hg h1).2 h⟩

theorem before_meas {g : Sph → Sph} (hg : Continuous g) {A N : Ω → Curve} (hA : Measurable A) (hN : Measurable N) {t : Ω → ℝ} (ht : Measurable t) :
    MeasurableSet {ω | ∃ u, 0 ≤ u ∧ u < t ω ∧ ∀ v ∈ Icc u (t ω), (A ω).run v ∈ g '' (N ω).trace} := by
  simp only [before_iff hg, ofPred_exists]
  exact .iUnion fun q => (MeasurableSet.const _).inter ((measurableSet_lt measurable_const ht).inter (stay_meas hg hA hN measurable_const ht))

theorem after_meas {g : Sph → Sph} (hg : Continuous g) {A N : Ω → Curve} (hA : Measurable A) (hN : Measurable N) {t : Ω → ℝ} (ht : Measurable t) :
    MeasurableSet {ω | ∃ w, t ω < w ∧ w < 1 ∧ ∀ v ∈ Icc (t ω) w, (A ω).run v ∈ g '' (N ω).trace} := by
  simp only [after_iff hg, ofPred_exists]
  exact .iUnion fun q => (measurableSet_lt ht measurable_const).inter ((MeasurableSet.const _).inter (stay_meas hg hA hN ht measurable_const))

end IGBlueprint.Lib.N79_1FedBev
