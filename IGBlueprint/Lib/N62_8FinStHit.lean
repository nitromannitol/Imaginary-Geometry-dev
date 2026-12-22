import IGBlueprint.Lib.N62_8FinStEvo
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N9_2Path
import IGBlueprint.Lib.N4_5Q
import IGBlueprint.Lib.N2_6Core
import IGBlueprint.Lib.N19_1RepEnum
import IGBlueprint.Lib.N62_8FinDefs

/-!
# Node 62.8: real points which the path of the held stage does not visit

`miss_of_seeded`: a compact set of finite points which is missed by the runs of the word with two more marks at the origin is
missed by almost every stage of the word. `Near`, `off_iff`: a visit before the end, read at the rational times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N62_8Fin

open IGBlueprint IGBlueprint.Lib.N6_3 InteractingSLE

variable {k : ℝ} {w : Word}

theorem upTo_cum (hw : w.ordered) (z : ℝ) : upTo w.xR w.ρR z = w.cum .right z := by
  unfold upTo
  rw [Finset.sum_filter]
  show _ = ∑ i : Fin w.right.length, if |w.xR i| ≤ z then w.ρR i else 0
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  rw [abs_of_nonneg (hw.2.2.2 i)]

theorem upToL_cum (hw : w.ordered) (z : ℝ) : upToL w.xL w.ρL z = w.cum .left z := by
  unfold upToL
  rw [Finset.sum_filter]
  show _ = ∑ i : Fin w.left.length, if |w.xL i| ≤ z then w.ρL i else 0
  refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
  rw [abs_of_nonpos (hw.2.1 i)]
  exact neg_le

theorem site_right {x : ℝ} : x ∈ w.sites .right ↔ ∃ i, w.xR i = x := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (x, b) ∈ w.right from hb)
    exact ⟨i, by show (w.right.get i).1 = x; rw [hi]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨w.ρR i, show (w.xR i, w.ρR i) ∈ w.right from List.mem_iff_get.2 ⟨i, rfl⟩⟩

theorem site_left {x : ℝ} : x ∈ w.sites .left ↔ ∃ i, w.xL i = x := by
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (show (x, b) ∈ w.left from hb)
    exact ⟨i, by show (w.left.get i).1 = x; rw [hi]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨w.ρL i, show (w.xL i, w.ρL i) ∈ w.left from List.mem_iff_get.2 ⟨i, rfl⟩⟩

/-- The finite points of the path of a stage. -/
theorem trace_time {a : Stage} (hg : a.generated) {z : ℂ} (h : pt z ∈ a.path.trace) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = z := by
  rw [N9_2Path.trace_path hg] at h
  obtain ⟨u, -, hu⟩ := h
  have hfin : a.life ≠ ⊤ → ((a.life.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun h => (ENNReal.coe_toNNReal h).le
  unfold Stage.fromTime at hu
  split_ifs at hu with h1
  · have h2 := OnePoint.coe_injective hu
    rcases le_total ((((u / (1 - u)).toNNReal : ℝ≥0)) : ℝ≥0∞) a.life with h3 | h3
    · exact ⟨_, h3, h2⟩
    · exact ⟨_, hfin (ne_top_of_le_ne_top ENNReal.coe_ne_top h3), (hg.2.2.1 _ h3).symm.trans h2⟩
  · unfold Stage.endPoint at hu
    split_ifs at hu with h2
    · exact absurd hu.symm (OnePoint.coe_ne_infty z)
    · exact ⟨_, hfin h2, OnePoint.coe_injective hu⟩

/-- **Closed sets missed by the runs of the word with two more marks at the origin.** -/
theorem miss_of_seeded (hk : 0 < k) (hw : w.ordered) (hgen : ∀ᵐ a ∂stageLaw k w, a.generated) {F : Set ℂ} (hF : IsCompact F)
    (h : ∀ (e : Experiment) (X : e.space → Stage), Runs k (seeded w) e.law X →
      ∀ᵐ ω ∂e.law, ∀ z ∈ F, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t ≠ z) :
    ∀ᵐ a ∂stageLaw k w, ∀ t : ℝ≥0, a.η t ∉ F := by
  have hK : IsClosed (pt '' F) := (hF.image OnePoint.continuous_coe).isClosed
  have hm := N19_1Rep.meas_miss hK
  have h1 : ∀ᵐ c ∂chordal k w, Disjoint c.trace (pt '' F) := by
    rw [← chordal_more hk hw]
    unfold chordal
    have hp := PathMeasurable.aemeasurable_path hk (ordered_more hw)
    obtain ⟨e, X, hR, hX, hmap⟩ := N2_6.isStageLaw_stageLaw hk (ordered_more hw)
    rw [← hmap] at hp ⊢
    rw [AEMeasurable.map_map_of_aemeasurable hp hX]
    refine (ae_map_iff (hp.comp_aemeasurable hX) hm).2 ?_
    filter_upwards [h e X hR, hR.2.2] with ω h2 h3
    refine Set.disjoint_left.2 ?_
    rintro _ h4 ⟨z, hz, rfl⟩
    obtain ⟨t, ht, he⟩ := trace_time h3.2 h4
    exact h2 z hz t ht he
  unfold chordal at h1
  have h2 := (ae_map_iff (PathMeasurable.aemeasurable_path hk hw) hm).1 h1
  filter_upwards [h2, hgen] with a h3 h4 t ht
  exact Set.disjoint_left.1 h3 (N4_5Q.mem_finiteTrace h4 t) ⟨_, ht, rfl⟩

/-! ### Visits read at rational times -/

/-- Before the time `T` the values of `f` along the path come close to `0`. -/
def Near (a : Stage) (T : ℚ) (f : ℂ → ℝ) : Prop :=
  ∀ n : ℕ, ∃ r : ℚ, (r : ℝ).toNNReal ≤ (T : ℝ).toNNReal ∧ f (a.η (r : ℝ).toNNReal) < 1 / ((n : ℝ) + 1)

theorem near_of {a : Stage} (hη : Continuous a.η) {f : ℂ → ℝ} (hf : Continuous f) {T : ℚ} {t : ℝ≥0}
    (ht : t < (T : ℝ).toNNReal) (h : f (a.η t) = 0) : Near a T f := by
  intro n
  have h1 : ∀ᶠ s in 𝓝 t, f (a.η s) < 1 / ((n : ℝ) + 1) :=
    (hf.comp hη).continuousAt.eventually (gt_mem_nhds (by show f (a.η t) < _; rw [h]; positivity))
  have hd : DenseRange fun r : ℚ => (r : ℝ).toNNReal :=
    (Function.Surjective.denseRange fun t : ℝ≥0 => ⟨(t : ℝ), Real.toNNReal_coe⟩).comp Rat.denseRange_cast continuous_real_toNNReal
  obtain ⟨V, hV, hVo, htV⟩ := mem_nhds_iff.1 (Filter.inter_mem (Iio_mem_nhds ht) h1)
  obtain ⟨r, hr⟩ := hd.exists_mem_open hVo ⟨t, htV⟩
  exact ⟨r, (hV hr).1.le, (hV hr).2⟩

theorem time_of {a : Stage} (hη : Continuous a.η) {f : ℂ → ℝ} (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) {T : ℚ}
    (h : Near a T f) : ∃ t : ℝ≥0, t ≤ (T : ℝ).toNNReal ∧ f (a.η t) = 0 := by
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := (T : ℝ).toNNReal)).exists_isMinOn ⟨0, le_rfl, bot_le⟩
    (hf.comp hη).continuousOn
  refine ⟨t, ht.2, le_antisymm (not_lt.1 fun hpos => ?_) (h0 _)⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  obtain ⟨r, hr, hr'⟩ := h n
  exact absurd (hmin (show (r : ℝ).toNNReal ∈ Icc 0 _ from ⟨bot_le, hr⟩)) (not_le.2 (hr'.trans hn))

theorem off_iff {a : Stage} (hη : Continuous a.η) {f : ℂ → ℝ} (hf : Continuous f) (h0 : ∀ z, 0 ≤ f z) :
    (∀ T : ℚ, (((T : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) < a.life → ¬ Near a T f) ↔
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → f (a.η t) ≠ 0 := by
  constructor
  · intro h t ht hz
    obtain ⟨u, hu, hu'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    obtain ⟨T, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 (ENNReal.coe_lt_coe.1 hu))
    refine h T (lt_trans (ENNReal.coe_lt_coe.2 ?_) hu') (near_of hη hf (Real.lt_toNNReal_iff_coe_lt.2 h1) hz)
    exact (Real.toNNReal_lt_iff_lt_coe (t.coe_nonneg.trans h1.le)).2 h2
  · intro h T hT hn
    obtain ⟨t, ht, hz⟩ := time_of hη hf h0 hn
    exact h t ((ENNReal.coe_le_coe.2 ht).trans_lt hT) hz

end IGBlueprint.Lib.N62_8Fin
