import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N9_2Flow
import IGBlueprint.Lib.N2_7Run
import IGBlueprint.Lib.N4_7Meas
import IGBlueprint.Lib.N15_2

/-!
# Node 5.1: protected real intervals, from the stage to the chord

The chord of `w` is the path of a stage, read on `[0, 1)` plus its end point. A real point of
the path is a value `η t` with `t ≤ life` (`hit_time`). The event that the trace misses an open
real set `J` is measurable (`measurableSet_disjoint`: `J` is a countable union of compact
intervals with rational ends). Hence node 5.1 follows from the stage statement that no value
`η t`, `t ≤ life`, lies in `J` (`n5_1_of_stage`).

A real hit at `x` before the lifetime leaves no point strictly between `0` and `x` exposed
(`not_exposed_core`, through `N2_7Run.lt_of_exposed`; the left side by reflection). So on either
side node 5.1 follows from two stage statements: every rational of `J` stays exposed before the
lifetime, and the end point at a finite lifetime is not in `J` (`n5_1_side`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_1

open IGBlueprint

/-- **The trace misses an open real set**: a measurable event. -/
theorem measurableSet_disjoint {J : Set ℝ} (hJ : IsOpen J) :
    MeasurableSet {c : Curve | Disjoint c.realTrace J} := by
  have e : {c : Curve | Disjoint c.realTrace J} = ⋂ (a : ℚ) (b : ℚ),
      {c : Curve | Icc (a : ℝ) b ⊆ J →
        ((fun y : ℝ => (y : ℂ)) '' Icc (a : ℝ) b) ∩ c.finiteTrace ⊆ ∅} := by
    ext c
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · rintro hd a b hab z ⟨⟨y, hy, rfl⟩, hz⟩
      exact Set.disjoint_left.1 hd (show realPt y ∈ c.trace from hz) (hab hy)
    · intro h
      refine Set.disjoint_left.2 fun y hy hyJ => ?_
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ y hyJ
      obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show y - ε < y by linarith)
      obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y < y + ε by linarith)
      have hab : Icc (a : ℝ) b ⊆ J := fun z hz => hball (by
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      exact h a b hab ⟨⟨y, ⟨ha2.le, hb1.le⟩, rfl⟩, show pt (y : ℂ) ∈ c.trace from hy⟩
  rw [e]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => ?_
  by_cases hab : Icc (a : ℝ) b ⊆ J
  · simp only [hab, true_implies]
    exact N4_7Meas.measurableSet_sub (isCompact_Icc.image Complex.continuous_ofReal) isOpen_empty
  · simp only [hab, false_implies, setOf_true]
    exact MeasurableSet.univ

/-- **A real point of the path** is a value of the trace at a time at most the lifetime. -/
theorem hit_time {a : Stage} (hg : a.generated) {x : ℝ} (hx : x ∈ a.path.realTrace) :
    ∃ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life ∧ a.η t = x := by
  have hx' : realPt x ∈ a.path.trace := hx
  rw [N9_2Path.trace_path hg] at hx'
  obtain ⟨u, -, hu⟩ := hx'
  unfold Stage.fromTime at hu
  split_ifs at hu with h1
  · have he : a.η (u / (1 - u)).toNNReal = x := N9_2Path.pt_injective hu
    by_cases hs : (((u / (1 - u)).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ a.life
    · exact ⟨_, hs, he⟩
    · push Not at hs
      refine ⟨a.life.toNNReal, ENNReal.coe_toNNReal_le_self, ?_⟩
      rw [← hg.2.2.1 _ hs.le]
      exact he
  · unfold Stage.endPoint at hu
    split_ifs at hu with h2
    · exact absurd hu (OnePoint.infty_ne_coe _)
    · exact ⟨a.life.toNNReal, ENNReal.coe_toNNReal_le_self, N9_2Path.pt_injective hu⟩

/-- **Node 5.1 from the stage statement**: if almost surely no value `η t` with `t ≤ life`
lies in the open set `J`, the chord misses `J`. -/
theorem n5_1_of_stage {k : ℝ} {w : Word} {J : Set ℝ} (hk : ordinary k) (hw : w.ready)
    (hJ : IsOpen J)
    (h : ∀ᵐ a ∂stageLaw k w, (a.generated ∧ Continuous a.W ∧ a.W 0 = 0) →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ∀ x ∈ J, a.η t ≠ (x : ℂ)) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace J := by
  obtain ⟨e, X, hR, hXa, hlaw₀⟩ : IsStageLaw k w (stageLaw k w) :=
    Classical.epsilon_spec (StageLaw.exists_isStageLaw hk.1 hw.1)
  have hlaw : e.law.map X = stageLaw k w := hlaw₀
  rw [← hlaw] at h
  have h' := ae_of_ae_map hXa h
  rw [N6_3.chordal_eq_raw hk.1 hw.1 hR]
  refine (ae_map_iff (PathMeasurable.measurable_path'.comp hR.1).aemeasurable
    (measurableSet_disjoint hJ)).2 ?_
  filter_upwards [h', N9_2Flow.ae_driver hR] with ω hω hd
  show Disjoint (Curve.ofRaw (PathMeasurable.raw (X ω))).realTrace J
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hd.1)]
  refine Set.disjoint_left.2 fun x hx hxJ => ?_
  obtain ⟨t, ht, hη⟩ := hit_time hd.1 hx
  exact hω hd t ht x hxJ hη

/-! ### A real hit in `J` before the lifetime swallows a rational of `J` -/

/-- **A real hit at `x > 0` before the lifetime** leaves no point of `(0, x)` exposed. -/
theorem not_exposed_core {W : ℝ≥0 → ℝ} {ζ : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (hη : InteractingSLE.IsGeneratingTrace W ζ η) (hW : Continuous W) (hW0 : W 0 = 0)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < ζ) {x q : ℝ} (hηt : η t = (x : ℂ)) (hq : 0 < q) (hqx : q < x) :
    ¬ ∃ u, QuantumZipper.IsForwardSol (fun s : ℝ => W s.toNNReal) (q : ℂ) t u := by
  obtain ⟨T₂, htT, hTζ⟩ : ∃ T₂ : ℝ≥0, t < T₂ ∧ (T₂ : ℝ≥0∞) ≤ ζ := by
    rcases eq_or_ne ζ ⊤ with h | h
    · exact ⟨t + 1, lt_add_one t, by rw [h]; exact le_top⟩
    · refine ⟨ζ.toNNReal, ?_, ENNReal.coe_toNNReal_le_self⟩
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal h]
      exact ht
  have hηT := InteractingSLE.GB7a.isLoewnerTraceLT_of_agree hη hTζ
    (U := fun s : ℝ => W s.toNNReal) fun s _ _ => rfl
  have hWr : Continuous (fun s : ℝ => W s.toNNReal) := hW.comp continuous_real_toNNReal
  have hWr0 : (fun s : ℝ => W s.toNNReal) 0 = 0 := by
    show W (0 : ℝ).toNNReal = 0
    rw [Real.toNNReal_zero, hW0]
  rintro ⟨u, hu⟩
  have hz : (fun s : ℝ => η s.toNNReal) (t : ℝ) = (x : ℂ) := by
    show η (t : ℝ).toNNReal = x
    rw [Real.toNNReal_coe, hηt]
  have h := N2_7Run.lt_of_exposed hWr hWr0 hηT t.coe_nonneg (NNReal.coe_lt_coe.2 htT) hz hq hu
  linarith

/-- The right side for a stage. -/
theorem not_exposed_right {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {x q : ℝ} (hη : a.η t = (x : ℂ))
    (hq : 0 < q) (hqx : q < x) : ¬ a.toDrive.exposed q t :=
  not_exposed_core hg.1 hW hW0 ht hη hq hqx

/-- The left side for a stage, by reflection. -/
theorem not_exposed_left {a : Stage} (hg : a.generated) (hW : Continuous a.W)
    (hW0 : a.W 0 = 0) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < a.life) {x q : ℝ} (hη : a.η t = (x : ℂ))
    (hq : q < 0) (hxq : x < q) : ¬ a.toDrive.exposed q t := by
  intro hex
  have hex' := (N15_2.exposed_negDrive a.toDrive q t).2 hex
  have hR := InteractingSLE.LP.isGeneratingTrace_reflect hg.1
  have hR0 : (-a.W) 0 = 0 := by simp [hW0]
  refine not_exposed_core hR hW.neg hR0 ht (x := -x) (q := -q) ?_ (by linarith) (by linarith) hex'
  simp [InteractingSLE.LP.reflectC, hη]

/-- **Along one stage**: if every rational of `J ⊆ s.ray` stays exposed before the lifetime and
the end point at a finite lifetime is not in `J`, no value `η t`, `t ≤ life`, lies in `J`. -/
theorem side_path {a : Stage} (hg : a.generated) (hW : Continuous a.W) (hW0 : a.W 0 = 0)
    {s : Side} {J : Set ℝ} (hJ : IsOpen J) (hJs : J ⊆ s.ray)
    (hexp : ∀ q : ℚ, (q : ℝ) ∈ J → ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.toDrive.exposed q t)
    (hend : a.life ≠ ⊤ → ∀ x ∈ J, a.η a.life.toNNReal ≠ (x : ℂ)) :
    ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → ∀ x ∈ J, a.η t ≠ (x : ℂ) := by
  intro t ht x hx hη
  rcases ht.lt_or_eq with hlt | heq
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ x hx
    have hxs : 0 < s.sign * x := hJs hx
    cases s with
    | left =>
      have hx0 : x < 0 := by simp only [Side.sign] at hxs; linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show x < min (x + ε) 0 from lt_min (by linarith) hx0)
      have hq0 : (q : ℝ) < 0 := hq2.trans_le (min_le_right _ _)
      have hqJ : (q : ℝ) ∈ J := hball (by
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith, hq2.trans_le (min_le_left _ _)⟩)
      exact not_exposed_left hg hW hW0 hlt hη hq0 hq1 (hexp q hqJ t hlt)
    | right =>
      have hx0 : 0 < x := by simp only [Side.sign] at hxs; linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
        (show max (x - ε) 0 < x from max_lt (by linarith) hx0)
      have hq0 : (0 : ℝ) < q := (le_max_right _ _).trans_lt hq1
      have hqJ : (q : ℝ) ∈ J := hball (by
        rw [Real.ball_eq_Ioo]
        exact ⟨(le_max_left _ _).trans_lt hq1, by linarith⟩)
      exact not_exposed_right hg hW hW0 hlt hη hq0 hq2 (hexp q hqJ t hlt)
  · have hl : a.life ≠ ⊤ := by rw [← heq]; exact ENNReal.coe_ne_top
    have ht' : a.life.toNNReal = t := by rw [← heq]; rfl
    exact hend hl x hx (by rw [ht']; exact hη)

/-- **Node 5.1 on either side** from the two stage statements: rationals of `J` stay exposed
before the lifetime, and the end point at a finite lifetime is not in `J`. -/
theorem n5_1_side {k : ℝ} {w : Word} {s : Side} {J : Set ℝ} (hk : ordinary k) (hw : w.ready)
    (hJ : IsOpen J) (hJs : J ⊆ s.ray)
    (hcore : ∀ q : ℚ, (q : ℝ) ∈ J → ∀ᵐ a ∂stageLaw k w,
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.toDrive.exposed q t)
    (hend : ∀ᵐ a ∂stageLaw k w, a.life ≠ ⊤ → ∀ x ∈ J, a.η a.life.toNNReal ≠ (x : ℂ)) :
    ∀ᵐ c ∂chordal k w, Disjoint c.realTrace J := by
  have hc : ∀ᵐ a ∂stageLaw k w, ∀ q : ℚ, (q : ℝ) ∈ J →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < a.life → a.toDrive.exposed q t := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : (q : ℝ) ∈ J
    · filter_upwards [hcore q hq] with a ha _ using ha
    · exact Eventually.of_forall fun a h => absurd h hq
  refine n5_1_of_stage hk hw hJ ?_
  filter_upwards [hc, hend] with a ha he hd
  exact side_path hd.1 hd.2.1 hd.2.2 hJ hJs ha he

end IGBlueprint.Lib.N5_1
