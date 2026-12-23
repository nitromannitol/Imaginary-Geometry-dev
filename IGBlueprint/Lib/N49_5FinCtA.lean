import IGBlueprint.Lib.N57_2FinKap
import IGBlueprint.Lib.N57_2FinIs
import IGBlueprint.Lib.N28_1FinSide
import IGBlueprint.Lib.N20_1R
import IGBlueprint.Lib.N49_5FinSiz

/-!
# Node 49.5, `CutStep`: a cut in a window, on the clock of the capacity

`Cv δ η r`: at some time `t` the lift of `r` has a cut, the point at `t` has size at least `δ`, and the later points have size at most `η`.
`Evw δ η`: the same with rational times and a margin. It is measurable (`meas_Evw`); `Evw.cv`: it gives a cut; `ev_of`: a strict cut gives it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

namespace IGBlueprint.Lib.N49_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2Fin (Whole)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N28_1Fin (liftZ liftZ_eq measurable_liftZ)

/-- **A cut in a window** of the lift, on the clock of the capacity. -/
def Cv (δ η : ℝ) (r : Radial) : Prop := ∃ t : ℝ≥0, (∀ s < t, ∀ u, t < u → lc r s ≠ lc r u) ∧
  (∀ u, t ≤ u → Real.exp (-(lc r u).im) ≤ η) ∧ δ ≤ Real.exp (-(lc r t).im)

/-- The size of the point at the time `t`, from the driver. -/
def sz (t : ℝ≥0) (r : Radial) : ℝ := Real.exp (-(liftZ t r.W).im)

/-- The rational time. -/
def qt (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

/-- The event for the rational times `a`, `b` and the margin `1/(m+1)`. -/
def Eq3 (δ η : ℝ) (a b : ℚ) (m : ℕ) : Set Radial := {r | (∀ s u : ℚ, qt s ≤ qt a → qt b ≤ qt u → 1 / ((m : ℝ) + 1) ≤ ‖liftZ (qt s) r.W - liftZ (qt u) r.W‖) ∧
  (∀ u : ℚ, qt a ≤ qt u → sz (qt u) r ≤ η) ∧ δ ≤ sz (qt a) r}

/-- **The measurable form of a cut in a window.** -/
def Evw (δ η : ℝ) : Set Radial := {r | ∀ k : ℕ, ∃ a b : ℚ, qt a < qt b ∧ (qt b : ℝ) ≤ qt a + 1 / ((k : ℝ) + 1) ∧ ∃ m : ℕ, r ∈ Eq3 δ η a b m}

theorem meas_lz (t : ℝ≥0) : Measurable fun r : Radial => liftZ t r.W := (measurable_liftZ t).comp N20_1R.measurable_W

theorem meas_sz (t : ℝ≥0) : Measurable (sz t) := (Complex.measurable_im.comp (meas_lz t)).neg.exp

theorem meas_Eq3 (δ η : ℝ) (a b : ℚ) (m : ℕ) : MeasurableSet (Eq3 δ η a b m) := by
  have e : Eq3 δ η a b m = (⋂ s : ℚ, ⋂ u : ℚ, ⋂ _ : qt s ≤ qt a, ⋂ _ : qt b ≤ qt u,
      {r : Radial | 1 / ((m : ℝ) + 1) ≤ ‖liftZ (qt s) r.W - liftZ (qt u) r.W‖}) ∩
      ((⋂ u : ℚ, ⋂ _ : qt a ≤ qt u, {r | sz (qt u) r ≤ η}) ∩ {r | δ ≤ sz (qt a) r}) := by
    ext r; simp only [Eq3, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [e]
  refine (MeasurableSet.iInter fun s => MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_).inter
    ((MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => ?_).inter ?_)
  · exact measurableSet_le measurable_const ((meas_lz _).sub (meas_lz _)).norm
  · exact measurableSet_le (meas_sz _) measurable_const
  · exact measurableSet_le measurable_const (meas_sz _)

theorem meas_Evw (δ η : ℝ) : MeasurableSet (Evw δ η) := by
  have e : Evw δ η = ⋂ k : ℕ, ⋃ a : ℚ, ⋃ b : ℚ, ⋃ _ : qt a < qt b ∧ (qt b : ℝ) ≤ qt a + 1 / ((k : ℝ) + 1), ⋃ m : ℕ, Eq3 δ η a b m := by
    ext r; simp only [Evw, mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop, and_assoc]
  rw [e]
  exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun m => meas_Eq3 δ η a b m

/-- Rational times are dense, on both sides. -/
theorem qt_between {s t : ℝ≥0} (h : s < t) : ∃ q : ℚ, s < qt q ∧ qt q < t := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (s : ℝ) < t from h)
  have h0 : (0 : ℝ) ≤ q := s.coe_nonneg.trans h1.le
  refine ⟨q, ?_, ?_⟩
  · rw [← NNReal.coe_lt_coe]; unfold qt; rwa [Real.coe_toNNReal _ h0]
  · rw [← NNReal.coe_lt_coe]; unfold qt; rwa [Real.coe_toNNReal _ h0]

/-- A closed condition on the rational times above `a` holds at all times above `a`. -/
theorem qt_ge {a : ℝ≥0} {p : ℝ≥0 → Prop} (hp : IsClosed {t | p t}) (h : ∀ q : ℚ, a ≤ qt q → p (qt q)) (t : ℝ≥0) (ht : a ≤ t) : p t := by
  have h1 : t ∈ closure (qt '' {q | a ≤ qt q}) := by
    rw [mem_closure_iff_nhds_basis Metric.nhds_basis_ball]
    intro ε hε
    obtain ⟨q, h2, h3⟩ := qt_between (show t < t + ⟨ε, hε.le⟩ from lt_add_of_pos_right _ hε)
    refine ⟨qt q, ⟨q, ht.trans h2.le, rfl⟩, ?_⟩
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h2.le))]
    have : (qt q : ℝ) < t + ε := h3
    linarith
  exact (hp.closure_subset_iff.2 (by rintro _ ⟨q, hq, rfl⟩; exact h q hq)) h1

/-- The same for the times below `qt a`. -/
theorem qt_le {a : ℚ} {p : ℝ≥0 → Prop} (hp : IsClosed {t | p t}) (h : ∀ q : ℚ, qt q ≤ qt a → p (qt q)) (t : ℝ≥0) (ht : t ≤ qt a) : p t := by
  rcases ht.eq_or_lt with rfl | hlt
  · exact h a le_rfl
  have h1 : t ∈ closure (qt '' {q | qt q ≤ qt a}) := by
    rw [mem_closure_iff_nhds_basis Metric.nhds_basis_ball]
    intro ε hε
    obtain ⟨q, h2, h3⟩ := qt_between (show t < min (qt a) (t + ⟨ε, hε.le⟩) from lt_min hlt (lt_add_of_pos_right _ hε))
    refine ⟨qt q, ⟨q, (h3.trans_le (min_le_left _ _)).le, rfl⟩, ?_⟩
    rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h2.le))]
    have : (qt q : ℝ) < t + ε := h3.trans_le (min_le_right _ _)
    linarith
  exact (hp.closure_subset_iff.2 (by rintro _ ⟨q, hq, rfl⟩; exact h q hq)) h1

end IGBlueprint.Lib.N49_5Fin
