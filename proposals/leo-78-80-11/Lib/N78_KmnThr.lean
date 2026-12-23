import IGBlueprint.Lib.N78_KmnTxt
import IGBlueprint.Lib.N51_2FinSet
import IGBlueprint.Lib.N4_5M

/-!
# Node 78.1, sub-part E0: `thin_through`

A thin trace stays thin when the curve is stopped on a closed set. The trace gets smaller, and the property is
Borel in the curve: the area of the neighbourhood is monotone in the width, so countably many exponents,
constants and widths decide.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N78_Kmn

open IGBlueprint IGBlueprint.Lib IGBlueprint.E3

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem measurableSet_nonempty : MeasurableSet {c : Curve | c.finiteTrace.Nonempty} := by
  have e : {c : Curve | c.finiteTrace.Nonempty} = ⋃ q : ℚ, {c : Curve | c.run q ∈ pt '' (univ : Set ℂ)} := by
    ext c
    rw [mem_iUnion]
    have := N4_5M.finiteTrace_inter_nonempty_iff c isOpen_univ
    rwa [inter_univ] at this
  rw [e]
  exact MeasurableSet.iUnion fun q =>
    (N1_1.measurable_run _) (OnePoint.isOpenMap_coe univ isOpen_univ).measurableSet

theorem joint_meas {u : ℂ → Curve → ℝ} (hc : ∀ c, Continuous fun z => u z c) (hm : ∀ z, Measurable (u z)) :
    Measurable fun p : Curve × ℂ => u p.2 p.1 :=
  (measurable_uncurry_of_continuous_of_measurable hc hm).comp measurable_swap

/-- The neighbourhood of the trace is Borel in the curve and the point. -/
theorem measurableSet_near (ε : ℝ) :
    MeasurableSet {p : Curve × ℂ | ∃ y : ℂ, pt y ∈ p.1.trace ∧ dist p.2 y ≤ ε} := by
  have h1 : Measurable fun p : Curve × ℂ => Metric.infDist p.2 p.1.finiteTrace :=
    joint_meas (u := fun z c => Metric.infDist z c.finiteTrace) (fun c => Metric.continuous_infDist_pt _)
      N51_2Fin.measurable_infDist
  have h2 : MeasurableSet {p : Curve × ℂ | p.1.finiteTrace.Nonempty} := measurable_fst measurableSet_nonempty
  have h3 : MeasurableSet {p : Curve × ℂ | Metric.infDist p.2 p.1.finiteTrace ≤ ε} :=
    measurableSet_le h1 measurable_const
  suffices e : {p : Curve × ℂ | ∃ y : ℂ, pt y ∈ p.1.trace ∧ dist p.2 y ≤ ε} =
      {p : Curve × ℂ | p.1.finiteTrace.Nonempty} ∩ {p | Metric.infDist p.2 p.1.finiteTrace ≤ ε} by
    rw [e]
    exact h2.inter h3
  ext p
  constructor
  · rintro ⟨y, hy, hd⟩
    exact ⟨⟨y, hy⟩, (Metric.infDist_le_dist_of_mem (s := p.1.finiteTrace) hy).trans hd⟩
  · rintro ⟨hn, hd⟩
    obtain ⟨y, hy, he⟩ := (N4_5K.isClosed_finiteTrace p.1).exists_infDist_eq_dist hn p.2
    exact ⟨y, hy, he ▸ hd⟩

theorem measurable_area {K : Set ℂ} (hK : IsCompact K) (ε : ℝ) :
    Measurable fun c : Curve => volume (nearTrace K c ε) :=
  measurable_measure_prodMk_left ((measurable_snd hK.measurableSet).inter (measurableSet_near ε))

/-- Thinness, read at countably many exponents, constants and widths. -/
theorem thin_iff (K : Set ℂ) (c : Curve) :
    (∃ α C : ℝ, 0 < α ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearTrace K c ε) ≤ ENNReal.ofReal (C * ε ^ α)) ↔
      ∃ m : ℕ, ∀ j : ℕ, volume (nearTrace K c (1 / ((j : ℝ) + 1))) ≤
        ENNReal.ofReal (m * (1 / ((j : ℝ) + 1)) ^ (1 / ((m : ℝ) + 1))) := by
  constructor
  · rintro ⟨α, C, hα, h⟩
    obtain ⟨m, hm⟩ := exists_nat_ge (max C (1 / α))
    refine ⟨m, fun j => (h _ ⟨by positivity, ?_⟩).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have h1 : (1 : ℝ) / (j + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have h2 : 1 / ((m : ℝ) + 1) ≤ α := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 1 / α ≤ m := (le_max_right _ _).trans hm
      rw [div_le_iff₀ hα] at h3
      nlinarith
    exact mul_le_mul ((le_max_left _ _).trans hm) (Real.rpow_le_rpow_of_exponent_ge (by positivity) h1 h2)
      (by positivity) (Nat.cast_nonneg _)
  · rintro ⟨m, h⟩
    refine ⟨1 / ((m : ℝ) + 1), 2 * m, by positivity, fun ε hε => ?_⟩
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℕ, ε ≤ 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 2 * ε := by
      have h1 : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε.1, one_mul]; exact hε.2
      have h2 : 1 ≤ ⌊1 / ε⌋₊ := Nat.one_le_floor_iff _ |>.2 h1
      have h3 : ((⌊1 / ε⌋₊ - 1 : ℕ) : ℝ) + 1 = ⌊1 / ε⌋₊ := by
        rw [Nat.cast_sub h2]; ring
      have h4 : (1 : ℝ) ≤ ⌊1 / ε⌋₊ := by exact_mod_cast h2
      refine ⟨⌊1 / ε⌋₊ - 1, ?_, ?_⟩
      · rw [h3, le_div_iff₀ (by positivity)]
        have := Nat.floor_le (zero_le_one.trans h1)
        rw [le_div_iff₀ hε.1] at this
        linarith
      · rw [h3, div_le_iff₀ (by positivity)]
        have := Nat.lt_floor_add_one (1 / ε)
        rw [div_lt_iff₀ hε.1] at this
        nlinarith [hε.1]
    have h0 : nearTrace K c ε ⊆ nearTrace K c (1 / ((j : ℝ) + 1)) := fun z hz =>
      ⟨hz.1, hz.2.imp fun y hy => ⟨hy.1, hy.2.trans hj1⟩⟩
    refine (measure_mono h0).trans
      ((h j).trans (ENNReal.ofReal_le_ofReal ?_))
    have hp : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h5 : (1 / ((j : ℝ) + 1)) ^ (1 / ((m : ℝ) + 1)) ≤ 2 * ε ^ (1 / ((m : ℝ) + 1)) := by
      refine (Real.rpow_le_rpow (by positivity) hj2 hp.le).trans ?_
      rw [Real.mul_rpow zero_le_two hε.1.le]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hε.1.le _)
      refine (Real.rpow_le_rpow_of_exponent_le one_le_two (?_ : _ ≤ (1 : ℝ))).trans_eq (Real.rpow_one 2)
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    calc (m : ℝ) * (1 / ((j : ℝ) + 1)) ^ (1 / ((m : ℝ) + 1)) ≤ m * (2 * ε ^ (1 / ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
      _ = 2 * m * ε ^ (1 / ((m : ℝ) + 1)) := by ring

theorem measurableSet_thin {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {c : Curve | ∃ α C : ℝ, 0 < α ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearTrace K c ε) ≤ ENNReal.ofReal (C * ε ^ α)} := by
  simp only [thin_iff, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun j =>
    measurableSet_le (measurable_area hK _) measurable_const

end IGBlueprint.Lib.N78_Kmn

namespace IGBlueprint.E3

/-- Thin traces pass to the stopped curve. -/
theorem thin_through (ν : Measure Curve) (S : Set Sph) (hS : IsClosed S)
    (htr : ∀ c : Curve, (c.through S).trace ⊆ c.trace) (hthin : ThinTrace ν) :
    ThinTrace (ν.map fun c => c.through S) := by
  intro K hK hKH
  refine (ae_map_iff (Lib.N37_3.measurable_through hS).aemeasurable
    (Lib.N78_Kmn.measurableSet_thin hK)).2 ?_
  filter_upwards [hthin K hK hKH] with c ⟨α, C, hα, h⟩
  refine ⟨α, C, hα, fun ε hε => (measure_mono ?_).trans (h ε hε)⟩
  exact fun z hz => ⟨hz.1, hz.2.imp fun y hy => ⟨htr c hy.1, hy.2⟩⟩

end IGBlueprint.E3

#print axioms IGBlueprint.E3.thin_through
