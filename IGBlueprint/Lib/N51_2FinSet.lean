import IGBlueprint.Lib.N51_2FinArc
import IGBlueprint.Lib.N15_4FinStop
import IGBlueprint.Lib.N5_2FinN
import IGBlueprint.Lib.N4_7Meas

/-!
# Node 51.2: closed sets and measurable events of curves

`visitBefore P Q`: the curves which visit `P` before they visit `Q`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N51_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N15_4Fin (setStop ft_mem ft_le rep_ft)

local notation "I" => unitInterval

/-- The curves which visit `P` before they visit `Q`. -/
def visitBefore (P Q : Set Sph) : Set Curve := {c | ∃ t ∈ I, (∀ s ∈ Icc 0 t, c.run s ∉ Q) ∧ c.run t ∈ P}

theorem run_ft {K : Set Sph} (hK : IsClosed K) {c : Curve} (h : ∃ t ∈ I, c.run t ∈ K) : c.run (c.firstTime K) ∈ K := by
  obtain ⟨t, ht, h1⟩ := h
  have h2 : c.rep ⟨t, ht⟩ ∈ K := by rw [← N17_2Chart.run_coe]; exact h1
  have := rep_ft hK ⟨_, h2⟩
  rwa [← N17_2Chart.run_coe] at this

theorem ft_le' {K : Set Sph} {c : Curve} {t : ℝ} (ht : t ∈ I) (h1 : c.run t ∈ K) : c.firstTime K ≤ t := by
  have h2 : c.rep ⟨t, ht⟩ ∈ K := by rw [← N17_2Chart.run_coe]; exact h1
  exact ft_le h2

theorem measurable_visits {K : Set Sph} (hK : IsClosed K) : MeasurableSet {c : Curve | ∃ t ∈ I, c.run t ∈ K} := by
  have h := (N15_4Fin.setStop_valid hK).1
  convert h using 1
  ext c
  constructor
  · rintro ⟨t, ht, h1⟩
    exact ⟨⟨t, ht⟩, by rw [← N17_2Chart.run_coe]; exact h1⟩
  · rintro ⟨t, h1⟩
    exact ⟨t, t.2, by rw [N17_2Chart.run_coe]; exact h1⟩

theorem measurable_visitBefore {P Q : Set Sph} (hP : IsClosed P) (hQ : IsClosed Q) : MeasurableSet (visitBefore P Q) := by
  have e : visitBefore P Q = {c | ∃ t ∈ I, c.run t ∈ P} ∩ ({c | ∃ t ∈ I, c.run t ∈ Q}ᶜ ∪
      {c : Curve | c.firstTime P < c.firstTime Q}) := by
    ext c
    constructor
    · rintro ⟨t, ht, h1, h2⟩
      refine ⟨⟨t, ht, h2⟩, ?_⟩
      by_cases h3 : ∃ t ∈ I, c.run t ∈ Q
      · refine Or.inr ((ft_le' ht h2).trans_lt (not_le.1 fun h4 => ?_))
        exact h1 _ ⟨(ft_mem Q c).1, h4⟩ (run_ft hQ h3)
      · exact Or.inl h3
    · rintro ⟨h1, h2⟩
      refine ⟨_, ft_mem P c, fun s hs h3 => ?_, run_ft hP h1⟩
      have hsI : s ∈ I := ⟨hs.1, hs.2.trans (ft_mem P c).2⟩
      rcases h2 with h2 | h2
      · exact h2 ⟨s, hsI, h3⟩
      · exact absurd (hs.2.trans_lt h2) (not_lt.2 (ft_le' hsI h3))
  rw [e]
  exact (measurable_visits hP).inter ((measurable_visits hQ).compl.union
    (measurableSet_lt (N37_3.measurable_firstTime hP) (N37_3.measurable_firstTime hQ)))

theorem measurable_infDist (z : ℂ) : Measurable fun c : Curve => Metric.infDist z c.finiteTrace := by
  refine measurable_of_Iio fun a => ?_
  have h0 : MeasurableSet {c : Curve | c.finiteTrace.Nonempty} := by
    have e : {c : Curve | c.finiteTrace.Nonempty} = ⋃ n : ℕ, {c : Curve | Metric.closedBall (0 : ℂ) n ∩ c.finiteTrace ⊆ ∅}ᶜ := by
      ext c
      rw [mem_iUnion]
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
        exact ⟨n, fun h => h ⟨mem_closedBall_zero_iff.2 hn, hx⟩⟩
      · rintro ⟨n, hn⟩
        by_contra h
        exact hn fun x hx => h ⟨x, hx.2⟩
    rw [e]
    exact MeasurableSet.iUnion fun n => (N4_7Meas.measurableSet_sub (isCompact_closedBall _ _) isOpen_empty).compl
  have h1 : MeasurableSet {c : Curve | ∃ x ∈ c.finiteTrace, dist z x < a} := by
    have e : {c : Curve | ∃ x ∈ c.finiteTrace, dist z x < a} =
        ⋃ n : ℕ, {c : Curve | Metric.closedBall z (a - 1 / ((n : ℝ) + 1)) ∩ c.finiteTrace ⊆ ∅}ᶜ := by
      ext c
      rw [mem_iUnion]
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
        refine ⟨n, fun h' => h' ⟨Metric.mem_closedBall.2 ?_, hx⟩⟩
        rw [dist_comm]
        linarith
      · rintro ⟨n, hn⟩
        by_contra h
        refine hn fun x hx => h ⟨x, hx.2, ?_⟩
        have h1 := Metric.mem_closedBall.1 hx.1
        rw [dist_comm] at h1
        have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [e]
    exact MeasurableSet.iUnion fun n => (N4_7Meas.measurableSet_sub (isCompact_closedBall _ _) isOpen_empty).compl
  have e : (fun c : Curve => Metric.infDist z c.finiteTrace) ⁻¹' Iio a =
      ({c : Curve | c.finiteTrace.Nonempty} ∩ {c : Curve | ∃ x ∈ c.finiteTrace, dist z x < a}) ∪
        ({c : Curve | c.finiteTrace.Nonempty}ᶜ ∩ {_c | 0 < a}) := by
    ext c
    by_cases h : c.finiteTrace.Nonempty
    · simp only [mem_preimage, mem_Iio, Metric.infDist_lt_iff h, mem_union, mem_inter_iff, mem_ofPred_eq, h, true_and,
        mem_compl_iff, not_true, false_and, or_false]
    · have h' := not_nonempty_iff_eq_empty.1 h
      simp only [mem_preimage, mem_Iio, h', Metric.infDist_empty, mem_union, mem_inter_iff, mem_ofPred_eq, Set.not_nonempty_empty,
        false_and, mem_compl_iff, not_false_iff, true_and, false_or]
  rw [e]
  exact (h0.inter h1).union (h0.compl.inter (MeasurableSet.const _))

/-! ### Rays -/

/-- The closed ray to the right of `D`, with the point at infinity. -/
def rayR (D : ℝ) : Set Sph := insert pole (realPt '' Ici D)

/-- The closed ray to the left of `D`, with the point at infinity. -/
def rayL (D : ℝ) : Set Sph := insert pole (realPt '' Iic D)

theorem image_real {S : Set ℝ} : realPt '' S = pt '' ((fun x : ℝ => (x : ℂ)) '' S) := by rw [image_image]; rfl

theorem isClosed_rayR (D : ℝ) : IsClosed (rayR D) := by
  unfold rayR
  rw [image_real]
  exact N5_2Fin.isClosed_insert_pole (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici)

theorem isClosed_rayL (D : ℝ) : IsClosed (rayL D) := by
  unfold rayL
  rw [image_real]
  exact N5_2Fin.isClosed_insert_pole (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Iic)

theorem continuous_realPt : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal

theorem real_cl (x : ℝ) : realPt x ∈ closure half := by
  exact (N4_5B.realPt_mem_frontier x).1

theorem tendsto_realPt_top : Tendsto realPt atTop (𝓝 pole) := by
  have h : Tendsto (fun x : ℝ => (x : ℂ)) atTop (Filter.coclosedCompact ℂ) := by
    rw [Filter.coclosedCompact_eq_cocompact]
    exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact.mono_left atTop_le_cocompact
  exact OnePoint.tendsto_coe_infty.comp h

theorem isPreconnected_rayR (D : ℝ) : IsPreconnected (rayR D) := by
  refine (isPreconnected_Ici.image realPt continuous_realPt.continuousOn).subset_closure (subset_insert _ _) ?_
  rintro x (rfl | hx)
  · exact mem_closure_of_tendsto tendsto_realPt_top ((eventually_ge_atTop D).mono fun x hx => ⟨x, hx, rfl⟩)
  · exact subset_closure hx

theorem rayR_sub (D : ℝ) : rayR D ⊆ closure half := by
  rintro _ (rfl | ⟨x, -, rfl⟩)
  · exact N4_5.pole_mem_closure_half
  · exact real_cl x

end IGBlueprint.Lib.N51_2Fin
