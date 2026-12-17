import IGBlueprint.Lib.N20_1Level
import IGBlueprint.Lib.N20_1Z

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N20_1

/-- First visit in the specified compact interval, clipped at its right endpoint. -/
def levelStop (b : ℝ) (s T : ℝ≥0) (r : Radial) : ℝ≥0 :=
  sInf (insert T (Icc s T ∩ r.oneGap ⁻¹' {b}))

theorem levelStop_le (b : ℝ) (s T : ℝ≥0) (r : Radial) : levelStop b s T r ≤ T :=
  csInf_le (OrderBot.bddBelow _) (mem_insert _ _)

theorem le_levelStop {s T : ℝ≥0} (hst : s ≤ T) (b : ℝ) (r : Radial) : s ≤ levelStop b s T r :=
  le_csInf ⟨T, mem_insert _ _⟩ fun u hu => by
    rcases mem_insert_iff.1 hu with rfl | h
    · exact hst
    · exact h.1.1

theorem levelStop_le_iff {b : ℝ} {s T t : ℝ≥0} {r : Radial} (hc : Continuous r.oneGap)
    (ht : t < T) :
    levelStop b s T r ≤ t ↔ ∃ u ∈ Icc s t, r.oneGap u = b := by
  have hcl : IsClosed (insert T (Icc s T ∩ r.oneGap ⁻¹' {b})) :=
    singleton_union ▸ isClosed_singleton.union (isClosed_Icc.inter (isClosed_singleton.preimage hc))
  have hmem : levelStop b s T r ∈ insert T (Icc s T ∩ r.oneGap ⁻¹' {b}) :=
    hcl.csInf_mem ⟨T, mem_insert _ _⟩ (OrderBot.bddBelow _)
  constructor
  · intro h
    rcases mem_insert_iff.1 hmem with he | he
    · exact (not_le_of_gt ht (he ▸ h)).elim
    · exact ⟨_, ⟨he.1.1, h⟩, he.2⟩
  · rintro ⟨u, hu, h⟩
    have hum : u ∈ insert T (Icc s T ∩ r.oneGap ⁻¹' {b}) :=
      mem_insert_of_mem _ ⟨⟨hu.1, hu.2.trans ht.le⟩, h⟩
    exact (csInf_le (OrderBot.bddBelow _) hum).trans hu.2

private def levelSample (s t : ℝ≥0) (u : ℝ) : ℝ≥0 :=
  min t (max s u.toNNReal)

private theorem levelSample_mem {s t : ℝ≥0} (hst : s ≤ t) (u : ℝ) :
    levelSample s t u ∈ Icc s t :=
  ⟨le_min hst (le_max_left _ _), min_le_left _ _⟩

/-- A continuous gap visits the level on a compact interval exactly when its rational
samples approach the level arbitrarily closely. -/
theorem exists_visit_iff_samples {X : Angle} (hX : Continuous X) {s t : ℝ≥0} (hst : s ≤ t)
    (b : ℝ) :
    (∃ u ∈ Icc s t, X u = b) ↔
      ∀ n : ℕ, ∃ q : ℚ, |X (levelSample s t q) - b| ≤ 1 / ((n : ℝ) + 1) := by
  constructor
  · rintro ⟨u, hu, he⟩ n
    have hsamp : Continuous (levelSample s t) :=
      continuous_const.min (continuous_const.max continuous_real_toNNReal)
    have hsu : levelSample s t u = u := by
      simp only [levelSample, Real.toNNReal_coe, max_eq_right hu.1, min_eq_right hu.2]
    have hcl : (u : ℝ) ∈ closure (range (fun q : ℚ => (q : ℝ))) := Rat.denseRange_cast (u : ℝ)
    have hnear : ∀ᶠ x : ℝ in 𝓝 (u : ℝ), |X (levelSample s t x) - b| < 1 / ((n : ℝ) + 1) := by
      have hcont : ContinuousAt (fun x : ℝ => |X (levelSample s t x) - b|) (u : ℝ) :=
        ((hX.comp hsamp).sub (show Continuous (fun _ : ℝ => b) from continuous_const)).abs.continuousAt
      have hmem : Iio (1 / ((n : ℝ) + 1)) ∈ 𝓝 (|X (levelSample s t u) - b|) := by
        rw [hsu, he, sub_self, abs_zero]
        exact Iio_mem_nhds (by positivity)
      exact hcont.eventually hmem
    obtain ⟨x, ⟨q, rfl⟩, hx⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually hnear).exists
    exact ⟨q, hx.le⟩
  · intro h
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst)
      ((hX.sub continuous_const).abs.continuousOn (s := Icc s t))
    refine ⟨u, hu, ?_⟩
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
    obtain ⟨q, hq⟩ := h n
    exact (not_lt_of_ge ((hmin (levelSample_mem hst q)).trans hq)) hn

private theorem measurable_gap_past {u t : ℝ≥0} (hu : u ≤ t) :
    Measurable[observed (fun r : Radial => r.past t)] (fun r => r.oneGap u) := by
  let F (h : N20_1Z.Hist) : ℝ := h.2.1 0 u - h.1 u
  have hm : Measurable F :=
    ((measurable_pi_apply u).comp ((measurable_pi_apply 0).comp
      (measurable_fst.comp measurable_snd))).sub ((measurable_pi_apply u).comp measurable_fst)
  have he : (fun r : Radial => r.oneGap u) = F ∘ fun r => r.past t := by
    funext r
    simp [F, Radial.oneGap, Radial.past, min_eq_right hu]
  rw [he]
  exact hm.comp (Measurable.of_comap_le le_rfl)

theorem recordStop_levelStop {P : Measure Radial} (hcont : ∀ᵐ r ∂P, Continuous r.oneGap)
    (b : ℝ) {s T : ℝ≥0} (hst : s ≤ T) : RecordStop P Radial.past (levelStop b s T) := by
  have hknown (t : ℝ≥0) :
      Known P (observed fun r : Radial => r.past t) {r | levelStop b s T r ≤ t} := by
    rcases lt_or_ge t s with hts | hst'
    · refine ⟨∅, @MeasurableSet.empty _ (observed fun r : Radial => r.past t), .of_forall fun r => ?_⟩
      simpa using not_le_of_gt (hts.trans_le (le_levelStop hst b r))
    rcases lt_or_ge t T with htT | hTt
    · let E := {r : Radial | ∀ n : ℕ, ∃ q : ℚ,
          |r.oneGap (levelSample s t q) - b| ≤ 1 / ((n : ℝ) + 1)}
      refine ⟨E, ?_, ?_⟩
      · have he : E = ⋂ n : ℕ, ⋃ q : ℚ, {r : Radial |
            |r.oneGap (levelSample s t q) - b| ≤ 1 / ((n : ℝ) + 1)} := by
          ext r
          simp [E]
        rw [he]
        letI : MeasurableSpace Radial := observed fun r : Radial => r.past t
        refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
        exact measurableSet_le
          (((measurable_gap_past (min_le_left t (max s (q : ℝ).toNNReal))).sub measurable_const).abs)
          measurable_const
      · filter_upwards [hcont] with r hr
        change levelStop b s T r ≤ t ↔ r ∈ E
        exact (levelStop_le_iff hr htT).trans (exists_visit_iff_samples hr hst' b)
    · refine ⟨univ, @MeasurableSet.univ _ (observed fun r : Radial => r.past t), .of_forall fun r => ?_⟩
      simpa using (levelStop_le b s T r).trans hTt
  refine ⟨?_, hknown⟩
  have hnull (t : ℝ≥0) : NullMeasurableSet {r | levelStop b s T r ≤ t} P := by
    obtain ⟨E, hE, he⟩ := hknown t
    exact ⟨E, (N20_1Z.measurable_past t).comap_le E hE, he.mono fun _ h => propext h⟩
  have h := measurable_of_Iic (δ := NullMeasurableSpace Radial P) (f := levelStop b s T) hnull
  exact (show NullMeasurable (levelStop b s T) P from fun E hE => h hE).aemeasurable

end IGBlueprint.Lib.N20_1
