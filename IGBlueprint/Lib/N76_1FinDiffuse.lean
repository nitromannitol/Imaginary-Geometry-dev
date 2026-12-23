import IGBlueprint.Lib.N76_1VagueReader
import IGBlueprint.Lib.N76_1FinDefs
import IGBlueprint.Lib.N76_1

/-!
# Node 76.1: `diffuseSupport` is a Borel property of the measure

* `small_balls`: a measure without atoms, finite on a compact set, gives small mass to all small balls
  at once.
* `measurableSet_diffuse`: among the measures carried by an open set and finite on its compact
  subsets, those without atoms and with full support form the trace of a Borel set.
* `localVague_unique`: a local dyadic limit is unique.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N76_1Fin

open N76_1VagueLocal N76_1VagueCertificate

variable {X : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

omit [ProperSpace X] [SecondCountableTopology X] in
theorem small_balls {m : Measure X} {K : Set X} (hK : IsCompact K) (hmK : m K < ⊤)
    (h0 : ∀ x, m {x} = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ j : ℕ, ∀ x, m (K ∩ closedBall x ((j : ℝ) + 1)⁻¹) ≤ ε := by
  by_contra hcon
  push Not at hcon
  choose x hx using hcon
  have hne : ∀ j, ∃ y, y ∈ K ∩ closedBall (x j) ((j : ℝ) + 1)⁻¹ := fun j => by
    by_contra h
    push Not at h
    have he : K ∩ closedBall (x j) ((j : ℝ) + 1)⁻¹ = ∅ := eq_empty_iff_forall_notMem.2 h
    have := hx j
    rw [he, measure_empty] at this
    exact absurd this not_lt_zero
  choose y hy using hne
  obtain ⟨p, hpK, φ, hφ, hlim⟩ := hK.tendsto_subseq fun j => (hy j).1
  have hscale : Tendsto (fun j : ℕ => ((φ j : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact h1.comp hφ.tendsto_atTop
  have hball : ∀ δ : ℝ, 0 < δ → ε ≤ m (K ∩ closedBall p δ) := by
    intro δ hδ
    have h1 := hscale.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity))
    have h2 := (tendsto_iff_dist_tendsto_zero.1 hlim).eventually
      (gt_mem_nhds (show (0 : ℝ) < δ / 4 by positivity))
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    refine (hx (φ j)).le.trans (measure_mono (inter_subset_inter_right _ fun z hz => ?_))
    have h3 := mem_closedBall.1 hz
    have h4 := mem_closedBall.1 (hy (φ j)).2
    have h5 : dist z p ≤ dist z (x (φ j)) + dist (x (φ j)) (y (φ j)) + dist (y (φ j)) p :=
      dist_triangle4 _ _ _ _
    rw [dist_comm (x (φ j))] at h5
    have h6 : dist (y (φ j)) p < δ / 4 := hj2
    exact mem_closedBall.2 (by linarith)
  have hanti : Antitone fun n : ℕ => K ∩ closedBall p ((n : ℝ) + 1)⁻¹ := fun a b hab =>
    inter_subset_inter_right _ (closedBall_subset_closedBall (by gcongr))
  have hinf := tendsto_measure_iInter_atTop (μ := m)
    (fun n : ℕ => (hK.isClosed.inter isClosed_closedBall).measurableSet.nullMeasurableSet)
    hanti ⟨0, ((measure_mono inter_subset_left).trans_lt hmK).ne⟩
  have hsub : (⋂ n : ℕ, K ∩ closedBall p ((n : ℝ) + 1)⁻¹) ⊆ {p} := by
    intro z hz
    have h1 : ∀ n : ℕ, dist z p ≤ ((n : ℝ) + 1)⁻¹ := fun n => mem_closedBall.1 (mem_iInter.1 hz n).2
    have h2 : dist z p ≤ 0 := ge_of_tendsto' (by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) h1
    exact dist_le_zero.1 h2
  have hz : m (⋂ n : ℕ, K ∩ closedBall p ((n : ℝ) + 1)⁻¹) = 0 := measure_mono_null hsub (h0 p)
  have hge : ε ≤ m (⋂ n : ℕ, K ∩ closedBall p ((n : ℝ) + 1)⁻¹) :=
    ge_of_tendsto' hinf fun n => hball _ (by positivity)
  rw [hz] at hge
  exact absurd hε (not_lt.2 hge)

/-- Atomlessness and full support form a Borel condition. -/
theorem measurableSet_diffuse [Nonempty X] {D : Set X} (hD : IsOpen D) :
    ∃ E : Set (Measure X), MeasurableSet E ∧ ∀ m : Measure X, m Dᶜ = 0 →
      (∀ K ⊆ D, IsCompact K → m K < ⊤) → (m ∈ E ↔ diffuseSupport D m) := by
  obtain ⟨K, hK, hKD, hKm, hi, hU, hcov⟩ := exists_compact_cover hD
  let x : ℕ → X := TopologicalSpace.denseSeq X
  let E1 : Set (Measure X) := ⋂ n : ℕ, ⋂ k : ℕ, ⋃ j : ℕ, ⋂ i : ℕ,
    {m | m (K n ∩ closedBall (x i) ((j : ℝ) + 1)⁻¹) ≤ ((k : ℝ≥0∞) + 1)⁻¹}
  let b := {B ∈ TopologicalSpace.countableBasis X | B ⊆ D ∧ B.Nonempty}
  let E2 : Set (Measure X) := ⋂ B ∈ b, {m | 0 < m B}
  have hb : b.Countable := (TopologicalSpace.countable_countableBasis X).mono (sep_subset _ _)
  refine ⟨E1 ∩ E2, ?_, fun m hm0 hmK => ⟨?_, ?_⟩⟩
  · refine MeasurableSet.inter ?_ (MeasurableSet.biInter hb fun B hB => ?_)
    · refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun k => MeasurableSet.iUnion fun j =>
        MeasurableSet.iInter fun i => ?_
      exact measurableSet_le (Measure.measurable_coe
        ((hK n).isClosed.inter isClosed_closedBall).measurableSet) measurable_const
    · exact measurableSet_lt measurable_const (Measure.measurable_coe
        (TopologicalSpace.isOpen_of_mem_countableBasis hB.1).measurableSet)
  · rintro ⟨h1, h2⟩
    refine ⟨fun z => ?_, fun B hBD hBo hBn => ?_⟩
    · by_cases hz : z ∈ D
      · obtain ⟨n, hn⟩ := hcov {z} (singleton_subset_iff.2 hz) isCompact_singleton
        have hle : ∀ k : ℕ, m {z} ≤ ((k : ℝ≥0∞) + 1)⁻¹ := by
          intro k
          obtain ⟨j, hj⟩ := mem_iUnion.1 (mem_iInter.1 (mem_iInter.1 h1 n) k)
          obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt z
            (show (0 : ℝ) < ((j : ℝ) + 1)⁻¹ by positivity)
          refine (measure_mono ?_).trans (mem_iInter.1 hj i)
          rintro _ rfl
          exact ⟨hn rfl, mem_closedBall.2 hi.le⟩
        refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
        obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.2 hε).ne'
        rw [zero_add]
        exact (hle k).trans ((ENNReal.inv_le_inv.2 (by exact le_self_add)).trans hk.le)
      · exact measure_mono_null (singleton_subset_iff.2 hz) hm0
    · obtain ⟨z, hz⟩ := hBn
      obtain ⟨C, hC, hzC, hCB⟩ := (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open
        hz hBo
      exact (mem_iInter₂.1 h2 C ⟨hC, hCB.trans hBD, ⟨z, hzC⟩⟩ : 0 < m C).trans_le (measure_mono hCB)
  · rintro ⟨h1, h2⟩
    refine ⟨mem_iInter.2 fun n => mem_iInter.2 fun k => ?_, mem_iInter₂.2 fun B hB => ?_⟩
    · obtain ⟨j, hj⟩ := small_balls (hK n) (hmK _ (hKD n) (hK n)) h1
        (ε := ((k : ℝ≥0∞) + 1)⁻¹) (ENNReal.inv_pos.2 (by finiteness))
      exact mem_iUnion.2 ⟨j, mem_iInter.2 fun i => hj (x i)⟩
    · exact h2 B hB.2.1 (TopologicalSpace.isOpen_of_mem_countableBasis hB.1) hB.2.2

omit [SecondCountableTopology X] in
theorem localVague_unique {D : Set X} (hD : IsOpen D) {ms : ℕ → Measure X} {μ ν : Measure X}
    (hμ : LocalVague D ms μ) (hν : LocalVague D ms ν) : μ = ν := by
  refine N76_1.vague_unique hD (m := fun _ => μ) ⟨hμ.1, hμ.2.1, fun f _ _ _ => tendsto_const_nhds⟩
    ⟨hν.1, hν.2.1, fun f hf hfc hfD => ?_⟩
  rw [← tendsto_nhds_unique (hμ.2.2.2 f hf hfc hfD) (hν.2.2.2 f hf hfc hfD)]
  exact tendsto_const_nhds

end IGBlueprint.Lib.N76_1Fin
