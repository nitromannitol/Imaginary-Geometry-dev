import IGBlueprint.Lib.N55_1FinDefs
import IGBlueprint.Lib.N38_1Fin
import IGBlueprint.Lib.N38_4Fin
import IGBlueprint.Lib.N38_5Fin
import IGBlueprint.Lib.N27_1FinRdC

/-!
# Node 55.1: the visits of a critical chord

`chordStep`: the counts of 38.1, 38.4 and 38.5 for the critical chord, for every `K > 4`. `nullStep`: the double points on the real line are
countable and their law does not change with the scale, so they miss each null set (Fubini over the scale).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N55_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N38_1Fin (Vis Many countStep chartStep isClosed_vis)

attribute [-instance] curveTopology

variable {K : ℝ} {b : Curve}

theorem crit_fill (hK : 4 < K) : (criticalPair K).filling K := by
  have hc : -2 < crit K := by unfold crit; linarith
  exact ⟨N7_1.legal_adj hc hc, fun s r hr => by
    unfold criticalPair
    rw [N5_3Fin.cum_adjacent _ _ s hr]; cases s <;> exact le_rfl⟩

theorem crit_nonneg (hK : 8 ≤ K) : (criticalPair K).nonneg := fun s r hr => by
  have hc : 0 ≤ crit K := by unfold crit; linarith
  unfold criticalPair
  rw [N5_3Fin.cum_adjacent _ _ s hr]; cases s <;> exact hc

theorem crit_facts (hK : 4 < K) : ∀ᵐ c ∂critical K, N19_1Cor.Facts c := N19_1Cor.fill_facts hK (crit_fill hK)

theorem visits_ends (h : N19_1Cor.Facts b) : b.visits (pt 0) ≤ 1 ∧ b.visits pole ≤ 1 := by
  constructor
  · have : b.times (pt 0) ⊆ {0} := fun t ht => h.root t ht.1 ht.2
    exact (encard_le_encard this).trans (encard_singleton _).le
  · have : b.times pole ⊆ {1} := fun t ht => h.stop t ht.1 ht.2
    exact (encard_le_encard this).trans (encard_singleton _).le

theorem two_le_iff {n : ℕ∞} : 1 < n ↔ 2 ≤ n := by
  rw [← ENat.add_one_le_iff ENat.one_ne_top]; norm_num

theorem ray_mem {x : ℝ} (hx : x ≠ 0) : ∃ s : Side, realPt x ∈ s.physicalRay := by
  obtain ⟨s, hs⟩ := N5_3Fin.ray_cases hx
  exact ⟨s, x, hs, rfl⟩

/-- The counts below eight. -/
theorem chord_low (hK : narrow K) : ∀ᵐ b ∂critical K, Cv K b := by
  have hi : intrinsicMax K = 2 := by unfold intrinsicMax; exact ite_eq_left hK.2
  filter_upwards [crit_facts hK.1, N38_4Fin.n38_4 K hK, N38_5Fin.n38_5 K hK] with b h1 h2 h3
  refine ⟨N48_4Fin.chd_of_facts h1, fun x => h3 _ (N9_8.realPt_mem_closure_half x), fun z hz => by rw [hi]; exact h3 z hz, ?_, ?_,
    fun h => absurd h (not_le.2 hK.2)⟩
  · refine Countable.mono (fun x hx => ?_) (((h2 .left).2.union (h2 .right).2).preimage N9_8.realPt_injective)
    have h4 : x ≠ 0 := fun h => by
      have := (visits_ends h1).1
      rw [mem_ofPred_eq, h] at hx
      exact absurd (hx.trans this) (by norm_num)
    obtain ⟨s, hs⟩ := ray_mem h4
    cases s
    · exact .inl ⟨hs, two_le_iff.2 hx⟩
    · exact .inr ⟨hs, two_le_iff.2 hx⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, h4⟩ := (h2 .right).1
    refine ⟨x, fun h => ?_, two_le_iff.1 h4⟩
    rw [h] at hx
    exact absurd hx (by simp [Side.ray])

/-- The counts from eight on. -/
theorem chord_high (hK : 8 ≤ K) : ∀ᵐ b ∂critical K, Cv K b := by
  have hK4 : 4 < K := by linarith
  have hi : intrinsicMax K = 3 := by unfold intrinsicMax; exact ite_eq_right (not_lt.2 hK)
  have h := (N38_1Fin.n38_1 K (criticalPair K) hK (crit_fill hK4) (crit_nonneg hK) half (pt 0) pole id N17_2Close.stripChart_id).2
  rw [chordIn, N19_3Fin.inChart_id] at h
  filter_upwards [crit_facts hK4, h] with b h1 ⟨⟨a1, a2, a3, a4, a5⟩, _⟩
  have hfr : ∀ z ∈ frontier half, b.visits z ≤ 2 := fun z hz => by
    by_contra hn
    have := a2 z ⟨hz, lt_trans (by norm_num) (not_le.1 hn)⟩
    exact hn this.le
  have hrl : ∀ x : ℝ, realPt x ∈ frontier half := fun x => N19_1Rep.hopen.frontier_eq ▸ N4_5B.realPt_mem_frontier x
  refine ⟨N48_4Fin.chd_of_facts h1, fun x => hfr _ (hrl x), fun z hz => ?_, ?_, ?_, fun _ => ?_⟩
  · rw [hi]
    by_cases h2 : z ∈ half
    · exact a4.1 z h2
    · exact (hfr z (N19_1Rep.hopen.frontier_eq ▸ ⟨hz, h2⟩)).trans (by norm_num)
  · refine Countable.mono (fun x hx => ?_) (a1.preimage N9_8.realPt_injective)
    exact ⟨hrl x, two_le_iff.2 hx⟩
  · have h2 : realPt 1 ∈ bank id .right := ⟨_, ⟨1, by simp [Side.ray, Side.sign], rfl⟩, rfl⟩
    have h5 : (closure (b.repetitions (frontier half) ∩ bank id .right)).Nonempty := ⟨_, a3 .right h2⟩
    obtain ⟨_, ⟨_, h4⟩, ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩ := closure_nonempty_iff.1 h5
    refine ⟨x, fun h => ?_, two_le_iff.1 h4⟩
    rw [h] at hx
    exact absurd hx (by simp [Side.ray])
  · obtain ⟨z, h2, h3⟩ := a4.2
    exact ⟨z, h2, h3.ge⟩

/-- **Step 1.** -/
theorem chordStep : ChordStep := fun K hK => by
  rcases lt_or_ge K 8 with h | h
  · exact chord_low ⟨hK, h⟩
  · exact chord_high h

/-- A set of pairs whose image is analytic is null if its sections are. -/
theorem prod_null {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y} [SFinite ν] [SFinite μ]
    {S : Set (X × Y)} (hS : NullMeasurableSet S (ν.prod μ)) (h : ∀ᵐ y ∂μ, ν {x | (x, y) ∈ S} = 0) : ∀ᵐ x ∂ν, ∀ᵐ y ∂μ, (x, y) ∉ S := by
  obtain ⟨T, hTS, hT, hTe⟩ := hS.exists_measurable_subset_ae_eq
  have h1 : (ν.prod μ) T = 0 := by
    rw [Measure.prod_apply_symm hT]
    refine lintegral_eq_zero_of_ae_eq_zero (h.mono fun y hy => ?_)
    exact measure_mono_null (fun x hx => hTS hx) hy
  have h2 : (ν.prod μ) S = 0 := by rw [← measure_congr hTe]; exact h1
  exact Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h2)

/-- **Step 2.** -/
theorem nullStep : NullStep := by
  intro K N hK hN
  have hK0 : 0 < K := by linarith
  have hprob : IsProbabilityMeasure (critical K) := N3_2.prob_adj hK0 _ _
  obtain ⟨N', hNN, hNm, hN0⟩ := exists_measurable_superset_of_null hN
  have hset : IsProbabilityMeasure (volume.restrict (Ioo (1:ℝ) 2)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩
  let R : Set ((ℝ × Curve) × (ℝ × ℕ)) := {q | q.1.1 * q.2.1 ∈ N' ∧ q.2.1 ≠ 0 ∧ Vis q.1.2 (1 / ((q.2.2 : ℝ) + 1)) 2 (realPt q.2.1)}
  have hR : MeasurableSet R := by
    have e : R = ⋃ n : ℕ, {q | q.1.1 * q.2.1 ∈ N' ∧ q.2.1 ≠ 0 ∧ q.2.2 = n ∧ Vis q.1.2 (1 / ((n : ℝ) + 1)) 2 (realPt q.2.1)} := by
      ext q
      simp only [mem_iUnion, R, mem_ofPred_eq]
      exact ⟨fun h => ⟨_, h.1, h.2.1, rfl, h.2.2⟩, fun ⟨n, h1, h2, h3, h4⟩ => ⟨h1, h2, by rw [h3]; exact h4⟩⟩
    rw [e]
    refine MeasurableSet.iUnion fun n => ?_
    have m1 : Measurable fun q : (ℝ × Curve) × (ℝ × ℕ) => q.1.1 * q.2.1 := by fun_prop
    have m2 : Measurable fun q : (ℝ × Curve) × (ℝ × ℕ) => (q.1.2, realPt q.2.1) :=
      (measurable_snd.comp measurable_fst).prodMk (N8_1Fin.continuous_realPt.measurable.comp (measurable_fst.comp measurable_snd))
    have m3 : Measurable fun q : (ℝ × Curve) × (ℝ × ℕ) => q.2.1 := by fun_prop
    have m4 : Measurable fun q : (ℝ × Curve) × (ℝ × ℕ) => q.2.2 := by fun_prop
    exact (m1 hNm).inter ((m3 (measurableSet_singleton 0).compl).inter
      ((m4 (measurableSet_singleton n)).inter (m2 (isClosed_vis _ 2).measurableSet)))
  have h1 := N27_1Fin.proj_null (Q := (volume.restrict (Ioo (1:ℝ) 2)).prod (critical K)) (N24_2Fin.stdAe_std _) hR
  have h2 := prod_null h1 ((chordStep K hK).mono fun b hb => by
    refine measure_mono_null (t := {k : ℝ | ∃ x ∈ {x : ℝ | x ≠ 0 ∧ 2 ≤ b.visits (realPt x)}, k * x ∈ N'}) ?_ ?_
    · rintro k ⟨⟨x, n⟩, a1, a2, a3⟩
      exact ⟨x, ⟨a2, N38_1Fin.visits_of_many ⟨_, by positivity, a3⟩⟩, a1⟩
    · exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
        (N61_1.volume_dilations_null (hb.cnt.mono fun x hx => hx.2) (fun h => h.1 rfl) hN0))
  have h3 : (volume.restrict (Ioo (1:ℝ) 2)) (Ioo 1 2) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]; norm_num
  obtain ⟨k, ⟨hk1, _⟩, h4⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h3 (ae_restrict_of_ae h2)
  have hk : 0 < k := by linarith
  have hd : (critical K).map (fun c : Curve => c.map (dilation k)) = critical K := N16_1Fin.adj_dil hK0 hk
  have hdc := N61_1.continuous_dilation hk.ne'
  have h5 : ∀ᵐ b ∂(critical K).map (fun c : Curve => c.map (dilation k)), ∀ x ∈ N, b.visits (realPt x) ≤ 1 := by
    refine N19_1Cor.frame_ae (N61_1.measurable_cmap hdc).aemeasurable ?_
    filter_upwards [h4, crit_facts hK] with b a1 a2 x hx
    have hsub : b.trace ⊆ closure half := a2.half.2.2
    have e0 : (b.map (dilation k)).start = pt 0 := by
      rw [N6_4Fin.start_map_on hsub hdc.continuousOn, a2.half.1, N5_3Fin.dil_pt, mul_zero]
    have e1 : (b.map (dilation k)).finish = pole := by
      rw [N6_4Fin.finish_map_on hsub hdc.continuousOn, a2.half.2.1]; rfl
    by_contra hn
    have h6 := (countStep _ (by rw [e0, e1]; exact OnePoint.coe_ne_infty _) 2 _).2 (two_le_iff.1 (not_le.1 hn))
    have h7 : realPt x = dilation k (realPt (k⁻¹ * x)) := by rw [N61_1.dilation_realPt, mul_inv_cancel_left₀ hk.ne']
    rw [h7] at h6
    have h8 := (chartStep _ b hdc.continuousOn (N61_1.dilation_injective hk.ne').injOn hsub _ (N9_8.realPt_mem_closure_half _) 2).1 h6
    by_cases h0 : x = 0
    · have h9 := N38_1Fin.visits_of_many h8
      rw [h0, mul_zero] at h9
      exact absurd (h9.trans (visits_ends a2).1) (by norm_num)
    · obtain ⟨n, hn⟩ := N38_1Fin.many_scale h8
      exact a1 ⟨(k⁻¹ * x, n), by
        show k * (k⁻¹ * x) ∈ N'
        rw [mul_inv_cancel_left₀ hk.ne']; exact hNN hx, mul_ne_zero (inv_ne_zero hk.ne') h0, hn⟩
  rwa [hd] at h5

end IGBlueprint.Lib.N55_1Fin
