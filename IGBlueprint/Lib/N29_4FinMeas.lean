import IGBlueprint.Lib.N29_4FinMark
import InteractingSLE.Spec.Restart.ChartMeasRandom
import InteractingSLE.Spec.Ito.Measurability

/-! # Node 29.4: measurability of the hull data

All quantities of the hull at time `t` are measurable for any σ-algebra in which the points of the
path up to time `t` are measurable. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped NNReal

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart
local notation "QH" => QuantumZipper.H

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → HalfPath} {G : Set Ω} {t : ℝ≥0}

section
variable (hG : MeasurableSet G) (hv : ∀ ω ∈ G, (X ω).valid)
  (hm : ∀ s ≤ t, Measurable fun ω => (X ω).η s)

/-- The event that the track hits a closed set. -/
theorem measurableSet_hit (hG : MeasurableSet G) (hv : ∀ ω ∈ G, (X ω).valid)
    (hm : ∀ s ≤ t, Measurable fun ω => (X ω).η s) {Q : Set ℂ} (hQ : IsClosed Q) :
    MeasurableSet {ω | ω ∈ G ∧ ∃ s ∈ Icc 0 t, (X ω).η s ∈ Q} := by
  classical
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · simp
  set d := TopologicalSpace.denseSeq ℝ≥0 with hd
  have e : {ω | ω ∈ G ∧ ∃ s ∈ Icc 0 t, (X ω).η s ∈ Q} =
      G ∩ ⋂ k : ℕ, ⋃ n : ℕ, {ω | infDist ((X ω).η (min (d n) t)) Q < 1 / ((k : ℝ) + 1)} := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion]
    refine and_congr_right fun hω => ?_
    have hc := (hv ω hω).1
    have hf : Continuous fun s => infDist ((X ω).η s) Q := (continuous_infDist_pt Q).comp hc
    constructor
    · rintro ⟨s, hs, hsQ⟩ k
      have h1 : Continuous fun s => infDist ((X ω).η (min s t)) Q :=
        hf.comp (continuous_id.min continuous_const)
      have h2 : IsOpen {s | infDist ((X ω).η (min s t)) Q < 1 / ((k : ℝ) + 1)} :=
        isOpen_lt h1 continuous_const
      have h3 : s ∈ {s | infDist ((X ω).η (min s t)) Q < 1 / ((k : ℝ) + 1)} := by
        rw [mem_ofPred_eq, min_eq_left hs.2, infDist_zero_of_mem hsQ]; positivity
      obtain ⟨n, h4⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open h2 ⟨s, h3⟩
      exact ⟨n, h4⟩
    · intro h
      obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le (a := t)))
        hf.continuousOn
      refine ⟨s, hs, ?_⟩
      have h0 : infDist ((X ω).η s) Q ≤ 0 := by
        refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨n, hn⟩ := h k
        have := hmin (show min (d n) t ∈ Icc 0 t from ⟨zero_le, min_le_right _ _⟩)
        simp only [mem_ofPred_eq] at this
        linarith
      exact (hQ.mem_iff_infDist_zero hne).2 (le_antisymm h0 infDist_nonneg)
  rw [e]
  refine hG.inter (MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n => ?_)
  exact measurableSet_lt ((continuous_infDist_pt Q).measurable.comp (hm _ (min_le_right _ _)))
    measurable_const

/-- The track on the good set. -/
def Tr (X : Ω → HalfPath) (G : Set Ω) (t : ℝ≥0) (ω : Ω) : Set ℂ :=
  open scoped Classical in if ω ∈ G then (X ω).η '' Icc 0 t else {0}

include hG hv hm

theorem hitMeas : IsDyadicHitMeasurable (Tr X G t) := by
  classical
  intro n k
  have hQ : IsClosed (dyadicSquare n k) := (isCompact_dyadicSquare n k).isClosed
  have e : {ω | (dyadicSquare n k ∩ Tr X G t ω).Nonempty} =
      {ω | ω ∈ G ∧ ∃ s ∈ Icc 0 t, (X ω).η s ∈ dyadicSquare n k} ∪
        (Gᶜ ∩ {_ω | (0 : ℂ) ∈ dyadicSquare n k}) := by
    ext ω
    by_cases hω : ω ∈ G
    · simp only [Tr, hω, if_true, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff,
        not_true_eq_false, false_and, or_false, true_and]
      constructor
      · rintro ⟨_, h1, s, hs, rfl⟩; exact ⟨s, hs, h1⟩
      · rintro ⟨s, hs, h1⟩; exact ⟨_, h1, s, hs, rfl⟩
    · simp [Tr, hω, inter_singleton_nonempty]
  rw [e]
  exact (measurableSet_hit hG hv hm hQ).union (hG.compl.inter (MeasurableSet.const _))

omit hG hm in
theorem Tr_compact (ω : Ω) : IsCompact (Tr X G t ω) := by
  unfold Tr; split_ifs with h
  · exact N29_3.isCompact_image (hv ω h).1 t
  · exact isCompact_singleton

omit hG hm in
theorem Tr_conn (ω : Ω) : IsPreconnected (Tr X G t ω ∪ lowerHalf) := by
  have hL : IsPreconnected lowerHalf := isPreconnected_lowerHalf
  unfold Tr; split_ifs with h
  · obtain ⟨hc, h0, -⟩ := hv ω h
    refine IsPreconnected.union 0 ⟨0, ⟨le_rfl, zero_le⟩, h0⟩ (show (0 : ℂ).im ≤ 0 by simp)
      ((isPreconnected_Icc).image _ hc.continuousOn) hL
  · rw [singleton_union, insert_eq_of_mem (show (0 : ℂ) ∈ lowerHalf from show (0 : ℂ).im ≤ 0 by simp)]
    exact hL

/-- `z` lies outside the hull at time `t`. -/
theorem measurableSet_ext (z : ℂ) : MeasurableSet {ω | ω ∈ G ∧ z ∈ QH \ Kf (X ω) t} := by
  classical
  have h := measurableSet_mem_H_diff_fillH (hitMeas hG hv hm) (Tr_compact hv) z
  convert hG.inter h using 1
  ext ω
  by_cases hω : ω ∈ G <;> simp [Tr, hω, Kf]

open scoped Classical in
/-- The mapping-out function at `z`, set to `0` where it is not defined. -/
theorem measurable_Gf (z : ℂ) :
    Measurable fun ω => if ω ∈ G ∧ z ∈ QH \ Kf (X ω) t then Gf (X ω) t z else 0 := by
  have h := measurable_indicator_mapOut (hitMeas hG hv hm) (Tr_compact hv) (Tr_conn hv) z
  have h2 := h.indicator hG
  convert h2 using 1
  funext ω
  by_cases hω : ω ∈ G
  · simp only [indicator, hω, if_true, true_and, Tr, mem_ofPred_eq]; rfl
  · simp [hω]

open scoped Classical in
/-- **The capacity is measurable.** -/
theorem measurable_cap : Measurable fun ω => if ω ∈ G then ((X ω).cap t : ℝ) else 0 := by
  refine measurable_of_tendsto_metrizable (f := fun (k : ℕ) ω =>
    if ω ∈ G ∧ ((k : ℂ) * Complex.I) ∈ QH \ Kf (X ω) t then
      (k : ℝ) * (k - (Gf (X ω) t ((k : ℂ) * Complex.I)).im) / 2 else 0) (fun k => ?_) ?_
  · have h := Complex.continuous_im.measurable.comp (measurable_Gf hG hv hm ((k : ℂ) * Complex.I))
    have e : (fun ω => if ω ∈ G ∧ ((k : ℂ) * Complex.I) ∈ QH \ Kf (X ω) t then
        (k : ℝ) * (k - (Gf (X ω) t ((k : ℂ) * Complex.I)).im) / 2 else 0) =
        fun ω => if ω ∈ G ∧ ((k : ℂ) * Complex.I) ∈ QH \ Kf (X ω) t then
          (k : ℝ) * (k - (Complex.im ∘ fun ω => if ω ∈ G ∧ ((k : ℂ) * Complex.I) ∈ QH \ Kf (X ω) t
            then Gf (X ω) t ((k : ℂ) * Complex.I) else 0) ω) / 2 else 0 := by
      funext ω
      by_cases hω : ω ∈ G ∧ ((k : ℂ) * Complex.I) ∈ QH \ Kf (X ω) t
      · simp only [hω, Function.comp_apply, and_self, if_true]
      · simp only [hω, if_false]
    rw [e]
    exact Measurable.ite (measurableSet_ext hG hv hm ((k : ℂ) * Complex.I))
      (((h.const_sub (k : ℝ)).const_mul (k : ℝ)).div_const 2) measurable_const
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ G
    · have ha := hv ω hω
      obtain ⟨M₀, hM₀⟩ := (N29_3.isCompact_image ha.1 t).isBounded.exists_norm_le
      set M := max M₀ 1 with hMd
      have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hM : ∀ s ≤ t, ‖(X ω).η s‖ ≤ M := fun s hs =>
        (hM₀ _ ⟨s, ⟨zero_le, hs⟩, rfl⟩).trans (le_max_left _ _)
      simp only [hω, true_and, if_true]
      have key : ∀ k : ℕ, 4 * M ≤ k → |(k : ℝ) * (k - (Gf (X ω) t ((k : ℂ) * Complex.I)).im) / 2 -
          (X ω).cap t| ≤ 12 * M * (X ω).cap t / k := by
        intro k hk
        have hk0 : (0 : ℝ) < k := by linarith
        have hn : ‖(k : ℂ) * Complex.I‖ = k := by simp
        have h1 := far_exp ha hM0 hM (z := (k : ℂ) * Complex.I) (by simpa using hk0) (by rw [hn]; exact hk)
        rw [hn] at h1
        have h2 := (Complex.abs_im_le_norm _).trans h1
        have h3 : (2 * ((X ω).cap t : ℂ) / ((k : ℂ) * Complex.I)).im = -(2 * (X ω).cap t / k) := by
          have : 2 * ((X ω).cap t : ℂ) / ((k : ℂ) * Complex.I) =
              ((-(2 * (X ω).cap t / k) : ℝ) : ℂ) * Complex.I := by
            have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
            push_cast
            field_simp
            rw [Complex.I_sq]; ring
          rw [this]; simp
        rw [Complex.sub_im, Complex.sub_im, h3] at h2
        simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, Complex.I_re,
          Complex.I_im, mul_one, mul_zero, add_zero] at h2
        have e : (k : ℝ) * (k - (Gf (X ω) t ((k : ℂ) * Complex.I)).im) / 2 - (X ω).cap t =
            -(k / 2) * ((Gf (X ω) t ((k : ℂ) * Complex.I)).im - k - -(2 * (X ω).cap t / k)) := by
          field_simp; ring
        rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
        calc _ ≤ (k : ℝ) / 2 * (24 * M * (X ω).cap t / k ^ 2) := by gcongr
          _ = _ := by field_simp; ring
      have hlim : Tendsto (fun k : ℕ => 12 * M * ((X ω).cap t : ℝ) / k) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have hev : ∀ᶠ k : ℕ in atTop, 4 * M ≤ k :=
        tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [hev] with k hk
      have hk0 : (0 : ℝ) < k := by linarith
      rw [if_pos (mem_ext hM0.le hM (by simpa using hk0) (by simp; linarith)), Real.norm_eq_abs]
      exact key k hk
    · simp [hω]

end

end IGBlueprint.Lib.N29_4Fin
