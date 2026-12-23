import IGBlueprint.Lib.N79_1RulWstCur
import IGBlueprint.Lib.N79_1RulWstRed
import IGBlueprint.Lib.N79_1RulRaiRed
import IGBlueprint.Lib.N37_3Opening

/-!
# Step 1b of 79.1: `StopRun` from its three parts

`stopRun_of`: `CapStep` (the clock and the law), `ThrStep` (the threshold) and `RuleStep` (the rule) give `StopRun`.

The proof: the measure is conditioned on the event `A = ⋃ i, B i`, which is the event that a path comes. The stop is replaced by the first visit of
`Far F (n + 1)`, which is finite; the observed times are kept as long as the path was inside the ball of radius `n + 1`. This is a situation
`Alive`, so `stop_read` puts the path on the stage of the field, for all `n` at once. Then `run_eq` gives the curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulWst

open IGBlueprint N79_1RulWll

variable {Ω : Type} [MeasurableSpace Ω]

theorem between_nn {a b : ℝ≥0} (h : a < b) : ∃ r : ℚ≥0, a < r ∧ (r : ℝ≥0) < b := by
  obtain ⟨q, hq, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  let p : ℚ≥0 := ⟨q, hq⟩
  have e : (p : ℝ≥0) = Real.toNNReal q := by
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq)]
    rfl
  exact ⟨p, h1.trans_eq e.symm, e.trans_lt h2⟩

/-- The observed times before which the path was inside the ball. -/
def near (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) (R : ℝ) (i : ℕ) : Set Ω := B i ∩ {ω | ∀ s ≤ τ i ω, ‖(X ω).η s‖ < R}

omit [MeasurableSpace Ω] in
theorem near_eq {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} (hX : ∀ ω, (X ω).valid) (R : ℝ) (i : ℕ) :
    near B τ X R i = B i ∩ ⋃ m : ℕ, ⋂ r : ℚ≥0, (fun ω => ‖(B i).indicator (fun ω => (X ω).η (min (r : ℝ≥0) (τ i ω))) ω‖) ⁻¹' Iic (R - 1 / (m + 1)) := by
  ext ω
  refine and_congr_right fun hB => ?_
  simp only [mem_ofPred_eq, mem_iUnion, mem_iInter, mem_preimage, indicator_of_mem hB, mem_Iic]
  have hc : Continuous fun s : ℝ≥0 => ‖(X ω).η (min s (τ i ω))‖ := ((hX ω).1.comp (continuous_id.min continuous_const)).norm
  constructor
  · intro h
    obtain ⟨s, hs, h1⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le (a := τ i ω))) (hX ω).1.norm.continuousOn
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (h s hs.2))
    refine ⟨m, fun r => ?_⟩
    have h2 : ‖(X ω).η (min (r : ℝ≥0) (τ i ω))‖ ≤ ‖(X ω).η s‖ := h1 ⟨zero_le, min_le_right _ _⟩
    linarith
  · rintro ⟨m, hm⟩ s hs
    have h1 : ∀ x : ℝ≥0, ‖(X ω).η (min x (τ i ω))‖ ≤ R - 1 / (m + 1) := by
      intro x
      by_contra h4
      have h5 : ∀ᶠ y in 𝓝 x, R - 1 / (m + 1) < ‖(X ω).η (min y (τ i ω))‖ := (hc.tendsto x).eventually (lt_mem_nhds (not_le.1 h4))
      obtain ⟨u, hu, h6⟩ := exists_Ico_subset_of_mem_nhds h5 ⟨x + 1, lt_add_one x⟩
      obtain ⟨r, h7, h8⟩ := between_nn hu
      exact absurd (h6 ⟨h7.le, h8⟩) (not_lt.2 (hm r))
    have h2 := h1 s
    rw [min_eq_left hs] at h2
    have h3 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith

variable [StandardBorelSpace Ω]

/-- **`StopRun` from its parts.** -/
theorem stopRun_of (hB : CapStep) (hT : ThrStep) (hD : RuleStep) : StopRun := by
  intro Ω _ _ P _ q w f 𝒢 B τ X c W hq hw hf hX h hW ⟨F, hF, hc⟩ hs
  set A : Set Ω := ⋃ i, B i with hAd
  have hA : MeasurableSet A := .iUnion fun i => h.le i _ (h.here i)
  have hin : ∀ᵐ ω ∂P, 0 < c ω → ω ∈ A := by
    filter_upwards [h.dense] with ω h1 h2
    obtain ⟨t, h3, h4⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
    obtain ⟨i, h5, -⟩ := h1 0 t (by exact_mod_cast h3) h4.le
    exact mem_iUnion.2 ⟨i, h5⟩
  by_cases hP : P A = 0
  · filter_upwards [hin, measure_eq_zero_iff_ae_notMem.1 hP] with ω h1 h2 h3
    exact absurd (h1 h3) h2
  have hQ : IsProbabilityMeasure P[|A] := cond_isProbabilityMeasure hP
  have hac : P[|A] ≪ P := cond_absolutelyContinuous
  have hmem : ∀ᵐ ω ∂P[|A], ω ∈ A := by
    unfold ProbabilityTheory.cond
    exact Measure.ae_smul_measure (ae_restrict_mem hA) _
  have good : ∀ᵐ ω ∂P, ω ∈ A → 0 < c ω ∧ c ω = firstAt F (X ω) := by
    filter_upwards [h.early, hc] with ω h1 h2 h3
    obtain ⟨i, hi⟩ := mem_iUnion.1 h3
    have h4 : 0 < c ω := lt_of_le_of_lt zero_le (h1 i hi)
    exact ⟨h4, h2.resolve_left h4.ne'⟩
  have all : ∀ᵐ ω ∂P[|A], ∀ n : ℕ, Reads q w (f ω) (X ω) (firstAt (Far F (n + 1)) (X ω)).toNNReal (stg q w (f ω)) := by
    refine ae_all_iff.2 fun n => ?_
    have h1 : ∀ i, MeasurableSet[𝒢 i] (near B τ X (n + 1) i) := fun i => by
      rw [near_eq (fun ω => (hX ω).1)]
      refine @MeasurableSet.inter _ (𝒢 i) _ _ (h.here i) (.iUnion fun m => .iInter fun r => ?_)
      have h3 := @Measurable.comp _ _ _ (𝒢 i) _ _ _ _ measurable_norm (h.path i r)
      exact h3 measurableSet_Iic
    have h2 : ∀ i, near B τ X (n + 1) i ⊆ B i := fun i => inter_subset_left
    have off : ∀ᵐ ω ∂P[|A], ∀ i, ω ∈ near B τ X (n + 1) i → (τ i ω : ℝ≥0∞) < firstAt (Far F (n + 1)) (X ω) := by
      filter_upwards [hac.ae_le h.early, hac.ae_le good, hmem] with ω a1 a2 a3 i hi
      refine lt_firstAt (hX ω).1 (far_closed hF _) fun s hs' h3 => ?_
      rcases h3 with h3 | h3
      · refine absurd (firstAt_le h3) (not_le.2 ?_)
        rw [← (a2 a3).2]
        exact lt_of_le_of_lt (by exact_mod_cast hs') (a1 i hi.1)
      · exact absurd (hi.2 s hs') (not_lt.2 h3)
    have dns : ∀ᵐ ω ∂P[|A], ∀ s t : ℝ≥0, s < t → (t : ℝ≥0∞) ≤ firstAt (Far F (n + 1)) (X ω) →
        ∃ i, ω ∈ near B τ X (n + 1) i ∧ s < τ i ω ∧ τ i ω < t := by
      filter_upwards [hac.ae_le h.dense, hac.ae_le good, hmem] with ω a1 a2 a3 s t hst ht
      obtain ⟨i, b1, b2, b3⟩ := a1 s t hst (by rw [(a2 a3).2]; exact ht.trans (far_le _))
      refine ⟨i, ⟨b1, fun r hr => ?_⟩, b2, b3⟩
      by_contra h3
      have h4 : firstAt (Far F (n + 1)) (X ω) ≤ r := firstAt_le (Or.inr (not_lt.1 h3))
      exact absurd (ht.trans h4) (not_le.2 (by exact_mod_cast hr.trans_lt b3))
    have hp := Past.cut (A := A) h hf.1 h1 h2 (fun i => (h2 i).trans (subset_iUnion B i)) off dns
    have hcoe : (fun ω => (((firstAt (Far F (n + 1)) (X ω)).toNNReal : ℝ≥0) : ℝ≥0∞)) = fun ω => firstAt (Far F (n + 1)) (X ω) :=
      funext fun ω => far_fin (hX ω).1 _
    refine stop_read hB hT hD (F := Far F (n + 1)) (B := near B τ X (n + 1)) (τ := τ) (W := W) (𝒢 := cutG 𝒢 (near B τ X (n + 1)) h1)
      ⟨hq, hw, hf.1.mono_ac hac, fun φ => ?_, fun ω => (hX ω).1, fun ω => (hX ω).2, by rw [hcoe]; exact hp, ?_, far_closed hF _,
        .of_forall fun ω => far_fin (hX ω).1 _, ?_, ?_⟩
    · have h3 : Integrable (fun ω => f ω φ) P :=
        N79_1Rul.Rai.test_int N37_3.hWin_adm (N2_2Integrand.continuousOn_mean w q) hf φ
      unfold ProbabilityTheory.cond
      exact h3.restrict.smul_measure (ENNReal.inv_ne_top.2 hP)
    · filter_upwards [hac.ae_le hW] with ω h3 i hi
      exact h3 i hi.1
    · filter_upwards [hac.ae_le good, hmem] with ω a2 a3
      have h4 : ((0 : ℝ≥0) : ℝ≥0∞) < firstAt (Far F (n + 1)) (X ω) := by
        refine lt_firstAt (hX ω).1 (far_closed hF _) fun s hs' h3 => ?_
        rw [nonpos_iff_eq_zero.1 hs'] at h3
        rcases h3 with h3 | h3
        · have h5 := (a2 a3).1
          rw [(a2 a3).2] at h5
          exact not_before (t := 0) (by exact_mod_cast h5) h3
        · have h5 : (n : ℝ) + 1 ≤ ‖(X ω).η 0‖ := h3
          rw [(hX ω).1.2.1, norm_zero] at h5
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [← far_fin (hX ω).1] at h4
      exact_mod_cast h4
    · filter_upwards [hac.ae_le good, hmem, hac.ae_le hs] with ω a2 a3 a4 s r hr ⟨t, ht, h3⟩
      refine a4 (a2 a3).1 s r hr ?_
      have h4 : (t : ℝ≥0∞) ≤ c ω := by
        rw [(a2 a3).2]
        refine le_trans ?_ (far_le (n + 1))
        rw [← far_fin (hX ω).1]; exact_mod_cast ht
      have h5 := mem_run (hX ω).1 h4
      rw [h3] at h5
      exact h5
  have all' : ∀ᵐ ω ∂P, ω ∈ A → ∀ n : ℕ, Reads q w (f ω) (X ω) (firstAt (Far F (n + 1)) (X ω)).toNNReal (stg q w (f ω)) := by
    rw [← ae_restrict_iff' hA]
    refine Measure.AbsolutelyContinuous.ae_le ?_ all
    exact Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.2 (measure_ne_top P A))
  filter_upwards [hin, good, all'] with ω a1 a2 a3 h0
  exact run_eq (hX ω).1 (hX ω).2 h0 (a2 (a1 h0)).2 (a3 (a1 h0))

end IGBlueprint.Lib.N79_1RulWst
