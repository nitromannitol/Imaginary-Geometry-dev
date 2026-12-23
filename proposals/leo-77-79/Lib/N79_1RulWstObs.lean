import IGBlueprint.Lib.N79_1RulWstTra
import IGBlueprint.Lib.N44_2FinMea
import IGBlueprint.Lib.N29_8FinSamp

/-!
# Step 1b of 79.1, part B: what is known at one observed time

`Obs`: the fields of `N44_2Fin.Lab` which speak of one time only. The proofs that survival of a compact set and the capacity are known at an
observed time (`N44_2FinMea`) use only these, not that the times are dense. They are repeated here for `Obs`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1RulWst
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart
open IGBlueprint.Lib.N44_2Fin (Go Xc Yc Yc_eq eval_meas cut cut_valid cut_track data_congr)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω}
  {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}

/-- What is known at each observed time. -/
structure Obs (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) : Prop where
  here : ∀ i, MeasurableSet[𝒢 i] (B i)
  time : ∀ i, Measurable[𝒢 i] (τ i)
  path : ∀ i (t : ℝ≥0), Measurable[𝒢 i] ((B i).indicator fun ω => (X ω).η (min t (τ i ω)))
  val : ∀ ω, (X ω).valid


variable (h : Obs 𝒢 B τ X)
include h

omit mΩ in
theorem Obs.go (i : ℕ) : MeasurableSet[𝒢 i] (Go B τ i) :=
  @MeasurableSet.inter _ (𝒢 i) _ _ (h.here i) (h.time i measurableSet_Ioi)

omit mΩ in
/-- The path is known at every known time before the observed time. -/
theorem Obs.tail (i : ℕ) {s : Ω → ℝ≥0} (hs : Measurable[𝒢 i] s) (hle : ∀ ω, s ω ≤ τ i ω) :
    Measurable[𝒢 i] ((B i).indicator fun ω => (X ω).η (s ω)) := by
  have h3 := @eval_meas Ω (𝒢 i) ℂ _ _ _ _ (fun t => (B i).indicator fun ω => (X ω).η (min t (τ i ω))) (fun ω => ?_) (h.path i) s hs
  · convert h3 using 1
    funext ω
    by_cases hω : ω ∈ B i
    · rw [indicator_of_mem hω, indicator_of_mem hω, min_eq_left (hle ω)]
    · rw [indicator_of_notMem hω, indicator_of_notMem hω]
  · by_cases hω : ω ∈ B i
    · simp only [indicator_of_mem hω]; exact (h.val ω).1.comp (continuous_id.min continuous_const)
    · simp only [indicator_of_notMem hω]; exact continuous_const

omit mΩ in
theorem Obs.cval (i : ℕ) : ∀ ω ∈ Go B τ i, (Xc X τ i ω).valid := fun ω hω => cut_valid (h.val ω) hω.2

theorem Obs.ym (i : ℕ) : ∀ s ≤ 1, Measurable[𝒢 i] fun ω => (Yc X B τ i ω).η s := fun s hs => by
  have h1 : Measurable[𝒢 i] fun ω => s * τ i ω := (h.time i).const_mul s
  have h2 := (h.tail i h1 fun ω => mul_le_of_le_one_left zero_le hs).indicator (h.go i)
  convert h2 using 1
  funext ω
  by_cases hω : ω ∈ Go B τ i
  · rw [indicator_of_mem hω, indicator_of_mem hω.1, Yc_eq hω]
    exact ite_eq_left hs
  · rw [indicator_of_notMem hω]
    simp only [Yc, hω, ite_false]

theorem Obs.yval (i : ℕ) : ∀ ω ∈ Go B τ i, (Yc X B τ i ω).valid := fun ω hω => by rw [Yc_eq hω]; exact h.cval i ω hω

/-- Hitting a closed set is known. -/
theorem Obs.hitC (i : ℕ) {C : Set ℂ} (hC : IsClosed C) :
    MeasurableSet[𝒢 i] {ω | Disjoint (Tr (Xc X τ i) (Go B τ i) 1 ω) C} := by
  classical
  have h1 := @measurableSet_hit Ω (𝒢 i) (Yc X B τ i) (Go B τ i) 1 (h.go i) (h.yval i) (h.ym i) C hC
  have e : {ω | Disjoint (Tr (Xc X τ i) (Go B τ i) 1 ω) C} =
      ({ω | ω ∈ Go B τ i ∧ ∃ s ∈ Icc 0 1, (Yc X B τ i ω).η s ∈ C} ∪ ((Go B τ i)ᶜ ∩ {_ω | (0 : ℂ) ∈ C}))ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, mem_union, mem_inter_iff]
    by_cases hω : ω ∈ Go B τ i
    · have : Tr (Xc X τ i) (Go B τ i) 1 ω = (Yc X B τ i ω).η '' Icc 0 1 := by rw [Yc_eq hω]; exact ite_eq_left hω
      rw [this, disjoint_left]
      simp only [hω, true_and, not_true, false_and, or_false, mem_image, forall_exists_index, and_imp, not_exists, not_and]
      exact ⟨fun h s hs hc => h s hs rfl hc, fun h z s hs hz hc => h s hs (hz ▸ hc)⟩
    · have : Tr (Xc X τ i) (Go B τ i) 1 ω = {0} := ite_eq_right hω
      rw [this, disjoint_singleton_left]
      simp [hω]
  rw [e]
  exact @MeasurableSet.compl _ _ (𝒢 i) (@MeasurableSet.union _ (𝒢 i) _ _ h1
    (@MeasurableSet.inter _ (𝒢 i) _ _ (@MeasurableSet.compl _ _ (𝒢 i) (h.go i)) (@MeasurableSet.const _ (𝒢 i) _)))

theorem Obs.hit (i : ℕ) : @IsDyadicHitMeasurable Ω (𝒢 i) (Tr (Xc X τ i) (Go B τ i) 1) := by
  intro n k
  have : {ω | (dyadicSquare n k ∩ Tr (Xc X τ i) (Go B τ i) 1 ω).Nonempty} =
      {ω | Disjoint (Tr (Xc X τ i) (Go B τ i) 1 ω) (dyadicSquare n k)}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, disjoint_iff_inter_eq_empty, ← ne_eq, ← nonempty_iff_ne_empty]
    rw [inter_comm]
  rw [this]
  exact @MeasurableSet.compl _ _ (𝒢 i) (h.hitC i (isCompact_dyadicSquare n k).isClosed)

omit mΩ in
theorem Obs.tr_eq (i : ℕ) {ω : Ω} (hω : ω ∈ B i) : Tr (Xc X τ i) (Go B τ i) 1 ω = (X ω).track (τ i ω) := by
  by_cases h0 : 0 < τ i ω
  · have : Tr (Xc X τ i) (Go B τ i) 1 ω = (Xc X τ i ω).track 1 := by simp only [Tr]; exact ite_eq_left ⟨hω, h0⟩
    rw [this]; exact cut_track _ _
  · have h1 : τ i ω = 0 := le_antisymm (not_lt.1 h0) zero_le
    have : Tr (Xc X τ i) (Go B τ i) 1 ω = {0} := by simp only [Tr]; exact ite_eq_right fun hc => h0 hc.2
    rw [this, h1]; unfold HalfPath.track
    rw [Icc_self, image_singleton, (h.val ω).2.1]

/-- **Survival of a compact set is known.** -/
theorem Obs.surv (i : ℕ) {K : Set ℂ} (hK : IsCompact K) : MeasurableSet[𝒢 i] (B i ∩ {ω | K ⊆ (X ω).exterior (τ i ω)}) := by
  classical
  set A : Ω → Set ℂ := Tr (Xc X τ i) (Go B τ i) 1 with hA
  have hcomp : ∀ ω, IsCompact (A ω) := Tr_compact (h.cval i)
  have hhit : @IsDyadicHitMeasurable Ω (𝒢 i) A := h.hit i
  have hAe : ∀ ω ∈ B i, A ω = (X ω).track (τ i ω) := fun ω hω => h.tr_eq i hω
  have e : B i ∩ {ω | K ⊆ (X ω).exterior (τ i ω)} = B i ∩
      ⋃ F : {F : Finset (ℚ × ℚ × ℚ) // K ⊆ ballsU F ∧ ballsK F ⊆ H}, ⋂ b : F.1,
        ({_ω | ((b : ℚ × ℚ × ℚ).2.2 : ℝ) < 0} ∪ ({ω | Disjoint (A ω) (closedBall (ratCentre b) ((b : ℚ × ℚ × ℚ).2.2 : ℝ))} ∩
          {ω | ratCentre b ∈ QuantumZipper.H \ fillH (A ω)})) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, mem_union]
    refine and_congr_right fun hω => ?_
    have ha := h.val ω
    have hE : (X ω).exterior (τ i ω) = H \ fillH (A ω) := by rw [hAe ω hω]; exact ext_eq ha _
    have hcl : IsClosed (A ω) := (hcomp ω).isClosed
    rw [hE]
    constructor
    · intro hs
      have hO : IsOpen (H \ fillH (A ω)) := by rw [← hE]; exact N29_8Fin.ext_open ha _
      obtain ⟨F, h1, h2⟩ := exists_rationalBalls hK hO hs
      refine ⟨⟨F, h1, h2.trans sdiff_subset⟩, fun b => ?_⟩
      rcases lt_or_ge ((b : ℚ × ℚ × ℚ).2.2 : ℝ) 0 with hb | hb
      · exact Or.inl hb
      right
      have h3 : closedBall (ratCentre b) ((b : ℚ × ℚ × ℚ).2.2 : ℝ) ⊆ H \ fillH (A ω) :=
        fun z hz => h2 (mem_iUnion₂.2 ⟨b.1, b.2, hz⟩)
      exact ⟨disjoint_left.2 fun z hz hzb => (HalfPlaneSep.H_diff_fillH_subset_H_diff hcl (h3 hzb)).2 hz,
        h3 (mem_closedBall_self hb)⟩
    · rintro ⟨⟨F, h1, h2⟩, h3⟩ z hz
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 (h1 hz)
      have hr : 0 < (b.2.2 : ℝ) := (dist_nonneg).trans_lt (mem_ball.1 hzb)
      obtain ⟨h4, h5⟩ := (h3 ⟨b, hb⟩).resolve_left (not_lt.2 hr.le)
      exact N29_8Fin.ball_sub hcl (convex_closedBall _ _).isPreconnected
        (fun y hy => h2 (mem_iUnion₂.2 ⟨b, hb, hy⟩)) h4 (mem_closedBall_self hr.le) h5 (ball_subset_closedBall hzb)
  rw [e]
  refine @MeasurableSet.inter _ (𝒢 i) _ _ (h.here i) (@MeasurableSet.iUnion _ _ (𝒢 i) _ _ fun F =>
    @MeasurableSet.iInter _ _ (𝒢 i) _ _ fun b => @MeasurableSet.union _ (𝒢 i) _ _ (@MeasurableSet.const _ (𝒢 i) _)
      (@MeasurableSet.inter _ (𝒢 i) _ _ (h.hitC i isClosed_closedBall) ?_))
  exact @measurableSet_mem_H_diff_fillH Ω (𝒢 i) A hhit hcomp _

/-- The capacity is known. -/
theorem Obs.cap (i : ℕ) : Measurable[𝒢 i] ((B i).indicator fun ω => ((X ω).cap (τ i ω) : ℝ)) := by
  classical
  have h1 := @measurable_cap Ω (𝒢 i) (Yc X B τ i) (Go B τ i) 1 (h.go i) (h.yval i) (h.ym i)
  convert h1 using 1
  funext ω
  by_cases hω : ω ∈ B i
  · rw [indicator_of_mem hω]
    by_cases h0 : ω ∈ Go B τ i
    · rw [ite_eq_left h0, Yc_eq h0, Xc, (data_congr (cut_track (X ω) (τ i ω))).2.1]
    · have h2 : τ i ω = 0 := le_antisymm (not_lt.1 fun hc => h0 ⟨hω, hc⟩) zero_le
      rw [ite_eq_right h0, h2, cap_zero (h.val ω), NNReal.coe_zero]
  · rw [indicator_of_notMem hω, ite_eq_right fun h0 => hω h0.1]

end IGBlueprint.Lib.N79_1RulWst
