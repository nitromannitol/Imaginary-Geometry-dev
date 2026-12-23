import IGBlueprint.Lib.N44_2FinCut

/-!
# Node 44.2, step `EdgeStep`: measurability at the observed times

`Lab.tail`: the path is known up to the observed time, at every time which is known. `Lab.surv`, `Lab.cap`: survival of a compact set and
the capacity are known. `Live`: a property of the path which is known at the observed times, which is lost only once and never at once.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE InteractingSLE.Coupling InteractingSLE.Restart

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω}
  {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}

/-- The set on which the path up to the `i`-th time is not constant. -/
def Go (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (i : ℕ) : Set Ω := B i ∩ {ω | 0 < τ i ω}

/-- The path cut at the `i`-th time. -/
def Xc (X : Ω → HalfPath) (τ : ℕ → Ω → ℝ≥0) (i : ℕ) (ω : Ω) : HalfPath := cut (X ω) (τ i ω)

open scoped Classical in
/-- The cut path, set to zero where the time is zero. -/
def Yc (X : Ω → HalfPath) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (i : ℕ) (ω : Ω) : HalfPath := if ω ∈ Go B τ i then Xc X τ i ω else ⟨fun _ => 0⟩

omit mΩ in
theorem Yc_eq {i : ℕ} {ω : Ω} (hω : ω ∈ Go B τ i) : Yc X B τ i ω = Xc X τ i ω := ite_eq_left hω

theorem eval_meas {Ω : Type} [MeasurableSpace Ω] {E : Type} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E]
    [BorelSpace E] {Y : ℝ≥0 → Ω → E} (hc : ∀ ω, Continuous fun t => Y t ω) (hm : ∀ t, Measurable (Y t)) {s : Ω → ℝ≥0} (hs : Measurable s) :
    Measurable fun ω => Y (s ω) ω :=
  (measurable_uncurry_of_continuous_of_measurable (u := Y) hc hm).comp (hs.prodMk measurable_id)

section
variable (h : Lab P 𝒢 B τ X)
include h

theorem Lab.go (i : ℕ) : MeasurableSet[𝒢 i] (Go B τ i) :=
  @MeasurableSet.inter _ (𝒢 i) _ _ (h.here i) (h.time i measurableSet_Ioi)

/-- The path is known at every known time before the observed time. -/
theorem Lab.tail (i : ℕ) {s : Ω → ℝ≥0} (hs : Measurable[𝒢 i] s) (hle : ∀ ω, s ω ≤ τ i ω) :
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

theorem Lab.cval (i : ℕ) : ∀ ω ∈ Go B τ i, (Xc X τ i ω).valid := fun ω hω => cut_valid (h.val ω) hω.2

theorem Lab.ym (i : ℕ) : ∀ s ≤ 1, Measurable[𝒢 i] fun ω => (Yc X B τ i ω).η s := fun s hs => by
  have h1 : Measurable[𝒢 i] fun ω => s * τ i ω := (h.time i).const_mul s
  have h2 := (h.tail i h1 fun ω => mul_le_of_le_one_left zero_le hs).indicator (h.go i)
  convert h2 using 1
  funext ω
  by_cases hω : ω ∈ Go B τ i
  · rw [indicator_of_mem hω, indicator_of_mem hω.1, Yc_eq hω]
    exact ite_eq_left hs
  · rw [indicator_of_notMem hω]
    simp only [Yc, hω, ite_false]

theorem Lab.yval (i : ℕ) : ∀ ω ∈ Go B τ i, (Yc X B τ i ω).valid := fun ω hω => by rw [Yc_eq hω]; exact h.cval i ω hω

/-- Hitting a closed set is known. -/
theorem Lab.hitC (i : ℕ) {C : Set ℂ} (hC : IsClosed C) :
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

theorem Lab.hit (i : ℕ) : @IsDyadicHitMeasurable Ω (𝒢 i) (Tr (Xc X τ i) (Go B τ i) 1) := by
  intro n k
  have : {ω | (dyadicSquare n k ∩ Tr (Xc X τ i) (Go B τ i) 1 ω).Nonempty} =
      {ω | Disjoint (Tr (Xc X τ i) (Go B τ i) 1 ω) (dyadicSquare n k)}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, disjoint_iff_inter_eq_empty, ← ne_eq, ← nonempty_iff_ne_empty]
    rw [inter_comm]
  rw [this]
  exact @MeasurableSet.compl _ _ (𝒢 i) (h.hitC i (isCompact_dyadicSquare n k).isClosed)

theorem Lab.tr_eq (i : ℕ) {ω : Ω} (hω : ω ∈ B i) : Tr (Xc X τ i) (Go B τ i) 1 ω = (X ω).track (τ i ω) := by
  by_cases h0 : 0 < τ i ω
  · have : Tr (Xc X τ i) (Go B τ i) 1 ω = (Xc X τ i ω).track 1 := by simp only [Tr]; exact ite_eq_left ⟨hω, h0⟩
    rw [this]; exact cut_track _ _
  · have h1 : τ i ω = 0 := le_antisymm (not_lt.1 h0) zero_le
    have : Tr (Xc X τ i) (Go B τ i) 1 ω = {0} := by simp only [Tr]; exact ite_eq_right fun hc => h0 hc.2
    rw [this, h1]; unfold HalfPath.track
    rw [Icc_self, image_singleton, (h.val ω).2.1]

/-- **Survival of a compact set is known.** -/
theorem Lab.surv (i : ℕ) {K : Set ℂ} (hK : IsCompact K) : MeasurableSet[𝒢 i] (B i ∩ {ω | K ⊆ (X ω).exterior (τ i ω)}) := by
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
theorem Lab.cap (i : ℕ) : Measurable[𝒢 i] ((B i).indicator fun ω => ((X ω).cap (τ i ω) : ℝ)) := by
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

/-- Staying in a disc is known. -/
theorem Lab.disc (i : ℕ) (ρ : ℝ) : MeasurableSet[𝒢 i] (B i ∩ {ω | ∀ s ≤ τ i ω, ‖(X ω).η s‖ < ρ}) := by
  have h1 := h.hitC i (C := {z | ρ ≤ ‖z‖}) (isClosed_le continuous_const continuous_norm)
  have e : B i ∩ {ω | ∀ s ≤ τ i ω, ‖(X ω).η s‖ < ρ} = B i ∩ {ω | Disjoint (Tr (Xc X τ i) (Go B τ i) 1 ω) {z | ρ ≤ ‖z‖}} := by
    ext ω
    refine and_congr_right fun hω => ?_
    show _ ↔ Disjoint _ _
    rw [h.tr_eq i hω, disjoint_left]
    constructor
    · rintro h2 _ ⟨s, hs, rfl⟩ h3; exact absurd (h2 s hs.2) (not_lt.2 h3)
    · intro h2 s hs; exact not_le.1 (h2 ⟨s, ⟨zero_le, hs⟩, rfl⟩)
  rw [e]
  exact @MeasurableSet.inter _ (𝒢 i) _ _ (h.here i) h1

end

/-! ### Properties which are lost only once -/

/-- A property of the times which is known at the observed times, which holds up to some time and not only at this time. -/
structure Live (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (A : Ω → ℝ≥0 → Prop) : Prop where
  lab : ∀ i, MeasurableSet[𝒢 i] (B i ∩ {ω | A ω (τ i ω)})
  down : ∀ ω (s t : ℝ≥0), s ≤ t → A ω t → A ω s
  right : ∀ ω t, A ω t → ∀ᶠ s in 𝓝[>] t, A ω s

theorem Lab.live_surv (h : Lab P 𝒢 B τ X) {K : Set ℂ} (hK : IsCompact K) : Live 𝒢 B τ fun ω t => K ⊆ (X ω).exterior t where
  lab i := h.surv i hK
  down ω s t hst h1 := by rw [ext_eq (h.val ω)] at h1 ⊢; exact h1.trans (ext_anti hst)
  right ω _ h1 := next_ev (h.val ω) hK h1

theorem Lab.live_disc (h : Lab P 𝒢 B τ X) (ρ : ℝ) : Live 𝒢 B τ fun ω t => ∀ s ≤ t, ‖(X ω).η s‖ < ρ where
  lab i := h.disc i ρ
  down ω s t hst h1 r hr := h1 r (hr.trans hst)
  right ω t h1 := by
    obtain ⟨u, hu, h2⟩ := exists_Ico_subset_of_mem_nhds (((h.val ω).1.norm.continuousAt (x := t)).preimage_mem_nhds
      (Iio_mem_nhds (h1 t le_rfl))) ⟨t + 1, lt_add_one t⟩
    filter_upwards [Ioo_mem_nhdsGT hu] with s hs r hr
    rcases le_or_gt r t with h3 | h3
    · exact h1 r h3
    · exact h2 ⟨h3.le, hr.trans_lt hs.2⟩

omit mΩ in
theorem Live.and {A A' : Ω → ℝ≥0 → Prop} (h : Live 𝒢 B τ A) (h' : Live 𝒢 B τ A') : Live 𝒢 B τ fun ω t => A ω t ∧ A' ω t where
  lab i := by
    have e : B i ∩ {ω | A ω (τ i ω) ∧ A' ω (τ i ω)} = (B i ∩ {ω | A ω (τ i ω)}) ∩ (B i ∩ {ω | A' ω (τ i ω)}) := by
      ext ω; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
    rw [e]; exact @MeasurableSet.inter _ (𝒢 i) _ _ (h.lab i) (h'.lab i)
  down ω s t hst h1 := ⟨h.down ω s t hst h1.1, h'.down ω s t hst h1.2⟩
  right ω t h1 := (h.right ω t h1.1).and (h'.right ω t h1.2)

/-- **Such a property is known at every time `S`.** -/
theorem Live.seen (h : Lab P 𝒢 B τ X) {A : Ω → ℝ≥0 → Prop} (hA : Live 𝒢 B τ A) {S : Ω → ℝ≥0} (hS : Stp 𝒢 B τ S) :
    Seen 𝒢 B τ S {ω | A ω (S ω)} := fun i => by
  have e : {ω | A ω (S ω)} ∩ past B τ S i = (B i ∩ {ω | A ω (τ i ω)}) ∩ past B τ S i ∪
      ⋃ j, ((B j ∩ {ω | A ω (τ j ω)} ∩ past B τ S j) ∩ B j ∩ (B i ∩ {ω | τ j ω < τ i ω})) := by
    ext ω
    simp only [past, mem_inter_iff, mem_ofPred_eq, mem_union, mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h3).1 (hA.right ω _ h1)
      obtain ⟨j, h4, h5, h6⟩ := h.dense ω (S ω) (min v (τ i ω)) (lt_min hv h3)
      exact Or.inr ⟨j, ⟨⟨⟨h4, hsub ⟨h5, h6.trans_le (min_le_left _ _)⟩⟩, h4, h5⟩, h4⟩, h2, h6.trans_le (min_le_right _ _)⟩
    · rintro (⟨⟨-, h1⟩, h2, h3⟩ | ⟨j, ⟨⟨⟨h4, h5⟩, -, h6⟩, -⟩, h2, h7⟩)
      · exact ⟨hA.down ω _ _ h3.le h1, h2, h3⟩
      · exact ⟨hA.down ω _ _ h6.le h5, h2, h6.trans h7⟩
  rw [e]
  refine @MeasurableSet.union _ (𝒢 i) _ _ (@MeasurableSet.inter _ (𝒢 i) _ _ (hA.lab i) (hS i))
    (@MeasurableSet.iUnion _ _ (𝒢 i) _ _ fun j => h.nest j i _ (@MeasurableSet.inter _ (𝒢 j) _ _ (hA.lab j) (hS j)))

end IGBlueprint.Lib.N44_2Fin
