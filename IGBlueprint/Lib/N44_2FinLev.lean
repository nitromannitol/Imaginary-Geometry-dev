import IGBlueprint.Lib.N44_2FinMea
import InteractingSLE.Stochastic.Martingale.Backward

/-!
# Node 44.2, step `EdgeStep`: conditional expectations at a time

`kn`: what is known at the first of the first `n` observed times after `S`. These σ-algebras decrease to the information `gs` at the
time `S`. `Lab.levy`: hence the conditional expectation at the time `S` is the limit of those at the observed times after `S`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω}
  {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath} {S : Ω → ℝ≥0}

/-- The information at the first of the first `n` observed times after `S`. -/
@[instance_reducible] def kn (h : Lab P 𝒢 B τ X) (hS : Stp 𝒢 B τ S) (n : ℕ) : MeasurableSpace Ω where
  MeasurableSet' A := MeasurableSet A ∧ ∀ i < n, MeasurableSet[𝒢 i] (A ∩ sel B τ S n i)
  measurableSet_empty := ⟨MeasurableSet.empty, fun i _ => by rw [empty_inter]; exact @MeasurableSet.empty _ (𝒢 i)⟩
  measurableSet_compl D hD := ⟨hD.1.compl, fun i hi => by
    have : Dᶜ ∩ sel B τ S n i = sel B τ S n i \ (D ∩ sel B τ S n i) := by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
    rw [this]; exact @MeasurableSet.diff _ (𝒢 i) _ _ (h.sel_meas hS n i) (hD.2 i hi)⟩
  measurableSet_iUnion D hD := ⟨MeasurableSet.iUnion fun k => (hD k).1, fun i hi => by
    rw [iUnion_inter]; exact @MeasurableSet.iUnion _ _ (𝒢 i) _ _ fun k => (hD k).2 i hi⟩

variable (h : Lab P 𝒢 B τ X) (hS : Stp 𝒢 B τ S)

theorem kn_le (n : ℕ) : kn h hS n ≤ mΩ := fun _ hA => hA.1

include h hS in
/-- An event known at an earlier selected time is known at a later observed time. -/
theorem kn_step {n i j : ℕ} {A : Set Ω} (hA : MeasurableSet[𝒢 j] (A ∩ sel B τ S n j)) :
    MeasurableSet[𝒢 i] (A ∩ sel B τ S n j ∩ {ω | τ j ω < τ i ω} ∩ past B τ S i) := by
  have e : A ∩ sel B τ S n j ∩ {ω | τ j ω < τ i ω} ∩ past B τ S i =
      ((A ∩ sel B τ S n j) ∩ B j ∩ (B i ∩ {ω | τ j ω < τ i ω})) ∩ past B τ S i := by
    ext ω; simp only [sel, past, mem_inter_iff, mem_ofPred_eq, Set.mem_sdiff]; tauto
  rw [e]
  exact @MeasurableSet.inter _ (𝒢 i) _ _ (h.nest j i _ hA) (hS i)

theorem kn_anti : Antitone (kn h hS) := by
  refine antitone_nat_of_succ_le fun n A hA => ⟨hA.1, fun i hi => ?_⟩
  have e : A ∩ sel B τ S n i = (A ∩ sel B τ S (n + 1) i) ∪
      ((A ∩ sel B τ S (n + 1) n ∩ {ω | τ n ω < τ i ω} ∩ past B τ S i) ∩ sel B τ S n i) := by
    ext ω
    simp only [mem_inter_iff, mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : ω ∈ past B τ S n ∧ τ n ω < τ i ω
      · refine Or.inr ⟨⟨⟨⟨h1, h3.1, fun hc => ?_⟩, h3.2⟩, h2.1⟩, h2⟩
        simp only [mem_iUnion] at hc
        obtain ⟨j, hj, h4, h5⟩ := hc
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hj) with h6 | h6
        · exact h2.2 (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 h6, h4, h5.trans h3.2⟩)
        · subst h6; exact lt_irrefl (τ j ω) h5
      · refine Or.inl ⟨h1, h2.1, fun hc => ?_⟩
        simp only [mem_iUnion] at hc
        obtain ⟨j, hj, h4, h5⟩ := hc
        rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 hj) with h6 | h6
        · exact h2.2 (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 h6, h4, h5⟩)
        · subst h6; exact h3 ⟨h4, h5⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · refine ⟨h1, h2, fun hc => h3 ?_⟩
        simp only [mem_iUnion] at hc ⊢
        obtain ⟨j, hj, h4⟩ := hc
        exact ⟨j, Finset.mem_range.2 ((Finset.mem_range.1 hj).trans n.lt_succ_self), h4⟩
      · exact ⟨h1.1.1.1, h2⟩
  rw [e]
  exact @MeasurableSet.union _ (𝒢 i) _ _ (hA.2 i (hi.trans n.lt_succ_self))
    (@MeasurableSet.inter _ (𝒢 i) _ _ (kn_step h hS (hA.2 n n.lt_succ_self)) (h.sel_meas hS n i))

theorem kn_iInf : ⨅ n, kn h hS n = gs hS := by
  refine le_antisymm (fun A hA => ?_) (le_iInf fun n A hA => ⟨h.meas hA, fun i _ => ?_⟩)
  · simp only [MeasurableSpace.measurableSet_iInf] at hA
    intro i
    have hA' := (hA (i + 1)).2
    have e : A ∩ past B τ S i = (A ∩ sel B τ S (i + 1) i) ∪
        ⋃ j : Fin (i + 1), (A ∩ sel B τ S (i + 1) j ∩ {ω | τ j ω < τ i ω} ∩ past B τ S i) := by
      ext ω
      simp only [mem_inter_iff, mem_union, mem_iUnion]
      constructor
      · rintro ⟨h1, h2⟩
        classical
        have hne : ((Finset.range (i + 1)).filter fun j => ω ∈ past B τ S j).Nonempty :=
          ⟨i, Finset.mem_filter.2 ⟨Finset.self_mem_range_succ i, h2⟩⟩
        obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ (fun j => τ j ω) hne
        obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hj
        have hs : ω ∈ sel B τ S (i + 1) j := ⟨h5, fun hc => by
          simp only [mem_iUnion] at hc
          obtain ⟨k, hk, h6, h7⟩ := hc
          exact absurd h7 (not_lt.2 (hmin k (Finset.mem_filter.2 ⟨hk, h6⟩)))⟩
        rcases (hmin i (Finset.mem_filter.2 ⟨Finset.self_mem_range_succ i, h2⟩)).lt_or_eq with h6 | h6
        · exact Or.inr ⟨⟨j, Finset.mem_range.1 h4⟩, ⟨⟨h1, hs⟩, h6⟩, h2⟩
        · have := h.inj ω j i h5.1 h2.1 h6
          subst this; exact Or.inl ⟨h1, hs⟩
      · rintro (⟨h1, h2, -⟩ | ⟨j, ⟨⟨h1, -⟩, -⟩, h2⟩)
        · exact ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
    rw [e]
    exact @MeasurableSet.union _ (𝒢 i) _ _ (hA' i i.lt_succ_self)
      (@MeasurableSet.iUnion _ _ (𝒢 i) _ _ fun j => kn_step h hS (hA' j j.2))
  · have e : A ∩ sel B τ S n i = (A ∩ past B τ S i) ∩ sel B τ S n i := by
      ext ω; simp only [sel, mem_inter_iff, Set.mem_sdiff]; tauto
    rw [e]
    exact @MeasurableSet.inter _ (𝒢 i) _ _ (hA i) (h.sel_meas hS n i)

/-- On the event that the `i`-th time is the first one, conditioning is on what is known at the `i`-th time. -/
theorem kn_cond [IsFiniteMeasure P] {n i : ℕ} (hi : i < n) (f : Ω → ℝ) :
    ∀ᵐ ω ∂P, ω ∈ sel B τ S n i → condExp (kn h hS n) P f ω = condExp (𝒢 i) P f ω := by
  have hs : MeasurableSet (sel B τ S n i) := h.le i _ (h.sel_meas hS n i)
  have key : ∀ t : Set Ω, MeasurableSet[kn h hS n] (sel B τ S n i ∩ t) ↔ MeasurableSet[𝒢 i] (sel B τ S n i ∩ t) := fun t => by
    constructor
    · intro h1
      have := h1.2 i hi
      rwa [show sel B τ S n i ∩ t ∩ sel B τ S n i = sel B τ S n i ∩ t by ext ω; simp only [mem_inter_iff]; tauto] at this
    · intro h1
      refine ⟨h.le i _ h1, fun j hj => ?_⟩
      by_cases hij : j = i
      · subst hij
        rwa [show sel B τ S n j ∩ t ∩ sel B τ S n j = sel B τ S n j ∩ t by ext ω; simp only [mem_inter_iff]; tauto]
      · rw [show sel B τ S n i ∩ t ∩ sel B τ S n j = ∅ from eq_empty_of_forall_notMem fun ω hω =>
          hij (h.sel_unique hj hi hω.2 hω.1.1)]
        exact @MeasurableSet.empty _ (𝒢 j)
  have h2 := condExp_ae_eq_restrict_of_measurableSpace_eq_on (μ := P) (f := f) (kn_le h hS n) (h.le i)
    (s := sel B τ S n i) (by simpa using (key univ).2 (by simpa using h.sel_meas hS n i)) key
  exact (ae_restrict_iff' hs).1 h2

/-! ### The observed times just after `S` -/

/-- The filter of the observed times just after `S`. -/
def nx (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (S : Ω → ℝ≥0) (ω : Ω) : Filter ℕ := comap (fun i => τ i ω) (𝓝[>] S ω) ⊓ 𝓟 {i | ω ∈ B i}

open scoped Classical in
/-- The first of the first `n` observed times after `S`. -/
def fst (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (S : Ω → ℝ≥0) (n : ℕ) (ω : Ω) : ℕ :=
  if h : ∃ i, i < n ∧ ω ∈ sel B τ S n i then h.choose else 0

include h in
theorem fst_ev (ω : Ω) : ∀ᶠ n in atTop, fst B τ S n ω < n ∧ ω ∈ sel B τ S n (fst B τ S n ω) := by
  filter_upwards [h.sel_ev S ω (lt_add_one (S ω))] with n hn
  have hx : ∃ i, i < n ∧ ω ∈ sel B τ S n i := by
    obtain ⟨i, hi, hs, -⟩ := hn; exact ⟨i, hi, hs⟩
  have : fst B τ S n ω = hx.choose := by unfold fst; exact dif_pos hx
  rw [this]; exact hx.choose_spec

include h in
theorem fst_tendsto (ω : Ω) : Tendsto (fun n => fst B τ S n ω) atTop (nx B τ S ω) := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_principal.2 ?_⟩
  · refine tendsto_def.2 fun V hV => ?_
    filter_upwards [h.sel_near S ω hV, fst_ev h (S := S) ω] with n ⟨i, hi, hs, hV'⟩ hf
    show τ (fst B τ S n ω) ω ∈ V
    rw [h.sel_unique hf.1 hi hf.2 hs]; exact hV'
  · filter_upwards [fst_ev h (S := S) ω] with n hf using hf.2.1.1

include h in
/-- **Conditional expectations at the time `S` are limits of those at the observed times.** -/
theorem Lab.levy [IsProbabilityMeasure P] {A : Ω → ℝ≥0 → Prop} (hA : Live 𝒢 B τ A) {f : Ω → ℝ} (hf : MemLp f 2 P) {R : ℕ → Ω → ℝ}
    (hR : ∀ i, ∀ᵐ ω ∂P, ω ∈ B i → A ω (τ i ω) → condExp (𝒢 i) P f ω = R i ω) {ms : ℕ → ℕ} (hms : StrictMono ms) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, A ω (S ω) →
      Tendsto (fun k => R (fst B τ S (ms (ns k)) ω) ω) atTop (𝓝 (condExp (gs hS) P f ω)) := by
  have h1 := InteractingSLE.Martingale.tendstoInMeasure_condExp_iInf (kn_le h hS) (kn_anti h hS) hf
  rw [kn_iInf] at h1
  have h2 : TendstoInMeasure P (fun n => condExp (kn h hS (ms n)) P f) atTop (condExp (gs hS) P f) :=
    fun ε hε => (h1 ε hε).comp hms.tendsto_atTop
  obtain ⟨ns, h3, h4⟩ := h2.exists_seq_tendsto_ae
  refine ⟨ns, h3, ?_⟩
  have h5 : ∀ᵐ ω ∂P, ∀ n i, i < n → ω ∈ sel B τ S n i → condExp (kn h hS n) P f ω = condExp (𝒢 i) P f ω :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun i => by
      by_cases hi : i < n
      · exact (kn_cond h hS hi f).mono fun ω h6 _ => h6
      · exact ae_of_all _ fun ω h6 => absurd h6 hi
  filter_upwards [h4, h5, ae_all_iff.2 hR] with ω h6 h7 h8 h9
  refine h6.congr' ?_
  have ht : Tendsto (fun k => ms (ns k)) atTop atTop := hms.tendsto_atTop.comp h3.tendsto_atTop
  have h10 : ∀ᶠ n in atTop, A ω (τ (fst B τ S n ω) ω) := by
    have := (fst_tendsto h (S := S) ω).mono_right (inf_le_left)
    exact (tendsto_comap_iff.1 this).eventually (hA.right ω _ h9)
  filter_upwards [ht.eventually (fst_ev h (S := S) ω), ht.eventually h10] with k h11 h12
  rw [h7 _ _ h11.1 h11.2, h8 _ h11.2.1.1 h12]

include h in
theorem Lab.levy_lim [IsProbabilityMeasure P] {A : Ω → ℝ≥0 → Prop} (hA : Live 𝒢 B τ A) {f : Ω → ℝ} (hf : MemLp f 2 P) {R : ℕ → Ω → ℝ}
    (hR : ∀ i, ∀ᵐ ω ∂P, ω ∈ B i → A ω (τ i ω) → condExp (𝒢 i) P f ω = R i ω) {r : Ω → ℝ}
    (hr : ∀ᵐ ω ∂P, A ω (S ω) → Tendsto (fun i => R i ω) (nx B τ S ω) (𝓝 (r ω))) :
    ∀ᵐ ω ∂P, A ω (S ω) → condExp (gs hS) P f ω = r ω := by
  obtain ⟨ns, h1, h2⟩ := h.levy hS hA hf hR strictMono_id
  filter_upwards [h2, hr] with ω h3 h4 h5
  exact tendsto_nhds_unique (h3 h5) ((h4 h5).comp ((fst_tendsto h ω).comp h1.tendsto_atTop))

end IGBlueprint.Lib.N44_2Fin
