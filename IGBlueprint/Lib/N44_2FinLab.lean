import IGBlueprint.Lib.N29_8FinCov

/-!
# Node 44.2, step `EdgeStep`: countably many observed times of a half path

`Lab`: the times `τ i` (on the events `B i`) are dense, and `𝒢 i` is what is known at the time `τ i`. No order of the indices is
assumed. `Stp S`: it is known at each observed time whether `S` has passed. `labF`: the filtration of the clock, which is right
continuous. `pass`: an identity of integrals over the events known at the observed times holds at every time `S`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω}
  {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}

/-- Countably many observed times of a half path. -/
structure Lab (P : Measure Ω) (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (X : Ω → HalfPath) : Prop where
  le : ∀ i, 𝒢 i ≤ mΩ
  null : ∀ i s, MeasurableSet s → P s = 0 → MeasurableSet[𝒢 i] s
  here : ∀ i, MeasurableSet[𝒢 i] (B i)
  time : ∀ i, Measurable[𝒢 i] (τ i)
  path : ∀ i (t : ℝ≥0), Measurable[𝒢 i] ((B i).indicator fun ω => (X ω).η (min t (τ i ω)))
  nest : ∀ i j A, MeasurableSet[𝒢 i] A → MeasurableSet[𝒢 j] (A ∩ B i ∩ (B j ∩ {ω | τ i ω < τ j ω}))
  inj : ∀ ω i j, ω ∈ B i → ω ∈ B j → τ i ω = τ j ω → i = j
  dense : ∀ ω (s t : ℝ≥0), s < t → ∃ i, ω ∈ B i ∧ s < τ i ω ∧ τ i ω < t
  val : ∀ ω, (X ω).valid

/-- The `i`-th time is after `S`. -/
def past (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (S : Ω → ℝ≥0) (i : ℕ) : Set Ω := B i ∩ {ω | S ω < τ i ω}

/-- A random time whose comparison with the observed times is known. -/
def Stp (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (S : Ω → ℝ≥0) : Prop :=
  ∀ i, MeasurableSet[𝒢 i] (past B τ S i)

/-- An event known at the time `S`, seen at the observed times. -/
def Seen (𝒢 : ℕ → MeasurableSpace Ω) (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (S : Ω → ℝ≥0) (E : Set Ω) : Prop :=
  ∀ i, MeasurableSet[𝒢 i] (E ∩ past B τ S i)

section
variable (h : Lab P 𝒢 B τ X) {S : Ω → ℝ≥0}
include h

theorem Lab.const (u : ℝ≥0) : Stp 𝒢 B τ fun _ => u := fun i =>
  @MeasurableSet.inter _ (𝒢 i) _ _ (h.here i) (h.time i measurableSet_Ioi)

theorem Lab.cover (S : Ω → ℝ≥0) : ⋃ i, past B τ S i = univ := by
  refine eq_univ_of_forall fun ω => mem_iUnion.2 ?_
  obtain ⟨i, h1, h2, -⟩ := h.dense ω (S ω) (S ω + 1) (lt_add_one _)
  exact ⟨i, h1, h2⟩

theorem Lab.meas {E : Set Ω} (hE : Seen 𝒢 B τ S E) : MeasurableSet E := by
  have : E = ⋃ i, E ∩ past B τ S i := by rw [← inter_iUnion, h.cover S, inter_univ]
  rw [this]; exact MeasurableSet.iUnion fun i => h.le i _ (hE i)

/-- The events known at the time `S`. -/
@[instance_reducible] def gs (hS : Stp 𝒢 B τ S) : MeasurableSpace Ω where
  MeasurableSet' D := Seen 𝒢 B τ S D
  measurableSet_empty i := by rw [empty_inter]; exact @MeasurableSet.empty _ (𝒢 i)
  measurableSet_compl D hD i := by
    have : Dᶜ ∩ past B τ S i = past B τ S i \ (D ∩ past B τ S i) := by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
    rw [this]; exact @MeasurableSet.diff _ (𝒢 i) _ _ (hS i) (hD i)
  measurableSet_iUnion D hD i := by
    rw [iUnion_inter]; exact @MeasurableSet.iUnion _ _ (𝒢 i) _ _ fun k => hD k i

omit h mΩ in
theorem mem_gs (hS : Stp 𝒢 B τ S) {E : Set Ω} : MeasurableSet[gs hS] E ↔ Seen 𝒢 B τ S E := Iff.rfl

theorem Lab.gs_le (hS : Stp 𝒢 B τ S) : gs hS ≤ mΩ := fun _ hE => h.meas hE

omit h mΩ in
theorem Seen.later {T : Ω → ℝ≥0} (hT : Stp 𝒢 B τ T) (hST : ∀ ω, S ω ≤ T ω) {E : Set Ω} (hE : Seen 𝒢 B τ S E) : Seen 𝒢 B τ T E := fun i => by
  have : E ∩ past B τ T i = (E ∩ past B τ S i) ∩ past B τ T i := by
    ext ω
    simp only [past, mem_inter_iff, mem_ofPred_eq]
    have := hST ω
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, this.trans_lt h3⟩, h2, h3⟩
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  rw [this]; exact @MeasurableSet.inter _ (𝒢 i) _ _ (hE i) (hT i)

/-- The filtration of the clock. -/
def labF : Filtration ℝ≥0 mΩ where
  seq u := gs (h.const u)
  mono' _ v huv _ hD := Seen.later (h.const v) (fun _ => huv) hD
  le' u := h.gs_le (h.const u)

theorem mem_labF {u : ℝ≥0} {D : Set Ω} : MeasurableSet[labF h u] D ↔ Seen 𝒢 B τ (fun _ => u) D := Iff.rfl

theorem Lab.seen_null {D : Set Ω} (hD : MeasurableSet D) (h0 : P D = 0) (hS : Stp 𝒢 B τ S) : Seen 𝒢 B τ S D := fun i =>
  h.null i _ (hD.inter (h.le i _ (hS i))) (measure_mono_null inter_subset_left h0)

/-- **The filtration is right continuous.** -/
theorem lab_rc : (labF h).IsRightContinuous := by
  refine ⟨fun u D hD => ?_⟩
  rw [Filtration.rightCont_eq] at hD
  simp only [MeasurableSpace.measurableSet_iInf] at hD
  intro i
  have e : D ∩ past B τ (fun _ => u) i = ⋃ n : ℕ, D ∩ past B τ (fun _ => u + 1 / ((n : ℝ≥0) + 1)) i := by
    ext ω
    simp only [past, mem_inter_iff, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (τ i ω : ℝ) - u from sub_pos.2 h3)
      refine ⟨n, h1, h2, ?_⟩
      rw [← NNReal.coe_lt_coe]; push_cast; linarith
    · rintro ⟨n, h1, h2, h3⟩
      exact ⟨h1, h2, lt_of_le_of_lt le_self_add h3⟩
  rw [e]
  exact @MeasurableSet.iUnion _ _ (𝒢 i) _ _ fun n => hD _ (lt_add_of_pos_right u (by positivity)) i

/-- **Events known at a stopping time.** -/
theorem lab_st {T : Ω → ℝ≥0} (hT : N29_4Fin.ST (labF h) T) {E : Set Ω} (hE : MeasurableSet[hT.measurableSpace] E) :
    Seen 𝒢 B τ T E := fun i => by
  have e : E ∩ past B τ T i = ⋃ v : ℚ, (E ∩ {ω | ((T ω : ℝ≥0) : WithTop ℝ≥0) ≤ ((Real.toNNReal v : ℝ≥0) : WithTop ℝ≥0)}) ∩
      past B τ (fun _ => Real.toNNReal v) i := by
    ext ω
    simp only [past, mem_ofPred_eq, mem_iUnion, mem_inter_iff, WithTop.coe_le_coe]
    constructor
    · rintro ⟨h0, h1, h2⟩
      obtain ⟨v, -, h6, h7⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 h2
      exact ⟨v, ⟨h0, h6.le⟩, h1, h7⟩
    · rintro ⟨v, ⟨h0, h1⟩, h2, h3⟩
      exact ⟨h0, h2, lt_of_le_of_lt h1 h3⟩
  rw [e]
  refine @MeasurableSet.iUnion _ _ (𝒢 i) _ _ fun v => ?_
  exact ((hT.measurableSet E).1 hE).2 (Real.toNNReal v) i

theorem stp_st {T : Ω → ℝ≥0} (hT : N29_4Fin.ST (labF h) T) : Stp 𝒢 B τ T := fun i => by
  have := lab_st h hT (E := univ) (@MeasurableSet.univ _ hT.measurableSpace) i
  rwa [univ_inter] at this

end

/-! ### The first observed time after `S` -/

/-- Among the first `n` observed times, the `i`-th is the first one after `S`. -/
def sel (B : ℕ → Set Ω) (τ : ℕ → Ω → ℝ≥0) (S : Ω → ℝ≥0) (n i : ℕ) : Set Ω :=
  past B τ S i \ ⋃ j ∈ Finset.range n, (past B τ S j ∩ {ω | τ j ω < τ i ω})

section
variable (h : Lab P 𝒢 B τ X) {S : Ω → ℝ≥0}
include h

theorem Lab.nest_past (hS : Stp 𝒢 B τ S) {A : Set Ω} {i j : ℕ} (hA : MeasurableSet[𝒢 j] (A ∩ past B τ S j)) :
    MeasurableSet[𝒢 i] (A ∩ (past B τ S j ∩ {ω | τ j ω < τ i ω}) ∩ past B τ S i) := by
  have e : A ∩ (past B τ S j ∩ {ω | τ j ω < τ i ω}) ∩ past B τ S i =
      ((A ∩ past B τ S j) ∩ B j ∩ (B i ∩ {ω | τ j ω < τ i ω})) ∩ past B τ S i := by
    ext ω; simp only [past, mem_inter_iff, mem_ofPred_eq]; tauto
  rw [e]
  exact @MeasurableSet.inter _ (𝒢 i) _ _ (h.nest j i _ hA) (hS i)

theorem Lab.sel_meas (hS : Stp 𝒢 B τ S) (n i : ℕ) : MeasurableSet[𝒢 i] (sel B τ S n i) := by
  have e : sel B τ S n i = past B τ S i \ ⋃ j ∈ Finset.range n, (univ ∩ (past B τ S j ∩ {ω | τ j ω < τ i ω}) ∩ past B τ S i) := by
    ext ω
    simp only [sel, Set.mem_sdiff, mem_iUnion, mem_inter_iff, mem_univ, true_and, not_exists]
    refine and_congr_right fun h1 => ?_
    exact forall_congr' fun j => forall_congr' fun _ => by tauto
  rw [e]
  refine @MeasurableSet.diff _ (𝒢 i) _ _ (hS i) ?_
  refine @Finset.measurableSet_biUnion _ _ (𝒢 i) _ _ fun j _ => h.nest_past hS ?_
  rw [univ_inter]; exact hS j

theorem Lab.sel_unique {n i j : ℕ} (hi : i < n) (hj : j < n) {ω : Ω} (h1 : ω ∈ sel B τ S n i) (h2 : ω ∈ sel B τ S n j) : i = j := by
  have key : ∀ {a b : ℕ}, a < n → ω ∈ sel B τ S n a → ω ∈ sel B τ S n b → ¬ τ a ω < τ b ω := by
    intro a b ha h1 h2 hab
    exact h2.2 (mem_iUnion₂.2 ⟨a, Finset.mem_range.2 ha, h1.1, hab⟩)
  exact h.inj ω i j h1.1.1 h2.1.1 (le_antisymm (not_lt.1 (key hj h2 h1)) (not_lt.1 (key hi h1 h2)))

/-- For large `n` the first observed time after `S` exists and is close to `S`. -/
theorem Lab.sel_ev (S : Ω → ℝ≥0) (ω : Ω) {v : ℝ≥0} (hv : S ω < v) : ∀ᶠ n in atTop, ∃ i < n, ω ∈ sel B τ S n i ∧ τ i ω < v := by
  classical
  obtain ⟨k, h1, h2, h3⟩ := h.dense ω (S ω) v hv
  filter_upwards [eventually_gt_atTop k] with n hn
  have hne : ((Finset.range n).filter fun i => ω ∈ past B τ S i).Nonempty :=
    ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, h1, h2⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ (fun i => τ i ω) hne
  obtain ⟨h4, h5⟩ := Finset.mem_filter.1 hi
  refine ⟨i, Finset.mem_range.1 h4, ⟨h5, fun hc => ?_⟩, (hmin k (Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, h1, h2⟩)).trans_lt h3⟩
  simp only [mem_iUnion] at hc
  obtain ⟨j, hj, h6, h7⟩ := hc
  exact absurd h7 (not_lt.2 (hmin j (Finset.mem_filter.2 ⟨hj, h6⟩)))

/-- The value at the first observed time after `S` tends to the right limit. -/
theorem Lab.sel_near (S : Ω → ℝ≥0) (ω : Ω) {V : Set ℝ≥0} (hV : V ∈ 𝓝[>] S ω) :
    ∀ᶠ n in atTop, ∃ i < n, ω ∈ sel B τ S n i ∧ τ i ω ∈ V := by
  obtain ⟨v, hv, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one (S ω))).1 hV
  filter_upwards [h.sel_ev S ω hv] with n ⟨i, hi, hs, hc⟩
  exact ⟨i, hi, hs, hsub ⟨hs.1.2, hc⟩⟩

theorem Lab.sum_one {E : Type*} [AddCommMonoid E] {n i : ℕ} {ω : Ω} {D : ℕ → Set Ω} (hD : ∀ j, D j ⊆ sel B τ S n j) (F : ℕ → Ω → E)
    (hi : i < n) (hω : ω ∈ sel B τ S n i) : ∑ j ∈ Finset.range n, (D j).indicator (F j) ω = (D i).indicator (F i) ω :=
  Finset.sum_eq_single i (fun j hj hne => indicator_of_notMem (fun hc =>
    hne (h.sel_unique (Finset.mem_range.1 hj) hi (hD j hc) hω)) _) fun hc => absurd (Finset.mem_range.2 hi) hc

/-- **Identities pass to every time `S`.** -/
theorem Lab.pass [IsFiniteMeasure P] (hS : Stp 𝒢 B τ S) {E : Set Ω} (hE : Seen 𝒢 B τ S E) {A : Ω → ℝ≥0 → Prop}
    (hA : ∀ i, MeasurableSet[𝒢 i] (B i ∩ {ω | A ω (τ i ω)})) {Y : Ω → ℂ} {R : Ω → ℝ≥0 → ℂ} {K : ℝ}
    (hYm : AEStronglyMeasurable Y P) (hYb : ∀ ω, ‖Y ω‖ ≤ K)
    (hRm : ∀ i, AEStronglyMeasurable (fun ω => R ω (τ i ω)) (P.restrict (B i ∩ {ω | A ω (τ i ω)})))
    (hRb : ∀ ω s, A ω s → ‖R ω s‖ ≤ K) (hAc : ∀ ω ∈ E, ∀ᶠ s in 𝓝[>] S ω, A ω s)
    (hRc : ∀ ω ∈ E, Tendsto (R ω) (𝓝[>] S ω) (𝓝 (R ω (S ω))))
    (hid : ∀ i D, MeasurableSet[𝒢 i] D → D ⊆ B i ∩ {ω | A ω (τ i ω)} → ∫ ω in D, Y ω ∂P = ∫ ω in D, R ω (τ i ω) ∂P) :
    ∫ ω in E, Y ω ∂P = ∫ ω in E, R ω (S ω) ∂P := by
  classical
  have hEm : MeasurableSet E := h.meas hE
  set D : ℕ → ℕ → Set Ω := fun n i => (E ∩ past B τ S i) ∩ sel B τ S n i ∩ (B i ∩ {ω | A ω (τ i ω)}) with hD
  have hDm : ∀ n i, MeasurableSet[𝒢 i] (D n i) := fun n i =>
    @MeasurableSet.inter _ (𝒢 i) _ _ (@MeasurableSet.inter _ (𝒢 i) _ _ (hE i) (h.sel_meas hS n i)) (hA i)
  have hDg : ∀ n i, D n i ⊆ B i ∩ {ω | A ω (τ i ω)} := fun n i => inter_subset_right
  have hDs : ∀ n i, D n i ⊆ sel B τ S n i := fun n i => inter_subset_left.trans inter_subset_right
  have hDm' : ∀ n i, MeasurableSet (D n i) := fun n i => h.le i _ (hDm n i)
  set f : ℕ → Ω → ℂ := fun n ω => ∑ i ∈ Finset.range n, (D n i).indicator Y ω with hf
  set g : ℕ → Ω → ℂ := fun n ω => ∑ i ∈ Finset.range n, (D n i).indicator (fun ω => R ω (τ i ω)) ω with hg
  have hYi : Integrable Y P := Integrable.of_bound hYm K (ae_of_all _ hYb)
  have hRi : ∀ n i, Integrable ((D n i).indicator fun ω => R ω (τ i ω)) P := fun n i => by
    rw [integrable_indicator_iff (hDm' n i)]
    refine Integrable.of_bound ((hRm i).mono_measure (Measure.restrict_mono (hDg n i) le_rfl)) K ?_
    exact (ae_restrict_iff' (hDm' n i)).2 (ae_of_all _ fun ω hω => hRb _ _ (hDg n i hω).2)
  have heq : ∀ n, ∫ ω, f n ω ∂P = ∫ ω, g n ω ∂P := fun n => by
    simp only [hf, hg]
    rw [integral_finsetSum _ fun i _ => hYi.indicator (hDm' n i), integral_finsetSum _ fun i _ => hRi n i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator (hDm' n i), integral_indicator (hDm' n i)]
    exact hid i _ (hDm n i) (hDg n i)
  have hK : ∀ ω : Ω, 0 ≤ K := fun ω => (norm_nonneg _).trans (hYb ω)
  have hbd : ∀ n ω (F : ℕ → Ω → ℂ), (∀ i, ω ∈ D n i → ‖F i ω‖ ≤ K) →
      ‖∑ i ∈ Finset.range n, (D n i).indicator (F i) ω‖ ≤ K := fun n ω F hF => by
    by_cases hn : ∃ i < n, ω ∈ sel B τ S n i
    · obtain ⟨i, hi, hω⟩ := hn
      rw [h.sum_one (hDs n) F hi hω]
      by_cases hd : ω ∈ D n i
      · rw [indicator_of_mem hd]; exact hF i hd
      · rw [indicator_of_notMem hd, norm_zero]; exact hK ω
    · push Not at hn
      rw [Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun hc => hn i (Finset.mem_range.1 hi) (hDs n i hc)) _, norm_zero]
      exact hK ω
  have hlim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (E.indicator Y ω)) ∧
      Tendsto (fun n => g n ω) atTop (𝓝 (E.indicator (fun ω => R ω (S ω)) ω)) := fun ω => by
    by_cases hω : ω ∈ E
    swap
    · have h1 : ∀ n i, ω ∉ D n i := fun n i hc => hω hc.1.1.1
      rw [indicator_of_notMem hω, indicator_of_notMem hω]
      exact ⟨tendsto_const_nhds.congr fun n => (Finset.sum_eq_zero fun i _ => indicator_of_notMem (h1 n i) _).symm,
        tendsto_const_nhds.congr fun n => (Finset.sum_eq_zero fun i _ => indicator_of_notMem (h1 n i) _).symm⟩
    rw [indicator_of_mem hω, indicator_of_mem hω]
    have hin : ∀ {n i}, ω ∈ sel B τ S n i → A ω (τ i ω) → ω ∈ D n i := fun hs ha => ⟨⟨⟨hω, hs.1⟩, hs⟩, hs.1.1, ha⟩
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h.sel_near S ω (hAc ω hω)] with n ⟨i, hi, hs, ha⟩
      simp only [hf]
      rw [h.sum_one (hDs n) (fun _ => Y) hi hs, indicator_of_mem (hin hs ha)]
    · refine tendsto_def.2 fun V hV => ?_
      filter_upwards [h.sel_near S ω ((hAc ω hω).and ((hRc ω hω).eventually hV))] with n ⟨i, hi, hs, ha, hV'⟩
      rw [mem_preimage]; simp only [hg]
      rw [h.sum_one (hDs n) (fun i ω => R ω (τ i ω)) hi hs, indicator_of_mem (hin hs ha)]
      exact hV'
  have L1 := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => K)
    (fun n => (integrable_finsetSum _ fun i _ => hYi.indicator (hDm' n i)).aestronglyMeasurable)
    (integrable_const K) (fun n => ae_of_all _ fun ω => hbd n ω (fun _ => Y) fun _ _ => hYb ω) (ae_of_all _ fun ω => (hlim ω).1)
  have L2 := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => K)
    (fun n => (integrable_finsetSum _ fun i _ => hRi n i).aestronglyMeasurable)
    (integrable_const K) (fun n => ae_of_all _ fun ω => hbd n ω (fun i ω => R ω (τ i ω)) fun i hi => hRb _ _ (hDg n i hi).2)
    (ae_of_all _ fun ω => (hlim ω).2)
  have := tendsto_nhds_unique (L1.congr heq) L2
  rwa [integral_indicator hEm, integral_indicator hEm] at this

end

end IGBlueprint.Lib.N44_2Fin
