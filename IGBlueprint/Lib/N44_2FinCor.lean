import IGBlueprint.Lib.N44_2FinDrv

/-!
# Node 44.2, step `EdgeStep`: the path in its capacity clock

`Law.cov`: conditional covariances at every random time. `Law.glob`: the path with its driver is the full Loewner chain of node 29.4.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N44_2Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_4Fin InteractingSLE

/-- The energy of a surviving test is right continuous. -/
theorem gr_right {a : HalfPath} (ha : a.valid) (t : ℝ≥0) (φ : HTest) :
    Tendsto (fun s => greenCov (a.exterior s) φ φ) (𝓝[>] t) (𝓝 (greenCov (a.exterior t) φ φ)) := by
  set U : ℕ → Set ℂ := fun n => a.exterior (t + 1 / ((n : ℝ≥0) + 1)) with hU
  have hanti : ∀ s r : ℝ≥0, s ≤ r → a.exterior r ⊆ a.exterior s := fun s r hsr => by
    rw [ext_eq ha, ext_eq ha]; exact ext_anti hsr
  have hmono : Monotone U := fun n m hnm => hanti _ _ (by
    gcongr)
  have hun : ⋃ n, U n = a.exterior t := by
    refine subset_antisymm (iUnion_subset fun n => hanti _ _ le_self_add) fun z hz => ?_
    have h1 := next_ev ha (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
    obtain ⟨u, hu, hu'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' (lt_add_one t)).1 h1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (NNReal.coe_lt_coe.2 hu))
    refine mem_iUnion.2 ⟨n, singleton_subset_iff.1 (hu' ⟨lt_add_of_pos_right _ (by positivity), ?_⟩)⟩
    rw [← NNReal.coe_lt_coe]; push_cast; linarith
  have h1 := LocalSets.tendsto_zeroGFFTestCov_iUnion (U := U) (fun n => isOpen_ext ha _) hmono (fun n => ext_sub ha _) φ
  rw [hun] at h1
  have hm : ∀ s r : ℝ≥0, s ≤ r → greenCov (a.exterior r) φ φ ≤ greenCov (a.exterior s) φ φ := fun s r hsr =>
    LocalSets.zeroGFFTestCov_mono (isOpen_ext ha r) (isOpen_ext ha s) (hanti s r hsr) (ext_sub ha s) φ
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds hc)).exists
    filter_upwards [Ioo_mem_nhdsGT (show t < t + 1 / ((n : ℝ≥0) + 1) from lt_add_of_pos_right _ (by positivity))] with s hs
    exact lt_of_lt_of_le hn (hm _ _ hs.2.le)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hm _ _ (le_of_lt hs)).trans_lt hc

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝒢 : ℕ → MeasurableSpace Ω} {B : ℕ → Set Ω} {τ : ℕ → Ω → ℝ≥0} {X : Ω → HalfPath}
  {q b : ℝ} {w : Word} {f : Ω → HField} {W : ℕ → Ω → ℝ} {S : Ω → ℝ≥0}

section
variable (h : Law P 𝒢 B τ X q w b f W)
include h

/-- **The conditional law at every random time.** -/
theorem Law.at [IsProbabilityMeasure P] (hS : Stp 𝒢 B τ S) (φ : HTest) : Kn P (gs hS) {ω | (X ω).survives φ (S ω)} (fun ω => f ω φ)
    (condExp (gs hS) P fun ω => f ω φ) fun ω => greenCov ((X ω).exterior (S ω)) φ φ :=
  (Kn.lim h.lab hS (h.lab.live_surv φ.hasCompactSupport.isCompact) (h.two φ) (V := fun ω t => greenCov ((X ω).exterior t) φ φ)
    (fun ω _ ht => gr_nonneg (h.lab.val ω) ht) (fun ω t _ => gr_right (h.lab.val ω) t φ) fun i => h.kn i φ).1

theorem Law.sq [IsProbabilityMeasure P] (hS : Stp 𝒢 B τ S) (φ : HTest) : ∀ᵐ ω ∂P, (X ω).survives φ (S ω) →
    condExp (gs hS) P (fun ω => f ω φ ^ 2) ω = condExp (gs hS) P (fun ω => f ω φ) ω ^ 2 + greenCov ((X ω).exterior (S ω)) φ φ :=
  ((h.at hS φ).mean (h.lab.gs_le hS) ((h.lab.live_surv φ.hasCompactSupport.isCompact).seen h.lab hS) (h.two φ)
    fun ω hω => gr_nonneg (h.lab.val ω) hω).2

/-- **The conditional covariance at every random time.** -/
theorem Law.cov [IsProbabilityMeasure P] (hS : Stp 𝒢 B τ S) (φ ψ : HTest) : ∀ᵐ ω ∂P, (X ω).survives φ (S ω) → (X ω).survives ψ (S ω) →
    condExp (gs hS) P (fun ω => f ω φ * f ω ψ) ω = condExp (gs hS) P (fun ω => f ω φ) ω * condExp (gs hS) P (fun ω => f ω ψ) ω +
      greenCov ((X ω).exterior (S ω)) φ ψ := by
  have i1 := (h.two φ).integrable one_le_two
  have i2 := (h.two ψ).integrable one_le_two
  have i3 := (h.two φ).integrable_sq
  have i4 := (h.two ψ).integrable_sq
  have i5 : Integrable (fun ω => f ω φ * f ω ψ) P := (h.two φ).integrable_mul (h.two ψ)
  have e1 : (fun ω => f ω (φ + ψ)) = (fun ω => f ω φ) + fun ω => f ω ψ := by funext ω; simp
  have e2 : (fun ω => f ω (φ + ψ) ^ 2) = ((fun ω => f ω φ ^ 2) + fun ω => f ω ψ ^ 2) + (2 : ℝ) • fun ω => f ω φ * f ω ψ := by
    funext ω; simp; ring
  have h3 := h.sq hS (φ + ψ)
  rw [e1, e2] at h3
  filter_upwards [h.sq hS φ, h.sq hS ψ, h3, condExp_add i1 i2 (gs hS), condExp_add (i3.add i4) (i5.smul (2 : ℝ)) (gs hS),
    condExp_add i3 i4 (gs hS), condExp_smul (2 : ℝ) (fun ω => f ω φ * f ω ψ) (gs hS)] with ω h4 h5 h6 h7 h8 h9 h10 hs hs'
  have h11 := h6 (N29_8Fin.surv_add hs hs')
  rw [h7, h8, Pi.add_apply, Pi.add_apply, h9, h10, Pi.add_apply, Pi.smul_apply, h4 hs, h5 hs', gr_add (h.lab.val ω), smul_eq_mul] at h11
  linarith

theorem Law.adapted (t : ℝ≥0) : Measurable[labF h.lab t] fun ω => (X ω).η t := fun C hC i => by
  have h1 := @MeasurableSet.inter _ (𝒢 i) _ _ (h.lab.path i t hC) (h.lab.const t i)
  convert h1 using 1
  ext ω
  simp only [mem_inter_iff, mem_preimage]
  refine and_congr_left fun hω => ?_
  rw [indicator_of_mem hω.1, min_eq_left (le_of_lt hω.2)]

end

/-! ### Limits of the observed coefficients -/

theorem kn_ind (h : Lab P 𝒢 B τ X) (hS : Stp 𝒢 B τ S) {n i : ℕ} (hi : i < n) {g : Ω → ℝ} (hg : Measurable[𝒢 i] ((B i).indicator g)) :
    Measurable[kn h hS n] ((sel B τ S n i).indicator g) := fun C hC => by
  have hs := h.sel_meas hS n i
  have key : MeasurableSet[𝒢 i] ((sel B τ S n i).indicator g ⁻¹' C ∩ sel B τ S n i) := by
    convert @MeasurableSet.inter _ (𝒢 i) _ _ (hg hC) hs using 1
    ext ω
    simp only [mem_inter_iff, mem_preimage]
    refine and_congr_left fun hω => ?_
    rw [indicator_of_mem hω, indicator_of_mem hω.1.1]
  refine ⟨?_, fun j hj => ?_⟩
  · have h1 : (sel B τ S n i).indicator g = (sel B τ S n i).indicator ((B i).indicator g) := by
      rw [indicator_indicator, inter_eq_left.2 fun ω hω => hω.1.1]
    rw [h1]
    exact (((hg.mono (h.le i) le_rfl).indicator (h.le i _ hs)) hC)
  · by_cases hij : j = i
    · subst hij; exact key
    · have hz : ∀ ω ∈ sel B τ S n j, (sel B τ S n i).indicator g ω = 0 := fun ω hω =>
        indicator_of_notMem (fun h2 => hij (h.sel_unique hj hi hω h2)) _
      by_cases h0 : (0 : ℝ) ∈ C
      · rw [show (sel B τ S n i).indicator g ⁻¹' C ∩ sel B τ S n j = sel B τ S n j from
          inter_eq_right.2 fun ω hω => by rw [mem_preimage, hz ω hω]; exact h0]
        exact h.sel_meas hS n j
      · rw [show (sel B τ S n i).indicator g ⁻¹' C ∩ sel B τ S n j = ∅ from
          eq_empty_of_forall_notMem fun ω hω => h0 (by rw [← hz ω hω.2]; exact hω.1)]
        exact @MeasurableSet.empty _ (𝒢 j)

theorem sum_meas {Ω : Type} [MeasurableSpace Ω] {g : ℕ → Ω → ℝ} {n : ℕ} (h : ∀ i < n, Measurable (g i)) :
    Measurable fun ω => ∑ i ∈ Finset.range n, g i ω := Finset.measurable_fun_sum _ fun i hi => h i (Finset.mem_range.1 hi)

/-- **Limits of observations just after `S` are known at `S`.** -/
theorem lim_meas (h : Lab P 𝒢 B τ X) (hS : Stp 𝒢 B τ S) {g : ℕ → Ω → ℝ} (hg : ∀ i, Measurable[𝒢 i] ((B i).indicator (g i))) :
    ∃ r : Ω → ℝ, Measurable[gs hS] r ∧ ∀ ω x, Tendsto (fun i => g i ω) (nx B τ S ω) (𝓝 x) → r ω = x := by
  set G : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, (sel B τ S n i).indicator (g i) ω with hG
  have hGm : ∀ n, Measurable[kn h hS n] (G n) := fun n =>
    @sum_meas Ω (kn h hS n) _ n fun i hi => kn_ind h hS hi (hg i)
  refine ⟨fun ω => limUnder atTop fun n => G n ω, fun C hC => ?_, fun ω x hx => Tendsto.limUnder_eq ?_⟩
  · rw [← kn_iInf h hS, MeasurableSpace.measurableSet_iInf]
    intro m
    have e : (fun ω => limUnder atTop fun n => G n ω) = fun ω => limUnder atTop fun n => G (n + m) ω := by
      funext ω
      have h1 : map (fun n => G n ω) atTop = map (fun n => G (n + m) ω) atTop := by
        conv_lhs => rw [← map_add_atTop_eq_nat m, map_map]
        rfl
      exact congrArg lim h1
    rw [e]
    exact @meas_lim Ω (kn h hS m) _ (fun n => (hGm (n + m)).mono (kn_anti h hS (Nat.le_add_left m n)) le_rfl) _ hC
  · refine (hx.comp (fst_tendsto h ω)).congr' ?_
    filter_upwards [fst_ev h (S := S) ω] with n hn
    simp only [hG, Function.comp_apply]
    rw [Finset.sum_eq_single (fst B τ S n ω), indicator_of_mem hn.2]
    · intro j hj hne
      exact indicator_of_notMem (fun h2 => hne (h.sel_unique (Finset.mem_range.1 hj) hn.1 h2 hn.2)) _
    · intro h2; exact absurd (Finset.mem_range.2 hn.1) h2

omit mΩ in
theorem nx_right (S : Ω → ℝ≥0) (ω : Ω) : Tendsto (fun i => τ i ω) (nx B τ S ω) (𝓝[>] S ω) :=
  tendsto_comap.mono_left inf_le_left

omit mΩ in
theorem nx_mem (S : Ω → ℝ≥0) (ω : Ω) : ∀ᶠ i in nx B τ S ω, ω ∈ B i := mem_inf_of_right (mem_principal_self _)

end IGBlueprint.Lib.N44_2Fin
