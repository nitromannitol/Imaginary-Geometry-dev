import IGBlueprint.Lib.PrintedR4APSide

/-!
# Stopping a bounded continuous process with equal integrals

A bounded process with continuous paths whose integrals over the events of a filtration do not
change in time has equal integrals at the stopping times of the usual augmentation.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Topology InteractingSLE InteractingSLE.StoppedPath
  QuantumZipper ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV.R4A

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {𝓖 : Filtration ℝ≥0 mΩ} {N : ℝ≥0 → Ω → ℂ}

/-- The equality of the integrals passes to the usual augmentation. -/
theorem setIntegral_usualAug_eq (hm : ∀ t, AEStronglyMeasurable (N t) μ)
    (hb : ∀ t o, ‖N t o‖ ≤ 1) (hc : ∀ᵐ o ∂μ, Continuous fun t => N t o)
    (he : ∀ s t, s ≤ t → ∀ A, MeasurableSet[𝓖 s] A → ∫ o in A, N t o ∂μ = ∫ o in A, N s o ∂μ)
    {s M : ℝ≥0} (hsM : s ≤ M) {A : Set Ω} (hA : MeasurableSet[usualAugmentation 𝓖 μ s] A) :
    ∫ o in A, N M o ∂μ = ∫ o in A, N s o ∂μ := by
  rcases hsM.eq_or_lt with rfl | hlt
  · rfl
  set u : ℕ → ℝ≥0 := fun n => min M (s + ((n : ℝ≥0) + 1)⁻¹) with hu
  have hsu : ∀ n, s < u n := fun n =>
    lt_min hlt (lt_add_of_pos_right _ (inv_pos.2 (by positivity)))
  have huM : ∀ n, u n ≤ M := fun n => min_le_left _ _
  have hut : Tendsto u atTop (𝓝 s) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      simpa only [one_div] using h
    have h1 := (tendsto_const_nhds (x := M) (f := atTop)).min
      ((tendsto_const_nhds (x := s) (f := atTop)).add h0)
    rwa [add_zero, min_eq_right hsM] at h1
  have he' : ∀ n, ∫ o in A, N M o ∂μ = ∫ o in A, N (u n) o ∂μ := by
    intro n
    rw [InteractingSLE.Ito.usualAugmentation_apply] at hA
    simp only [MeasurableSpace.measurableSet_iInf] at hA
    obtain ⟨C, hC, hAC⟩ :=
      InteractingSLE.Ito.exists_ae_eq_of_measurableSet_nullAugmented (hA (u n) (hsu n))
    rw [setIntegral_congr_set hAC, setIntegral_congr_set hAC]
    exact he (u n) M (huM n) C hC
  have hlim : Tendsto (fun n => ∫ o in A, N (u n) o ∂μ) atTop (𝓝 (∫ o in A, N s o ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hm (u n)).restrict) (integrable_const _)
      (fun n => Eventually.of_forall fun o => hb _ _) (ae_restrict_of_ae ?_)
    exact hc.mono fun o ho => (ho.tendsto s).comp hut
  exact tendsto_nhds_unique (tendsto_const_nhds.congr he') hlim

/-- At a bounded stopping time the integral is that of a later fixed time. -/
theorem setIntegral_bounded_st (hm : ∀ t, AEStronglyMeasurable (N t) μ)
    (hb : ∀ t o, ‖N t o‖ ≤ 1) (hc : ∀ᵐ o ∂μ, Continuous fun t => N t o)
    (he : ∀ s t, s ≤ t → ∀ A, MeasurableSet[𝓖 s] A → ∫ o in A, N t o ∂μ = ∫ o in A, N s o ∂μ)
    {σ : Ω → ℝ≥0} {m : ℝ≥0} (hσ : IsST (usualAugmentation 𝓖 μ) σ) (hσm : ∀ o, σ o ≤ m)
    {S : Set Ω} (hSm : MeasurableSet S)
    (hS : ∀ s, MeasurableSet[usualAugmentation 𝓖 μ s] (S ∩ {o | σ o ≤ s})) :
    AEStronglyMeasurable (fun o => N (σ o) o) μ ∧
      ∫ o in S, N (σ o) o ∂μ = ∫ o in S, N (m + 1) o ∂μ := by
  set 𝓤 := usualAugmentation 𝓖 μ with h𝓤
  have hσs : ∀ s : ℝ≥0, MeasurableSet[𝓤 s] {o | σ o ≤ s} := by
    intro s
    have h := hσ s
    have e : {o | (σ o : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = {o | σ o ≤ s} := by
      ext o
      exact WithTop.coe_le_coe
    rwa [e] at h
  set q : ℕ → Ω → ℕ := fun n o => ⌈σ o * 2 ^ n⌉₊ with hq
  set v : ℕ → ℕ → ℝ≥0 := fun n k => (k : ℝ≥0) / 2 ^ n with hv
  set K : ℕ → ℕ := fun n => ⌈m * 2 ^ n⌉₊ with hK
  have h2 : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => by positivity
  have hqK : ∀ n o, q n o ∈ Finset.range (K n + 1) := fun n o =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.ceil_mono
      (mul_le_mul_of_nonneg_right (hσm o) (h2 n).le)))
  have hqle : ∀ n k o, q n o ≤ k ↔ σ o ≤ v n k := fun n k o => by
    rw [hq, hv, Nat.ceil_le, le_div_iff₀ (h2 n)]
  set E : ℕ → ℕ → Set Ω := fun n k => {o | q n o = k} with hE
  have hEu : ∀ n k, MeasurableSet[𝓤 (v n k)] (S ∩ E n k) := by
    intro n k
    cases k with
    | zero =>
      have e : S ∩ E n 0 = S ∩ {o | σ o ≤ v n 0} := by
        congr 1
        ext o
        show q n o = 0 ↔ σ o ≤ v n 0
        rw [← hqle, Nat.le_zero]
      rw [e]
      exact hS _
    | succ k =>
      have e : S ∩ E n (k + 1) = (S ∩ {o | σ o ≤ v n (k + 1)}) ∩ {o | σ o ≤ v n k}ᶜ := by
        ext o
        show o ∈ S ∧ q n o = k + 1 ↔ (o ∈ S ∧ σ o ≤ v n (k + 1)) ∧ ¬σ o ≤ v n k
        rw [← hqle, ← hqle, and_assoc]
        exact and_congr_right fun _ => by omega
      have hmono : v n k ≤ v n (k + 1) := by
        simp only [hv]
        gcongr
        exact k.le_succ
      rw [e]
      exact (hS _).inter (𝓤.mono hmono _ (hσs _)).compl
  have hEm : ∀ n k, MeasurableSet (E n k) := by
    intro n k
    have hqm : Measurable (q n) := by
      have hσm' : Measurable σ := by
        refine measurable_of_Iic fun s => ?_
        exact 𝓤.le s _ (hσs s)
      exact Nat.measurable_ceil.comp (hσm'.mul_const _)
    exact hqm (measurableSet_singleton k)
  set σn : ℕ → Ω → ℝ≥0 := fun n o => v n (q n o) with hσn
  have hsum : ∀ n o, N (σn n o) o
      = ∑ k ∈ Finset.range (K n + 1), (E n k).indicator (N (v n k)) o := by
    intro n o
    rw [Finset.sum_eq_single_of_mem (q n o) (hqK n o)
      fun k _ hk => indicator_of_notMem (fun h => hk h.symm) _]
    rw [indicator_of_mem (show o ∈ E n (q n o) from rfl)]
  have hσnm : ∀ n, AEStronglyMeasurable (fun o => N (σn n o) o) μ := by
    intro n
    have h : AEStronglyMeasurable
        (fun o => ∑ k ∈ Finset.range (K n + 1), (E n k).indicator (N (v n k)) o) μ :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hm _).indicator (hEm n k)
    exact h.congr (Eventually.of_forall fun o => (hsum n o).symm)
  have hvm : ∀ n k, k ∈ Finset.range (K n + 1) → v n k ≤ m + 1 := by
    intro n k hk
    have h1 : (k : ℝ≥0) ≤ K n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h3 : (K n : ℝ≥0) ≤ m * 2 ^ n + 1 := (Nat.ceil_lt_add_one (zero_le (a := _))).le
    have h4 : (1 : ℝ≥0) ≤ 2 ^ n := one_le_pow₀ one_le_two
    rw [hv]
    refine (div_le_iff₀ (h2 n)).2 (h1.trans (h3.trans ?_))
    rw [add_mul, one_mul]
    exact add_le_add le_rfl h4
  have hint : ∀ n, ∫ o in S, N (σn n o) o ∂μ = ∫ o in S, N (m + 1) o ∂μ := by
    intro n
    have hbd : ∀ f : Ω → ℂ, AEStronglyMeasurable f μ → (∀ o, ‖f o‖ ≤ 1) → Integrable f μ :=
      fun f hf h => Integrable.of_bound hf 1 (Eventually.of_forall h)
    have hsplit : ∀ t : ℕ → ℝ≥0, ∫ o in S, (∑ k ∈ Finset.range (K n + 1),
          (E n k).indicator (N (t k)) o) ∂μ
        = ∑ k ∈ Finset.range (K n + 1), ∫ o in S ∩ E n k, N (t k) o ∂μ := by
      intro t
      rw [integral_finsetSum _ fun k _ =>
        ((hbd _ (hm _) (hb _)).indicator (hEm n k)).restrict]
      exact Finset.sum_congr rfl fun k _ => setIntegral_indicator (hEm n k)
    have hM : ∀ o, N (m + 1) o
        = ∑ k ∈ Finset.range (K n + 1), (E n k).indicator (N (m + 1)) o := by
      intro o
      rw [Finset.sum_eq_single_of_mem (q n o) (hqK n o)
        fun k _ hk => indicator_of_notMem (fun h => hk h.symm) _]
      rw [indicator_of_mem (show o ∈ E n (q n o) from rfl)]
    rw [integral_congr_ae (Eventually.of_forall fun o => hsum n o),
      integral_congr_ae (Eventually.of_forall fun o => hM o), hsplit, hsplit]
    exact Finset.sum_congr rfl fun k hk =>
      (setIntegral_usualAug_eq hm hb hc he (hvm n k hk) (hEu n k)).symm
  have hσt : ∀ o, Tendsto (fun n => σn n o) atTop (𝓝 (σ o)) := by
    intro o
    have h1 : ∀ n, σ o ≤ σn n o := fun n => (hqle n _ o).1 le_rfl
    have h3 : ∀ n, σn n o ≤ σ o + (2 ^ n : ℝ≥0)⁻¹ := by
      intro n
      have h4 : (q n o : ℝ≥0) ≤ σ o * 2 ^ n + 1 := (Nat.ceil_lt_add_one (zero_le (a := _))).le
      show (q n o : ℝ≥0) / 2 ^ n ≤ _
      refine (div_le_iff₀ (h2 n)).2 (h4.trans_eq ?_)
      rw [add_mul, inv_mul_cancel₀ (h2 n).ne']
    have h5 : Tendsto (fun n : ℕ => σ o + (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 (σ o)) := by
      have h6 : Tendsto (fun n : ℕ => (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 0) := by
        simp only [← inv_pow]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (zero_le (a := _))
          (inv_lt_one_of_one_lt₀ one_lt_two)
      simpa only [add_zero] using (tendsto_const_nhds (x := σ o) (f := atTop)).add h6
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 h1 h3
  have hae : ∀ᵐ o ∂μ, Tendsto (fun n => N (σn n o) o) atTop (𝓝 (N (σ o) o)) :=
    hc.mono fun o ho => (ho.tendsto _).comp (hσt o)
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hσnm hae, ?_⟩
  have hlim : Tendsto (fun n => ∫ o in S, N (σn n o) o ∂μ) atTop
      (𝓝 (∫ o in S, N (σ o) o ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hσnm n).restrict) (integrable_const _)
      (fun n => Eventually.of_forall fun o => hb _ _) (ae_restrict_of_ae hae)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hint n).symm)

/-- **Optional sampling** for a bounded continuous process with equal integrals. -/
theorem setIntegral_stopped_eq (hm : ∀ t, AEStronglyMeasurable (N t) μ)
    (hb : ∀ t o, ‖N t o‖ ≤ 1) (hc : ∀ᵐ o ∂μ, Continuous fun t => N t o)
    (he : ∀ s t, s ≤ t → ∀ A, MeasurableSet[𝓖 s] A → ∫ o in A, N t o ∂μ = ∫ o in A, N s o ∂μ)
    {σ τ : Ω → ℝ≥0} (hσ : IsST (usualAugmentation 𝓖 μ) σ) (hτ : IsST (usualAugmentation 𝓖 μ) τ)
    (hle : ∀ o, σ o ≤ τ o) {S : Set Ω} (hS : MeasurableSet[hσ.measurableSpace] S) :
    ∫ o in S, N (τ o) o ∂μ = ∫ o in S, N (σ o) o ∂μ := by
  set 𝓤 := usualAugmentation 𝓖 μ with h𝓤
  have hSm : MeasurableSet S := (iSup_le fun t => 𝓤.le t) _ hS.1
  have hcoe : ∀ (ρ : Ω → ℝ≥0) (s : ℝ≥0),
      {o | (ρ o : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} = {o | ρ o ≤ s} := fun ρ s => by
    ext o
    exact WithTop.coe_le_coe
  have hSs : ∀ s : ℝ≥0, MeasurableSet[𝓤 s] (S ∩ {o | σ o ≤ s}) := fun s => by
    have h := hS.2 s
    rwa [hcoe] at h
  have hσs : ∀ s : ℝ≥0, MeasurableSet[𝓤 s] {o | σ o ≤ s} := fun s => by
    have h := hσ s
    rwa [hcoe] at h
  have hτs : ∀ s : ℝ≥0, MeasurableSet[𝓤 s] {o | τ o ≤ s} := fun s => by
    have h := hτ s
    rwa [hcoe] at h
  have hσm : Measurable σ := measurable_of_Iic fun s => 𝓤.le s _ (hσs s)
  set Sm : ℕ → Set Ω := fun m => S ∩ {o | σ o ≤ m} with hSmdef
  have hSmm : ∀ m, MeasurableSet (Sm m) := fun m =>
    hSm.inter (measurableSet_le hσm measurable_const)
  have hmeas : ∀ (ρ : Ω → ℝ≥0), IsST 𝓤 ρ → ∀ m : ℕ,
      AEStronglyMeasurable (fun o => N (min (ρ o) m) o) μ ∧ True := by
    intro ρ hρ m
    have h := setIntegral_bounded_st (S := ∅) (m := (m : ℝ≥0)) hm hb hc he
      (IsST.min hρ (isStoppingTime_const 𝓤 (m : ℝ≥0))) (fun o => min_le_right _ _)
      MeasurableSet.empty (fun s => by rw [empty_inter]; exact @MeasurableSet.empty Ω (𝓤 s))
    exact ⟨h.1, trivial⟩
  have key : ∀ m : ℕ, ∫ o in Sm m, N (min (τ o) m) o ∂μ
      = ∫ o in Sm m, N (min (σ o) m) o ∂μ := by
    intro m
    have h1 : ∀ s, MeasurableSet[𝓤 s] (Sm m ∩ {o | min (σ o) m ≤ s}) := by
      intro s
      rcases le_or_gt (m : ℝ≥0) s with h | h
      · have e : Sm m ∩ {o | min (σ o) m ≤ s} = Sm m :=
          inter_eq_left.2 fun o _ => (min_le_right _ _).trans h
        rw [e]
        exact 𝓤.mono h _ (hSs m)
      · have e : Sm m ∩ {o | min (σ o) m ≤ s} = S ∩ {o | σ o ≤ s} := by
          ext o
          simp only [hSmdef, mem_inter_iff, mem_setOf_eq, min_le_iff, not_le.2 h, or_false]
          exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, hh.2.trans h.le⟩, hh.2⟩⟩
        rw [e]
        exact hSs s
    have h2 : ∀ s, MeasurableSet[𝓤 s] (Sm m ∩ {o | min (τ o) m ≤ s}) := by
      intro s
      have e : Sm m ∩ {o | min (τ o) m ≤ s}
          = (Sm m ∩ {o | min (σ o) m ≤ s}) ∩ {o | min (τ o) m ≤ s} := by
        ext o
        exact ⟨fun hh => ⟨⟨hh.1, (min_le_min (hle o) le_rfl).trans hh.2⟩, hh.2⟩,
          fun hh => ⟨hh.1.1, hh.2⟩⟩
      rw [e]
      refine (h1 s).inter ?_
      have h := (IsST.min hτ (isStoppingTime_const 𝓤 (m : ℝ≥0))) s
      rwa [hcoe (fun o => min (τ o) m)] at h
    have eσ := (setIntegral_bounded_st (m := (m : ℝ≥0)) hm hb hc he
      (IsST.min hσ (isStoppingTime_const 𝓤 (m : ℝ≥0))) (fun o => min_le_right _ _) (hSmm m)
      h1).2
    have eτ := (setIntegral_bounded_st (m := (m : ℝ≥0)) hm hb hc he
      (IsST.min hτ (isStoppingTime_const 𝓤 (m : ℝ≥0))) (fun o => min_le_right _ _) (hSmm m)
      h2).2
    rw [eσ, eτ]
  have hlim : ∀ ρ : Ω → ℝ≥0, IsST 𝓤 ρ →
      Tendsto (fun m : ℕ => ∫ o in Sm m, N (min (ρ o) m) o ∂μ) atTop
        (𝓝 (∫ o in S, N (ρ o) o ∂μ)) := by
    intro ρ hρ
    have hev : ∀ o, ∀ᶠ m : ℕ in atTop, ρ o ≤ (m : ℝ≥0) ∧ σ o ≤ (m : ℝ≥0) := fun o =>
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop (ρ o)).and
        (tendsto_natCast_atTop_atTop.eventually_ge_atTop (σ o))
    have e : ∀ m : ℕ, ∫ o in Sm m, N (min (ρ o) m) o ∂μ
        = ∫ o, (Sm m).indicator (fun o => N (min (ρ o) m) o) o ∂μ := fun m =>
      (integral_indicator (hSmm m)).symm
    simp only [e]
    rw [← integral_indicator hSm]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun m => (hmeas ρ hρ m).1.indicator (hSmm m)) (integrable_const _)
      (fun m => Eventually.of_forall fun o =>
        (norm_indicator_le_norm_self _ _).trans (hb _ _))
      (Eventually.of_forall fun o => ?_)
    refine tendsto_const_nhds.congr' ((hev o).mono fun m hmo => ?_)
    show _ = (Sm m).indicator (fun o => N (min (ρ o) m) o) o
    by_cases hoS : o ∈ S
    · rw [indicator_of_mem hoS, indicator_of_mem (show o ∈ Sm m from ⟨hoS, hmo.2⟩),
        min_eq_left hmo.1]
    · rw [indicator_of_notMem hoS, indicator_of_notMem (fun h : o ∈ Sm m => hoS h.1)]
  exact tendsto_nhds_unique (hlim τ hτ) ((hlim σ hσ).congr fun m => (key m).symm)

end IGBlueprint.PrintedIV.R4A
