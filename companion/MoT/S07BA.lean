import QuantumZipper.Proofs.ItoLite.OptionalStopping
import Mathlib

/-!
# Optional sampling for a bounded complex martingale with almost surely continuous paths

`W` is a martingale, bounded by `1`, whose paths are almost surely continuous and converge to `W∞` at time `∞`. For every stopping time `σ`
(the value `⊤` is allowed) `E[W∞ | 𝓕_σ] = W_σ`, with `W_⊤ = W∞`. The filtration need not be complete.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.S07B

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}

/-- The value of `W` at `σ`, with the value `W∞` where `σ = ⊤`. -/
noncomputable def valAt (W : ℝ≥0 → Ω → ℂ) (Winf : Ω → ℂ) (σ : Ω → WithTop ℝ≥0) : Ω → ℂ :=
  open Classical in fun ω => if σ ω = ⊤ then Winf ω else W (σ ω).untopA ω

/-- An event of `𝓕_q`, cut with `{q ≤ σ}`, belongs to `𝓕_σ`. -/
theorem measurableSet_inter_const_le {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) {q : ℝ≥0} {D : Set Ω} (hD : MeasurableSet[𝓕 q] D) :
    MeasurableSet[hσ.measurableSpace] (D ∩ {ω | (q : WithTop ℝ≥0) ≤ σ ω}) := by
  have h1 : MeasurableSet[(isStoppingTime_const 𝓕 q).measurableSpace] D := by
    rwa [IsStoppingTime.measurableSpace_const]
  exact ((IsStoppingTime.measurableSet_min_iff (isStoppingTime_const 𝓕 q) hσ _).1
    (IsStoppingTime.measurableSet_inter_le (isStoppingTime_const 𝓕 q) hσ D h1)).2

/-- The dyadic time below `σ ∧ k`. -/
noncomputable def lowIdx (σ : Ω → WithTop ℝ≥0) (k : ℕ) (ω : Ω) : ℕ := ⌊(min (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0)).untopA * 2 ^ k⌋₊

theorem coe_untopA_min (s : WithTop ℝ≥0) (k : ℝ≥0) : (((min s k).untopA : ℝ≥0) : WithTop ℝ≥0) = min s k := by
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_of_lt (lt_of_le_of_lt (min_le_right s k) (WithTop.coe_lt_top k)))
  rw [← hu]; rfl

theorem low_le (σ : Ω → WithTop ℝ≥0) (k : ℕ) (ω : Ω) : (((lowIdx σ k ω : ℝ≥0) / 2 ^ k : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω := by
  refine le_trans ?_ (min_le_left (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0))
  rw [← coe_untopA_min]
  exact WithTop.coe_le_coe.2 (QuantumZipper.ItoLite.floor_div_le k _)

theorem measurable_lowIdx {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (k : ℕ) :
    Measurable[hσ.measurableSpace] (lowIdx σ k) := by
  let _ := hσ.measurableSpace
  have h1 : Measurable σ := hσ.measurable
  have h2 : Measurable fun ω => (min (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0)).untopA :=
    WithTop.measurable_untopA.comp (h1.min measurable_const)
  exact Nat.measurable_floor.comp (h2.mul_const _)

theorem measurable_low {W : ℝ≥0 → Ω → ℂ} (hW : ∀ t, StronglyMeasurable[𝓕 t] (W t)) {σ : Ω → WithTop ℝ≥0}
    (hσ : IsStoppingTime 𝓕 σ) (k : ℕ) :
    Measurable[hσ.measurableSpace] fun ω => W ((lowIdx σ k ω : ℝ≥0) / 2 ^ k) ω := by
  intro B hB
  have : (fun ω => W ((lowIdx σ k ω : ℝ≥0) / 2 ^ k) ω) ⁻¹' B =
      ⋃ j : ℕ, (lowIdx σ k ⁻¹' {j}) ∩ ((W ((j : ℝ≥0) / 2 ^ k) ⁻¹' B) ∩ {ω | (((j : ℝ≥0) / 2 ^ k : ℝ≥0) : WithTop ℝ≥0) ≤ σ ω}) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro h; exact ⟨_, rfl, h, low_le σ k ω⟩
    · rintro ⟨j, rfl, h, -⟩; exact h
  rw [this]
  refine MeasurableSet.iUnion fun j => ?_
  exact ((measurable_lowIdx hσ k) (measurableSet_singleton j)).inter
    (measurableSet_inter_const_le hσ ((hW _).measurable hB))

theorem tendsto_low {σ : Ω → WithTop ℝ≥0} {ω : Ω} (h : σ ω ≠ ⊤) :
    Tendsto (fun k => ((lowIdx σ k ω : ℝ≥0) / 2 ^ k : ℝ≥0)) atTop (𝓝 (σ ω).untopA) := by
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h
  have hs' : (σ ω).untopA = s := by rw [← hs]; rfl
  rw [hs']
  have hev : ∀ᶠ k : ℕ in atTop, ((lowIdx σ k ω : ℝ≥0) / 2 ^ k : ℝ≥0) = (⌊s * 2 ^ k⌋₊ : ℝ≥0) / 2 ^ k := by
    filter_upwards [eventually_ge_atTop ⌈s⌉₊] with k hk
    have : s ≤ (k : ℝ≥0) := (Nat.le_ceil s).trans (by exact_mod_cast hk)
    unfold lowIdx
    rw [← hs, min_eq_left (WithTop.coe_le_coe.2 this)]
    rfl
  refine Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have h2 : Tendsto (fun k : ℕ => (2 : ℝ≥0) ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (s : ℝ)) s.2).comp
    (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num))
  rw [← NNReal.tendsto_coe]
  refine this.congr fun k => ?_
  simp only [Function.comp, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
  congr 2

theorem low_top {σ : Ω → WithTop ℝ≥0} {ω : Ω} (h : σ ω = ⊤) (k : ℕ) : ((lowIdx σ k ω : ℝ≥0) / 2 ^ k : ℝ≥0) = k := by
  unfold lowIdx
  rw [h, min_eq_right le_top]
  have : ((k : ℝ≥0) : WithTop ℝ≥0).untopA = k := rfl
  rw [this, show (k : ℝ≥0) * 2 ^ k = ((k * 2 ^ k : ℕ) : ℝ≥0) by push_cast; rfl, Nat.floor_natCast]
  push_cast
  field_simp

theorem stronglyMeasurable_limUnder_nat {Ω : Type*} (m : MeasurableSpace Ω) {f : ℕ → Ω → ℂ} (hf : ∀ k, Measurable[m] (f k)) :
    StronglyMeasurable[m] fun ω => limUnder atTop fun k => f k ω :=
  StronglyMeasurable.limUnder fun k => (hf k).stronglyMeasurable

section Sampling

variable {W : ℝ≥0 → Ω → ℂ} {Winf : Ω → ℂ} {σ : Ω → WithTop ℝ≥0}

/-- `W_σ` is `𝓕_σ`-measurable up to a null set. -/
theorem aestronglyMeasurable_valAt (hW : ∀ t, StronglyMeasurable[𝓕 t] (W t)) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hinf : ∀ᵐ ω ∂P, Tendsto (W · ω) atTop (𝓝 (Winf ω))) (hσ : IsStoppingTime 𝓕 σ) :
    AEStronglyMeasurable[hσ.measurableSpace] (valAt W Winf σ) P := by
  refine ⟨fun ω => limUnder atTop fun k : ℕ => W ((lowIdx σ k ω : ℝ≥0) / 2 ^ k) ω,
    stronglyMeasurable_limUnder_nat hσ.measurableSpace fun k => measurable_low hW hσ k, ?_⟩
  filter_upwards [hc, hinf] with ω h1 h2
  refine (Tendsto.limUnder_eq ?_).symm
  unfold valAt
  split_ifs with h
  · simp only [low_top h]
    exact h2.comp tendsto_natCast_atTop_atTop
  · exact (h1.tendsto _).comp (tendsto_low h)

/-- Optional sampling at a stopping time bounded by `T`. -/
theorem setIntegral_bounded (hW : Martingale W 𝓕 P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hb : ∀ᵐ ω ∂P, ∀ t, ‖W t ω‖ ≤ 1)
    (hσ : IsStoppingTime 𝓕 σ) {T : ℝ≥0} (hT : ∀ ω, σ ω ≤ T) {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ ω in A, stoppedValue W σ ω ∂P = ∫ ω in A, W T ω ∂P := by
  open QuantumZipper.ItoLite in
  have hσn := isStoppingTime_approxST hσ hT
  have h1 : ∀ n, stoppedValue W (approxST σ T n) =ᵐ[P] P[W T | (hσn n).measurableSpace] := fun n =>
    hW.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hσn n) (approxST_le σ T n) (countable_range_approxST σ T n)
  have key : ∀ n, ∫ ω in A, stoppedValue W (approxST σ T n) ω ∂P = ∫ ω in A, W T ω ∂P := fun n => by
    rw [integral_congr_ae (ae_restrict_of_ae (h1 n))]
    exact setIntegral_condExp (hσn n).measurableSpace_le (hW.integrable T) (hσ.measurableSpace_mono (hσn n) (le_approxST hT n) A hA)
  have hlim : Tendsto (fun n => ∫ ω in A, stoppedValue W (approxST σ T n) ω ∂P) atTop (𝓝 (∫ ω in A, stoppedValue W σ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · exact ((stronglyMeasurable_condExp.mono (hσn n).measurableSpace_le).aestronglyMeasurable.congr (h1 n).symm).restrict
    · exact ae_restrict_of_ae (hb.mono fun ω h => h _)
    · exact ae_restrict_of_ae (hc.mono fun ω h => (h.tendsto _).comp (tendsto_approxST hT ω))
  simp_rw [key] at hlim
  exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm

omit [IsProbabilityMeasure P] in
theorem norm_valAt_le (hb : ∀ᵐ ω ∂P, ∀ t, ‖W t ω‖ ≤ 1) (hinf : ∀ᵐ ω ∂P, Tendsto (W · ω) atTop (𝓝 (Winf ω))) :
    ∀ᵐ ω ∂P, ‖Winf ω‖ ≤ 1 ∧ ‖valAt W Winf σ ω‖ ≤ 1 := by
  filter_upwards [hb, hinf] with ω h1 h2
  have h3 : ‖Winf ω‖ ≤ 1 := le_of_tendsto h2.norm (Eventually.of_forall h1)
  refine ⟨h3, ?_⟩
  unfold valAt
  split_ifs
  exacts [h3, h1 _]

theorem integrable_inf (hW : Martingale W 𝓕 P) (hb : ∀ᵐ ω ∂P, ∀ t, ‖W t ω‖ ≤ 1)
    (hinf : ∀ᵐ ω ∂P, Tendsto (W · ω) atTop (𝓝 (Winf ω))) : Integrable Winf P := by
  refine Integrable.of_bound ?_ 1 ((norm_valAt_le (σ := fun _ => ⊤) hb hinf).mono fun ω h => h.1)
  exact aestronglyMeasurable_of_tendsto_ae atTop (f := fun n : ℕ => W n) (fun n => (hW.integrable n).1)
    (hinf.mono fun ω h => h.comp tendsto_natCast_atTop_atTop)

/-- **Optional sampling** for a bounded martingale with almost surely continuous paths, at any stopping time, tested on `𝓕_σ`. -/
theorem setIntegral_valAt (hW : Martingale W 𝓕 P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hb : ∀ᵐ ω ∂P, ∀ t, ‖W t ω‖ ≤ 1)
    (hinf : ∀ᵐ ω ∂P, Tendsto (W · ω) atTop (𝓝 (Winf ω))) (hσ : IsStoppingTime 𝓕 σ) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ ω in A, valAt W Winf σ ω ∂P = ∫ ω in A, Winf ω ∂P := by
  have hAm : MeasurableSet A := hσ.measurableSpace_le A hA
  have hvm : AEStronglyMeasurable (valAt W Winf σ) P :=
    (aestronglyMeasurable_valAt (P := P) hW.stronglyAdapted hc hinf hσ).mono hσ.measurableSpace_le
  have hvb := norm_valAt_le (σ := σ) hb hinf
  have hvi : Integrable (valAt W Winf σ) P := Integrable.of_bound hvm 1 (hvb.mono fun ω h => h.2)
  have hii := integrable_inf hW hb hinf
  let S : ℕ → Set Ω := fun n => {ω | σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  have hSm : ∀ n, MeasurableSet (S n) := fun n => hσ.measurableSpace_le _ (hσ.measurableSet_le' _)
  have hz : ∀ n : ℕ, ∫ ω in A, (S n).indicator (fun ω => valAt W Winf σ ω - W n ω) ω ∂P = 0 := fun n => by
    rw [setIntegral_indicator (hSm n), integral_sub hvi.integrableOn (hW.integrable _).integrableOn, sub_eq_zero]
    have hmin : IsStoppingTime 𝓕 fun ω => min (σ ω) ((n : ℝ≥0) : WithTop ℝ≥0) := hσ.min_const _
    have hAn : MeasurableSet[hmin.measurableSpace] (A ∩ S n) := (hσ.measurableSet_inter_le_const_iff A (n : ℝ≥0)).1
      (hA.inter (hσ.measurableSet_le' _))
    rw [← setIntegral_bounded hW hc hb hmin (fun ω => min_le_right _ _) hAn]
    refine setIntegral_congr_fun (hAm.inter (hSm n)) fun ω hω => ?_
    have h1 : σ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := hω.2
    have h2 : σ ω ≠ ⊤ := ne_of_lt (lt_of_le_of_lt h1 (WithTop.coe_lt_top _))
    simp only [valAt, ite_eq_right h2, stoppedValue, min_eq_left h1]
  have hlim : Tendsto (fun n : ℕ => ∫ ω in A, (S n).indicator (fun ω => valAt W Winf σ ω - W n ω) ω ∂P) atTop
      (𝓝 (∫ ω in A, (valAt W Winf σ ω - Winf ω) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · exact ((hvm.sub (hW.integrable _).1).indicator (hSm n)).restrict
    · refine ae_restrict_of_ae ?_
      filter_upwards [hb, hvb] with ω h1 h2
      refine (norm_indicator_le_norm_self _ _).trans ((norm_sub_le _ _).trans ?_)
      linarith [h1 n, h2.2]
    · refine ae_restrict_of_ae ?_
      filter_upwards [hinf] with ω h1
      by_cases h : σ ω = ⊤
      · have : ∀ n, ω ∉ S n := fun n hn => by
          simp only [S, mem_ofPred_eq, h, top_le_iff] at hn
          exact WithTop.coe_ne_top hn
        simp only [indicator_of_notMem (this _), valAt, ite_eq_left h, sub_self]
        exact tendsto_const_nhds
      · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 h
        have hev : ∀ᶠ n : ℕ in atTop, valAt W Winf σ ω - W n ω = (S n).indicator (fun ω => valAt W Winf σ ω - W n ω) ω := by
          filter_upwards [eventually_ge_atTop ⌈s⌉₊] with n hn
          have : ω ∈ S n := by
            simp only [S, mem_ofPred_eq, ← hs]
            exact WithTop.coe_le_coe.2 ((Nat.le_ceil s).trans (by exact_mod_cast hn))
          rw [indicator_of_mem this]
        exact Tendsto.congr' hev (tendsto_const_nhds.sub (h1.comp tendsto_natCast_atTop_atTop))
  simp_rw [hz] at hlim
  have h0 := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [integral_sub hvi.integrableOn hii.integrableOn] at h0
  exact sub_eq_zero.1 h0.symm

end Sampling

end MoT.S07B
