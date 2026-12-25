import QuantumZipper.Proofs.ItoLite.OptionalStopping

/-! # S07H, file F: limits of martingales, and the exit times used for the localization (general lemmas) -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MoT.S07H

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

/-- A bounded almost sure limit of martingales is a martingale. -/
theorem martingale_lim [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} {Z : ℕ → ℝ≥0 → Ω → ℝ} {K : ℝ}
    (ha : ∀ t, StronglyMeasurable[𝓕 t] (Y t)) (hZ : ∀ n, Martingale (Z n) 𝓕 P) (hb : ∀ n t, ∀ᵐ ω ∂P, |Z n t ω| ≤ K)
    (hl : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => Z n t ω) atTop (𝓝 (Y t ω))) : Martingale Y 𝓕 P := by
  have hm (n : ℕ) (t : ℝ≥0) : AEStronglyMeasurable (Z n t) P := ((hZ n).stronglyMeasurable t).mono (𝓕.le t) |>.aestronglyMeasurable
  have hYb (t : ℝ≥0) : ∀ᵐ ω ∂P, ‖Y t ω‖ ≤ K := by
    filter_upwards [hl t, ae_all_iff.2 fun n => hb n t] with ω h1 h2
    exact le_of_tendsto h1.norm (Eventually.of_forall h2)
  have hi (t : ℝ≥0) : Integrable (Y t) P :=
    Integrable.of_bound ((ha t).mono (𝓕.le t)).aestronglyMeasurable K (hYb t)
  refine QuantumZipper.ItoLite.martingale_of_setIntegral_eq_nnreal ha hi fun s t hst A hA => ?_
  have h (t : ℝ≥0) : Tendsto (fun n => ∫ ω in A, Z n t ω ∂P) atTop (𝓝 (∫ ω in A, Y t ω ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => (hm n t).restrict) (integrable_const K)
      (fun n => ae_restrict_of_ae (hb n t)) (ae_restrict_of_ae (hl t))
  refine tendsto_nhds_unique (h s) ((h t).congr fun n => ?_)
  exact ((hZ n).setIntegral_eq hst hA).symm

/-- A martingale may be changed on null sets, if it stays adapted. -/
theorem martingale_congr {Y Z : ℝ≥0 → Ω → ℝ} (ha : ∀ t, StronglyMeasurable[𝓕 t] (Y t)) (hZ : Martingale Z 𝓕 P)
    (h : ∀ t, Y t =ᵐ[P] Z t) : Martingale Y 𝓕 P :=
  ⟨ha, fun s t hst => ((condExp_congr_ae (h t)).trans (hZ.2 s t hst)).trans (h s).symm⟩

/-- If all stopped processes `Y_{t ∧ L}` are martingales, `L` deterministic, then so is `Y`. -/
theorem martingale_of_stop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Y : ℝ≥0 → Ω → E}
    (h : ∀ L : ℝ≥0, Martingale (fun t => Y (min t L)) 𝓕 P) : Martingale Y 𝓕 P := by
  refine ⟨fun t => ?_, fun s t hst => ?_⟩
  · simpa using (h t).stronglyMeasurable t
  · simpa [min_eq_left hst] using (h t).2 s t hst

/-- The first time at which the process `J` is `≥ n + 1`, at most `L`. -/
def ex (J : ℝ≥0 → Ω → ℝ) (L : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 := hittingBtwn J (Ici ((n : ℝ) + 1)) 0 L ω

variable {J : ℝ≥0 → Ω → ℝ} {L : ℝ≥0}

theorem ex_stop (hJ : ∀ t, Measurable[𝓕 t] (J t)) (hc : ∀ ω, Continuous (J · ω)) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω => (ex J L n ω : WithTop ℝ≥0) :=
  QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hJ hc isClosed_Ici L

theorem ex_le (n : ℕ) (ω : Ω) : ex J L n ω ≤ L := hittingBtwn_le ω

theorem le_of_le_ex (hc : ∀ ω, Continuous (J · ω)) (h0 : ∀ ω, J 0 ω = 0) {n : ℕ} {ω : Ω} {t : ℝ≥0} (ht : t ≤ ex J L n ω) :
    J t ω ≤ n + 1 := by
  have h1 : ∀ s < ex J L n ω, J s ω ≤ n + 1 := fun s hs => (not_le.1 (notMem_of_lt_hittingBtwn hs zero_le)).le
  rcases eq_or_ne t 0 with rfl | hne
  · rw [h0]; positivity
  rcases ht.lt_or_eq with h | h
  · exact h1 t h
  · have hcl : t ∈ closure (Iio t) := by
      rw [closure_Iio' ⟨0, pos_iff_ne_zero.2 hne⟩]; exact mem_Iic.2 le_rfl
    exact closure_minimal (fun s hs => h1 s (h ▸ hs)) (isClosed_le (hc ω) continuous_const) hcl

theorem ex_eventually (hc : ∀ ω, Continuous (J · ω)) (ω : Ω) : ∀ᶠ n in atTop, ex J L n ω = L := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := L)).bddAbove_image (hc ω).continuousOn
  obtain ⟨N, hN⟩ := exists_nat_ge M
  filter_upwards [eventually_ge_atTop N] with n hn
  have hno : ¬ ∃ j ∈ Icc 0 L, J j ω ∈ Ici ((n : ℝ) + 1) := by
    rintro ⟨j, hj, h⟩
    have h1 : J j ω ≤ M := hM ⟨j, hj, rfl⟩
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : (n : ℝ) + 1 ≤ J j ω := h
    linarith
  simp only [ex, hittingBtwn, hno, ite_false]

end MoT.S07H
