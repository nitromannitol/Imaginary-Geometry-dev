import InteractingSLE.Stochastic.Martingale.OptionalSampling
import QuantumZipper.Proofs.ItoLite.OptionalStopping

/-! A continuous martingale cannot tend to minus infinity. Stop at a positive
level and apply Fatou to the distance below that level. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N1_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

theorem no_escape_under (hm : Martingale M 𝓕 P) (hc : ∀ ω, Continuous (M · ω))
    (h0 : ∀ ω, M 0 ω = 0) {B : ℝ} (hB : 0 < B) :
    ∀ᵐ ω ∂P, (∀ t, M t ω < B) → ¬ Tendsto (M · ω) atTop atBot := by
  let τ : ℕ → Ω → ℝ≥0 := fun n => hittingBtwn M (Ici B) 0 n
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => τ n ω
  have hs (n) : IsStoppingTime 𝓕 (σ n) :=
    QuantumZipper.ItoLite.isStoppingTime_hittingBtwn_of_isClosed hm.stronglyAdapted.adapted
      hc isClosed_Ici _
  have hval (n ω) : stoppedValue M (σ n) ω = M (τ n ω) ω := by
    exact congrFun (stoppedValue_const M (τ n ω)) ω
  have hle (n ω) : stoppedValue M (σ n) ω ≤ B := by
    rw [hval]
    by_contra! h
    obtain ⟨t,ht,he⟩ := intermediate_value_Ico (show (0 : ℝ≥0) ≤ τ n ω from bot_le) (hc ω).continuousOn
      (show B ∈ Ico (M 0 ω) (M (τ n ω) ω) from ⟨by rw [h0]; exact hB.le,h⟩)
    exact notMem_of_lt_hittingBtwn ht.2 ht.1 (show B ≤ M t ω from he.ge)
  have hrc (ω t) := (hc ω).continuousWithinAt (x := t) (s := Ici t)
  have hint (n : ℕ) : Integrable (stoppedValue M (σ n)) P := by
    have h := InteractingSLE.Martingale.stoppedValue_ae_eq_condExp_of_rightContinuous hm hrc
      (hs n) (isStoppingTime_const 𝓕 n) (fun ω => WithTop.coe_le_coe.mpr (hittingBtwn_le ω))
      (T := n) (fun _ => le_rfl)
    exact integrable_condExp.congr h.symm
  have hmean (n : ℕ) : ∫ ω, stoppedValue M (σ n) ω ∂P = 0 := by
    have h := InteractingSLE.setIntegral_stoppedValue_eq_of_rightContinuous hm hrc
      (isStoppingTime_const 𝓕 0) (hs n) (fun ω => WithTop.coe_le_coe.mpr bot_le)
      (T := n) (fun ω => WithTop.coe_le_coe.mpr (hittingBtwn_le ω)) MeasurableSet.univ
    rw [stoppedValue_const] at h
    simpa [h0] using h.symm
  let X := fun (n : ℕ) ω => ENNReal.ofReal (B - stoppedValue M (σ n) ω)
  have hx (n) : Measurable (X n) := by
    have h := measurable_stoppedValue (hm.stronglyAdapted.isStronglyProgressive_of_continuous hc) (hs n)
    exact (measurable_const.sub (h.mono (hs n).measurableSpace_le le_rfl)).ennreal_ofReal
  have he (n : ℕ) : ∫⁻ ω, X n ω ∂P = ENNReal.ofReal B := by
    have h := ofReal_integral_eq_lintegral_ofReal
      ((integrable_const B).sub (hint n)) (.of_forall fun ω => sub_nonneg.mpr (hle n ω))
    refine h.symm.trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const _) (hint n),hmean,integral_const]
    simp
  have hf := lintegral_liminf_le (μ := P) (u := atTop) hx
  simp only [he,liminf_const] at hf
  filter_upwards [ae_lt_top (Measurable.liminf hx) (hf.trans_lt ENNReal.ofReal_lt_top).ne] with ω hω
  intro hlow hbot
  have hτ (n : ℕ) : τ n ω = n := hittingBtwn_eq_end_iff.mpr fun ⟨t,_,ht⟩ =>
    (not_le.mpr (hlow t) ht).elim
  have ht : Tendsto (fun n : ℕ => X n ω) atTop (𝓝 ⊤) := by
    apply ENNReal.tendsto_ofReal_atTop.comp
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [(hbot.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))).eventually
      (eventually_le_atBot (B-b))] with n hn
    change M n ω ≤ B-b at hn
    rw [hval,hτ]
    linarith
  exact hω.ne ht.liminf_eq

theorem no_escape (hm : Martingale M 𝓕 P) (hc : ∀ ω, Continuous (M · ω))
    (h0 : ∀ ω, M 0 ω = 0) : ∀ᵐ ω ∂P, ¬ Tendsto (M · ω) atTop atBot := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
    no_escape_under hm hc h0 (show (0 : ℝ) < n+1 by positivity))] with ω hω
  intro h
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.eventually (eventually_le_atBot 0))
  obtain ⟨b,hb⟩ := (isCompact_Icc.image_of_continuousOn
    ((hc ω).continuousOn (s := Icc 0 T))).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt b
  apply hω n _ h
  intro t
  rcases le_total t T with ht|ht
  · have h' : M t ω ≤ b := hb ⟨t,⟨bot_le,ht⟩,rfl⟩
    linarith
  · exact (hT t ht).trans_lt (by positivity)

end IGBlueprint.Lib.N1_1
