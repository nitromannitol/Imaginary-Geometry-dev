import IGBlueprint.Lib.N1_1Patch
import IGBlueprint.Lib.N1_1QV

/-! Pathwise control of mesh errors by the oscillation of a continuous gap. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}

theorem martingale_of_small_oscillation (ha : StronglyAdapted 𝓕 M)
    (C : ℝ) (hb : ∀ t, ∀ᵐ ω ∂P, ‖M t ω‖ ≤ C)
    (X : Ω → ℝ≥0 → ℝ) (hc : ∀ᵐ ω ∂P, Continuous (X ω)) {ε : ℝ} (hε : 0 < ε)
    (hstep : ∀ u v, u ≤ v → ∃ Z : Ω → ℝ, Measurable[𝓕 v] Z ∧
      (∀ᵐ ω ∂P, ‖Z ω‖ ≤ C) ∧
      (∀ A, MeasurableSet[𝓕 u] A → (∫ ω in A, Z ω ∂P) = ∫ ω in A, M u ω ∂P) ∧
      ∀ᵐ ω ∂P, (∀ a b, u ≤ a → a ≤ b → b ≤ v → |X ω b - X ω a| ≤ ε) →
        Z ω = M v ω) :
    Martingale M 𝓕 P := by
  apply martingale_of_fine_steps ha C hb
  intro s t hst
  let d (n : ℕ) := (t - s) / ((n : ℝ≥0) + 1)
  let r (n i : ℕ) := s + i * d n
  have hr (n : ℕ) : Monotone (r n) := by
    intro i j hij
    dsimp [r]
    gcongr
  have ht (n : ℕ) : r n (n+1) = t := by
    simp only [r,d,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (show (n : ℝ≥0)+1 ≠ 0 by positivity)]
    exact add_tsub_cancel_of_le hst
  choose Z hm hn hi he using fun n i => hstep _ _ (hr n (Nat.le_succ i))
  refine ⟨r,Z,hr,fun n => by simp [r],ht,fun n i _ => ⟨hm n i,hn n i,hi n i⟩,?_⟩
  have hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0) := by
    simpa [d,div_eq_mul_inv] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((t - s : ℝ≥0) : ℝ)
  filter_upwards [hc,ae_all_iff.mpr fun n => ae_all_iff.mpr (he n)] with ω h hω
  obtain ⟨δ,hδ,hsmall⟩ := small_steps (T := t) h.continuousOn hε
  filter_upwards [hd.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hδ))] with n hn'
  intro i hi'
  apply hω n i
  intro a b hu hab hv
  apply hsmall a b hab (hv.trans ((hr n hi').trans (ht n).le))
  have hr' : r n (i+1) = r n i + d n := by simp [r,add_mul,add_assoc]
  apply (tsub_le_iff_right.mpr (show b ≤ d n + a from
    hv.trans (hr'.le.trans (by rw [add_comm]; gcongr))))
    |>.trans
  exact NNReal.coe_le_coe.mp hn'.le

end IGBlueprint.Lib.N1_1.GapCutoff
