import IGBlueprint.Lib.N1_1Sample

/-! Transfer the first moment and the compensated second moment from the
logarithmic martingales. A single fixed prefix contributes a constant linear
cross term. The original physical bounds suffice to justify optional sampling. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace IGBlueprint.Lib.N1_1.GapCutoff

variable {Ω Λ : Type*} {mΛ : MeasurableSpace Λ} {P : Measure Λ} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΛ} {Y L B : ℝ≥0 → Λ → ℝ}

theorem transfer_centered (hc : ∀ a, Continuous (L · a)) (h0 : ∀ a, L 0 a = 0)
    (hc' : ∀ a, Continuous (B · a)) (h0' : ∀ a, B 0 a = 0)
    (hy : ∀ a, Continuous (Y · a))
    (hm : ∀ k : ℝ≥0, Martingale (fun t a => L (min t (exitT Y k a)) a) 𝓕 P ∧
      Martingale (fun t a => B (min t (exitT Y k a)) a) 𝓕 P)
    {τ : Λ → ℝ≥0} (hτ : IsStoppingTime 𝓕 (fun a => (τ a : WithTop ℝ≥0)))
    (Z : Λ → Ω) (M Q : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (H : Ω → ℝ≥0)
    (T : ℝ≥0 → Λ → ℝ≥0) (d C R : ℝ)
    (hh : ∀ᵐ a ∂P, (∀ t, ‖M t (Z a)‖ ≤ C ∧ ‖Q t (Z a)‖ ≤ R) ∧
      M u (Z a) = d ∧ M (H (Z a)) (Z a) = M (T (τ a) a) (Z a) ∧
      Q (H (Z a)) (Z a) = Q (T (τ a) a) (Z a) ∧
      ∀ t ≤ τ a, M (T t a) (Z a) = M u (Z a) + L t a ∧
        Q (T t a) (Z a) = Q u (Z a) + B t a + 2 * M u (Z a) * L t a) :
    (∫ a, M (H (Z a)) (Z a) - M u (Z a) ∂P) = 0 ∧
    (∫ a, Q (H (Z a)) (Z a) - Q u (Z a) ∂P) = 0 := by
  have hb : ∀ᵐ a ∂P, ∀ t ≤ τ a, ‖L t a‖ ≤ C + C ∧
      ‖B t a‖ ≤ R + R + ‖2 * d‖ * (C + C) := by
    filter_upwards [hh] with a ha
    obtain ⟨hb,hd,-,-,he⟩ := ha
    intro t ht
    obtain ⟨hL,hB⟩ := he t ht
    have hl : ‖L t a‖ ≤ C + C := by
      rw [show L t a = M (T t a) (Z a) - M u (Z a) by rw [hL]; ring]
      exact (norm_sub_le ..).trans (add_le_add (hb _).1 (hb _).1)
    refine ⟨hl,?_⟩
    rw [show B t a = (Q (T t a) (Z a) - Q u (Z a)) - 2 * d * L t a by rw [hB,hd]; ring]
    refine (norm_sub_le ..).trans (add_le_add
      ((norm_sub_le ..).trans (add_le_add (hb _).2 (hb _).2)) ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
  obtain ⟨hi,hL⟩ := centered_at_stop hc h0 hy (fun k => (hm k).1) hτ
    (C := C+C) (hb.mono fun _ h t ht => (h t ht).1)
  obtain ⟨hi',hB⟩ := centered_at_stop hc' h0' hy (fun k => (hm k).2) hτ
    (C := R+R+‖2*d‖*(C+C)) (hb.mono fun _ h t ht => (h t ht).2)
  constructor
  · refine Eq.trans (integral_congr_ae ?_) hL
    filter_upwards [hh] with a ha
    obtain ⟨-, -, h, -, he⟩ := ha
    rw [h,(he (τ a) le_rfl).1]
    ring
  · have hz : (∫ a, B (τ a) a + 2 * d * L (τ a) a ∂P) = 0 := by
      rw [integral_add hi' (hi.const_mul _),integral_const_mul,hB,hL,mul_zero,add_zero]
    refine Eq.trans (integral_congr_ae ?_) hz
    filter_upwards [hh] with a ha
    obtain ⟨-, hd, -, h, he⟩ := ha
    rw [h,(he (τ a) le_rfl).2,hd]
    ring

end IGBlueprint.Lib.N1_1.GapCutoff
