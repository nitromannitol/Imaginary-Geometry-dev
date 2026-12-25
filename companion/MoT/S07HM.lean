import MoT.S07HJ
import MoT.S07HK
import MoT.S07HL
import MoT.S07B

/-! # S07H, file M: the tested mean of a driver is a martingale with the right bracket; the exponential martingale -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S07H

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {γ r ρ : ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {u₀ v₀ : Ω → ℝ}
  {c : ℝ → Ω → ℝ} {φ : Test dWin}

theorem isFinite_of_const [IsProbabilityMeasure P] (κ : ℝ) : Martingale (fun (_ : ℝ≥0) (_ : Ω) => κ) 𝓕 P :=
  martingale_const 𝓕 P κ

namespace Drive

variable (H : Drive γ r 𝓕 P B u₀ v₀ c)
include H

theorem mart_tM [IsProbabilityMeasure P] (hγ : γ ≠ 0) (h0 : 0 < ρ) (h1 : ρ < 1) (L : ℝ≥0) :
    Martingale (fun t ω => tM γ r ρ φ (uu γ r B u₀ c ω) (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0)) 𝓕 P := by
  have hY := fun z => H.mart_one hγ h1 (norm_pr_le h0 z) L
  refine martingale_integral φ.continuous.measurable (S03F1.integrable_test φ) hY (fun t => ?_) (K := Km γ r ρ L) fun z t ω => ?_
  · exact @measurable_joint Ω (𝓕 t) ℂ _ _ _ _ _ _ (fun ω => cont_mmR γ r (H.contU ω) h0 h1 _ _)
      fun z => ((hY z).stronglyMeasurable t).measurable
  · exact abs_mmR_le (H.contU ω) h1 (norm_pr_le h0 z) _ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (min_le_right _ _))

theorem mart_sq [IsProbabilityMeasure P] (hγ : γ ≠ 0) (h0 : 0 < ρ) (h1 : ρ < 1) (L : ℝ≥0) :
    Martingale (fun t ω => tM γ r ρ φ (uu γ r B u₀ c ω) (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0) ^ 2 +
      tC ρ φ (uu γ r B u₀ c ω) (min t L : ℝ≥0)) 𝓕 P := by
  have hY := fun p : ℂ × ℂ => H.mart_two hγ h1 (norm_pr_le h0 p.1) (norm_pr_le h0 p.2) L
  have hi := (S03F1.integrable_test φ).mul_prod (S03F1.integrable_test φ)
  have hm : Measurable fun p : ℂ × ℂ => φ p.1 * φ p.2 :=
    (φ.continuous.measurable.comp measurable_fst).mul (φ.continuous.measurable.comp measurable_snd)
  have hc (t : ℝ≥0) (ω : Ω) := cont_mmR γ r (H.contU ω) h0 h1 (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0)
  have hb (t : ℝ≥0) (ω : Ω) (z : ℂ) := abs_mmR_le (H.contU ω) h1 (γ := γ) (r := r) (norm_pr_le h0 z) (bet v₀ c (min t L : ℝ≥0) ω)
    (NNReal.coe_nonneg (min t L)) (NNReal.coe_le_coe.2 (min_le_right t L))
  have h := martingale_integral hm hi hY (fun t => @measurable_joint Ω (𝓕 t) (ℂ × ℂ) _ _ _ _ _ _
      (fun ω => (((hc t ω).comp continuous_fst).mul ((hc t ω).comp continuous_snd)).add (cont_nnR (H.contU ω) h0 h1 _))
      fun p => ((hY p).stronglyMeasurable t).measurable) (K := Km γ r ρ L * Km γ r ρ L + Kn ρ L) fun p t ω => by
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_nnR_le (H.contU ω) h1 (norm_pr_le h0 _) (norm_pr_le h0 _) (NNReal.coe_nonneg _)
      (NNReal.coe_le_coe.2 (min_le_right _ _))))
    rw [abs_mul]
    exact mul_le_mul (hb t ω _) (hb t ω _) (abs_nonneg _) ((abs_nonneg _).trans (hb t ω p.1))
  convert h using 3 with t ω
  have hu := H.contU ω
  have ht : (0 : ℝ) ≤ (min t L : ℝ≥0) := NNReal.coe_nonneg _
  have i1 := int_mm (φ := φ) γ r hu h0 h1 (bet v₀ c (min t L : ℝ≥0) ω) ht
  have e := integral_add (i1.mul_prod i1) (int_nn (φ := φ) hu h0 h1 ht)
  rw [integral_prod_mul (fun z => φ z * mmR γ r (uu γ r B u₀ c ω) (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0) (pr ρ z))
    (fun z => φ z * mmR γ r (uu γ r B u₀ c ω) (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0) (pr ρ z))] at e
  rw [sq, tM, tC, ← e]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)

/-- **The three martingales**, with the constants `κ` of the mean and `V₀` of the kernel. -/
theorem mart_all [IsProbabilityMeasure P] (hγ : γ ≠ 0) (h0 : 0 < ρ) (h1 : ρ < 1) (hs : ∀ z, φ z ≠ 0 → ‖z‖ ≤ ρ) (hφ : ∫ z, φ z = 0)
    (κ : ℝ) {M C : ℝ≥0 → Ω → ℝ} (hM : ∀ t ω, M t ω = tM γ r ρ φ (uu γ r B u₀ c ω) (bet v₀ c t ω) t + κ)
    (hC : ∀ t ω, C t ω = tC ρ φ (uu γ r B u₀ c ω) t + S03F1.pair S03F1.kerC φ φ) :
    (∀ ω, Continuous (M · ω)) ∧ (∀ ω, Continuous (C · ω)) ∧ (∀ s ω, 0 ≤ C s ω) ∧ Martingale M 𝓕 P ∧
      Martingale (fun s ω => M s ω ^ 2 + C s ω) 𝓕 P ∧ Martingale (fun s ω => charGaussian (M s ω) (C s ω)) 𝓕 P := by
  have hC0 (s : ℝ≥0) (ω : Ω) : 0 ≤ C s ω := hC s ω ▸ tC_nonneg (H.contU ω) h0 h1 hs hφ s.coe_nonneg
  have hMs (L : ℝ≥0) : Martingale (fun t => M (min t L)) 𝓕 P := by
    have e : (fun t => M (min t L)) = fun t ω => tM γ r ρ φ (uu γ r B u₀ c ω) (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0) + κ := by
      funext t ω; rw [hM]
    rw [e]; exact (H.mart_tM hγ h0 h1 L).add (martingale_const 𝓕 P κ)
  have hM2 (L : ℝ≥0) : Martingale (fun t ω => M (min t L) ω ^ 2 + C (min t L) ω) 𝓕 P := by
    have e : (fun t ω => M (min t L) ω ^ 2 + C (min t L) ω) = fun t ω =>
        (tM γ r ρ φ (uu γ r B u₀ c ω) (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0) ^ 2 + tC ρ φ (uu γ r B u₀ c ω) (min t L : ℝ≥0)) +
        (2 * κ) • tM γ r ρ φ (uu γ r B u₀ c ω) (bet v₀ c (min t L : ℝ≥0) ω) (min t L : ℝ≥0) +
        (κ ^ 2 + S03F1.pair S03F1.kerC φ φ) := by
      funext t ω; rw [hM, hC, smul_eq_mul]; ring
    rw [e]
    exact ((H.mart_sq hγ h0 h1 L).add ((H.mart_tM hγ h0 h1 L).smul (2 * κ))).add (martingale_const 𝓕 P _)
  have hMc (L : ℝ≥0) (ω : Ω) : Continuous fun t => M (min t L) ω := by
    simp only [hM]
    exact (cont_tM γ r (H.contU ω) h0 h1 (H.contβ ω) L).add continuous_const
  have hlip (ω : Ω) (p q : ℝ≥0) : |C q ω - C p ω| ≤ n2 φ * (2 / (1 - ρ) * (2 / (1 - ρ))) * |(q : ℝ) - p| := by
    rw [hC, hC, add_sub_add_right_eq_sub]
    exact tC_lip (H.contU ω) h0 h1 p.coe_nonneg q.coe_nonneg
  have hK0 : 0 ≤ n2 φ * (2 / (1 - ρ) * (2 / (1 - ρ))) := by
    have : 0 < 1 - ρ := by linarith
    have h2 : 0 ≤ n2 φ := integral_nonneg fun _ => norm_nonneg _
    positivity
  refine ⟨fun ω => ?_, fun ω => ?_, hC0, martingale_of_stop hMs, martingale_of_stop hM2, martingale_of_stop fun L => ?_⟩
  · refine continuous_iff_continuousAt.2 fun t => ?_
    refine (hMc (t + 1) ω).continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds (lt_add_one t)] with s hs
    rw [min_eq_left (le_of_lt hs)]
  · refine LipschitzWith.continuous (K := ⟨_, hK0⟩) (LipschitzWith.of_dist_le_mul fun q p => ?_)
    rw [Real.dist_eq, NNReal.dist_eq]; exact hlip ω p q
  · refine S07B.martingale_expProc_of_bounded (K := (∫ z, ‖φ z‖ * Km γ r ρ L) + |κ|)
      (L := n2 φ * (2 / (1 - ρ) * (2 / (1 - ρ)))) (hMs L) (hM2 L) (Eventually.of_forall (hMc L))
      (Eventually.of_forall fun ω t => hC0 _ ω) (Eventually.of_forall fun ω t => ?_) (Eventually.of_forall fun ω p q hpq => ?_)
    · rw [hM]
      exact (abs_add_le _ _).trans (add_le_add (tM_le γ r (H.contU ω) h0 h1 _ (NNReal.coe_nonneg _)
        (NNReal.coe_le_coe.2 (min_le_right _ _))) le_rfl)
    · refine (hlip ω _ _).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      have h2 : (p : ℝ) ≤ q := NNReal.coe_le_coe.2 hpq
      rw [NNReal.coe_min, NNReal.coe_min]
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, abs_of_nonneg (by linarith), max_eq_left (by linarith)]

end Drive

end MoT.S07H
