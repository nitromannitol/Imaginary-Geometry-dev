import MoT.S06P3F
import MoT.S06P3G

/-!
# 6.P3.

Shorter than the text at two points: by Cauchy-Schwarz in the disk no supremum of the
harmonic remainder is needed, and since `Z` is chosen after the union bound over ALL dyadic radii, full support is not needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06P3

open Anc6

/-- **6.P3, uniform lower mass** (09-marks 110-133). -/
theorem uniform_mass : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2), ∀ η : ℝ, 0 < η → ∃ Z : ℝ, 0 < Z ∧
    mixField {G | ¬ ∀ z ∈ S06P4.cBand, ∀ s : ℝ, 0 < s → s ≤ 1 / 8 → ENNReal.ofReal (Z * s ^ 11) ≤ MoT.Sk06.reflArea γ G (S06P4.cylBall z s)} ≤ ENNReal.ofReal η := by
  intro γ hγ η hη
  obtain ⟨C, hC, hD⟩ := one_disk hγ
  have hc : 0 ≤ C.toReal := ENNReal.toReal_nonneg
  set Z : ℝ := η / (C.toReal * 2 ^ 47 + 1)
  have hZ : 0 < Z := by positivity
  refine ⟨Z, hZ, ?_⟩
  have hs := net_sum (μ := mixField) (f := fun n a b G => qArea γ G (Metric.ball (grid ((1 / 2 : ℝ) ^ (n + 4)) a b) ((1 / 2 : ℝ) ^ (n + 4))))
    (fun n a b => (Measure.measurable_coe Metric.isOpen_ball.measurableSet).comp ((S03A2M.choice_borel γ).1 _).1) hc hZ
    (fun n a b => Mid (grid ((1 / 2 : ℝ) ^ (n + 4)) a b) ((1 / 2 : ℝ) ^ (n + 4)))
    (fun n a b h => (hD _ _ h).trans (le_of_eq (by rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hC])))
  refine (measure_mono fun G hG => ?_).trans (hs.trans (ENNReal.ofReal_le_ofReal ?_))
  · by_contra hno
    refine hG fun z hz s s0 s1 => ?_
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one s0 (by linarith : s ≤ 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    set δ : ℝ := (1 / 2) ^ (n + 4) with hδ
    have h0 : 0 < δ := by positivity
    have e8 : 8 * δ = (1 / 2) ^ (n + 1) := by rw [hδ, pow_add, pow_add]; norm_num; ring
    have h16 : δ ≤ 1 / 16 := by
      have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [hδ, pow_add]; norm_num at this ⊢; linarith
    obtain ⟨a, b, hm, ha, hb, hle⟩ := refl_ge (γ := γ) G hz h0 h16 (by rw [e8]; exact h1)
    have hbd : ∀ k : ℕ, δ * k ≤ 4 → k < 2 ^ (n + 7) := fun k hk => by
      have e : δ * 2 ^ (n + 6) = 4 := by
        rw [hδ, pow_add, pow_add]
        have : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
        linear_combination 4 * this
      have h3 : (k : ℝ) ≤ 2 ^ (n + 6) := le_of_mul_le_mul_left (by rw [e]; exact hk) h0
      have h4 : k ≤ 2 ^ (n + 6) := by exact_mod_cast h3
      exact h4.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have h5 : ENNReal.ofReal (Z * ((1 / 2 : ℝ) ^ n) ^ 11) ≤ qArea γ G (Metric.ball (grid δ a b) δ) :=
      not_lt.1 fun hlt => hno ⟨n, a, b, hbd a ha, hbd b hb, hm, hlt⟩
    exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans (h5.trans hle)
  · have h1 : Z * (C.toReal * 2 ^ 47 + 1) = η := div_mul_cancel₀ _ (by positivity)
    nlinarith

end MoT.S06P3
