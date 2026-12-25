import MoT.S04C1C
import MoT.S04C1D
import MoT.Anc4Def

/-!
# 4.C1b, part I: moments of a sum over both sides; the lifetime of the Bessel clock
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C1

open MoT.Anc

variable {γ : ℝ}

theorem two_moment {A : Type} [MeasurableSpace A] {μ : Measure A} {a : ℕ → Bool → A → ℝ≥0∞} (ha : ∀ j e, AEMeasurable (a j e) μ) {q d : ℝ} (hq : 0 < q)
    (hd : 0 < d) {C : ℝ≥0∞} (hC : C < ⊤) (h : ∀ (j : ℕ) (e : Bool), ∫⁻ x, a j e x ^ q ∂μ ≤ C * ENNReal.ofReal (Real.exp (-d * j))) :
    ∫⁻ x, (∑' j, ∑ e : Bool, a j e x) ^ q ∂μ < ⊤ := by
  have h2 : (2 : ℝ≥0∞) ^ q < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofNat_ne_top
  refine sum_moment (C := 2 ^ q * (C + C)) (fun j => Finset.aemeasurable_fun_sum _ fun e _ => ha j e) hq hd
    (ENNReal.mul_lt_top h2 (ENNReal.add_lt_top.2 ⟨hC, hC⟩)) fun j => ?_
  calc ∫⁻ x, (∑ e : Bool, a j e x) ^ q ∂μ ≤ ∫⁻ x, 2 ^ q * (a j true x ^ q + a j false x ^ q) ∂μ :=
        lintegral_mono fun x => by rw [Fintype.sum_bool]; exact add_rpow_le _ _ hq
    _ = 2 ^ q * (∫⁻ x, a j true x ^ q ∂μ + ∫⁻ x, a j false x ^ q ∂μ) := by
        rw [lintegral_const_mul' _ _ h2.ne, lintegral_add_left' ((ha j true).pow_const _)]
    _ ≤ 2 ^ q * (C * ENNReal.ofReal (Real.exp (-d * j)) + C * ENNReal.ofReal (Real.exp (-d * j))) := by gcongr <;> exact h _ _
    _ = _ := by ring

/-! ## The lifetime -/

theorem life_split (c : ℝ) (b : TwoSided) (m : ℝ) : lifetime γ c (b, m) = ENNReal.ofReal (Real.exp (γ * m)) * lifetime γ c (b, 0) := by
  unfold lifetime
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  show _ * Real.exp (γ * (m + hat 2 c b x)) = _ * (_ * Real.exp (γ * (0 + hat 2 c b x)))
  rw [mul_add, mul_add, Real.exp_add, mul_zero, zero_add]; ring

theorem measurable_hat' (c lam : ℝ) : Measurable fun p : TwoSided × ℝ => ENNReal.ofReal (Real.exp (lam * hat 2 c p.1 p.2)) :=
  (Real.measurable_exp.comp ((measurable_hat 2 c).const_mul lam)).ennreal_ofReal

theorem life_eq (c : ℝ) (b : TwoSided) :
    lifetime γ c (b, 0) = ENNReal.ofReal (γ ^ 2 * 2 / 4) * ∫⁻ x, ENNReal.ofReal (Real.exp (γ * hat 2 c b x)) := by
  unfold lifetime
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (by positivity), zero_add]

theorem measurable_life (γ c : ℝ) : Measurable fun b => lifetime γ c (b, 0) := by
  simp only [life_eq]
  exact ((measurable_hat' c γ).lintegral_prod_right' (ν := volume)).const_mul _

theorem life_pos (hγ : 0 < γ) (c : ℝ) (b : TwoSided) : 0 < lifetime γ c (b, 0) := by
  rw [life_eq]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by positivity)).ne' (ne_of_gt ?_)
  have hs : Function.support (fun x : ℝ => ENNReal.ofReal (Real.exp (γ * hat 2 c b x))) = univ :=
    eq_univ_of_forall fun x => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (γ * hat 2 c b x)) := (measurable_hat' c γ).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_pos_iff_support hm, hs]
  simp

/-- All moments of the lifetime at maximum zero. -/
theorem life_moment (hγ : 0 < γ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) : ∫⁻ b, lifetime γ c (b, 0) ^ q ∂twoSided < ⊤ := by
  obtain ⟨C, hC, d, hd, hs⟩ := supE_moment hc hγ hq
  have m1 : ∀ (n : ℕ) (e : Bool), Measurable fun b : TwoSided => supE c γ n (half e b) := fun n e => (measurable_supE c γ n).comp (half_law e).measurable
  have hle : ∀ b, ∫⁻ x, ENNReal.ofReal (Real.exp (γ * hat 2 c b x)) ≤ ∑' n : ℕ, ∑ e : Bool, supE c γ n (half e b) := fun b => by
    have hm : ∀ (n : ℕ) (e : Bool), Measurable ((Icc (unitBand e n) (unitBand e n + 1)).indicator fun _ : ℝ => supE c γ n (half e b)) :=
      fun n e => measurable_const.indicator measurableSet_Icc
    refine (lintegral_mono fun x => exp_hat_le (c := c) (lam := γ) b x).trans (le_of_eq ?_)
    rw [lintegral_tsum fun n => (Finset.measurable_fun_sum _ fun e _ => hm n e).aemeasurable]
    congr 1; funext n
    rw [lintegral_finsetSum _ fun e _ => hm n e]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, mul_one]
  have hk : ENNReal.ofReal (γ ^ 2 * 2 / 4) ^ q < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  simp only [life_eq, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  rw [lintegral_const_mul' _ _ hk.ne]
  refine ENNReal.mul_lt_top hk ((lintegral_mono fun b => ENNReal.rpow_le_rpow (hle b) hq.le).trans_lt ?_)
  exact two_moment (fun n e => (m1 n e).aemeasurable) hq hd hC fun n e => hs e n

end MoT.S04C1
