import IGBlueprint.S24WindowData
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairCode
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N23_1SmallCaps
import IGBlueprint.Lib.N23_1AccessAtCut
import IGBlueprint.Lib.N37_3Uniq
import IGBlueprint.Lib.N22_1FiberUniqueRead
import Mathlib.Analysis.Complex.Schwarz
import IGBlueprint.Lib.N21_1PairCodeAtom
import Mathlib.Probability.Kernel.CompProdEqIff

import IGBlueprint.Lib.N24_2_SlowTest

/-! # 24.2: a pathwise rational grid -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_2
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_1Pair

theorem no_split {x y : Run} {a : CircleWord} {q μ : ℝ}
    (hx : clean q μ a (decodeRadial x.1)) (hy : clean q μ a (decodeRadial y.1))
    (h : ∀ i j : ℚ, hist (i : ℝ).toNNReal x = hist (i : ℝ).toNNReal y →
      slow (decodeRadial x.1).W (i : ℝ).toNNReal (j : ℝ).toNNReal →
      hist ((i : ℝ).toNNReal + (j : ℝ).toNNReal) x =
      hist ((i : ℝ).toNNReal + (j : ℝ).toNNReal) y) :
    decodeRadial x.1 = decodeRadial y.1 := by
  have hcx := (decodeRadial_continuous x.1).1
  have hall : ∀ N : ℕ, ∀ t ≤ (N : ℝ≥0), (decodeRadial x.1).W t = (decodeRadial y.1).W t := by
    intro N
    have hu : UniformContinuousOn (fun r : ℝ≥0 => cis ((decodeRadial x.1).W r)) (Icc 0 (N : ℝ≥0)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (continuous_cis.comp hcx).continuousOn
    obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 hu ((1/128 : ℝ)/4) (by norm_num)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt
      (show (0 : ℝ) < min δ ((1/128 : ℝ)^2/64) from lt_min hδ (by norm_num))
    set m : ℕ := n + 1 with hm
    have hm0 : (0 : ℝ) < m := by positivity
    have hmn : (1 : ℝ) / m < min δ ((1/128 : ℝ)^2/64) := by
      rw [hm]; push_cast; exact hn
    set d : ℝ≥0 := (((1 : ℚ) / m : ℚ) : ℝ).toNNReal with hd
    have hdc : (d : ℝ) = 1 / m := by
      rw [hd, Real.coe_toNNReal _ (by push_cast; positivity)]
      push_cast; rfl
    have hgrid : ∀ k : ℕ, k ≤ N * m → ∀ t ≤ (k : ℝ≥0) * d,
        (decodeRadial x.1).W t = (decodeRadial y.1).W t := by
      intro k
      induction k with
      | zero =>
        intro _ t ht
        have h0 : t = 0 := le_antisymm (by simpa using ht) zero_le
        rw [h0, hx.2.2.1, hy.2.2.1]
      | succ k ih =>
        intro hk t ht
        have hP := ih (by omega)
        set s : ℝ≥0 := (((k : ℚ) / m : ℚ) : ℝ).toNNReal with hs
        have hsc : (s : ℝ) = k / m := by
          rw [hs, Real.coe_toNNReal _ (by push_cast; positivity)]
          push_cast; rfl
        have hsd : s = (k : ℝ≥0) * d := by
          apply NNReal.eq
          rw [NNReal.coe_mul, NNReal.coe_natCast, hsc, hdc]
          ring
        have hsum : s + d = ((k + 1 : ℕ) : ℝ≥0) * d := by
          rw [hsd]; push_cast; ring
        have hsN : s + d ≤ (N : ℝ≥0) := by
          rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_natCast, hsc, hdc, ← add_div,
            div_le_iff₀ hm0]
          exact_mod_cast hk
        have hslow : slow (decodeRadial x.1).W s d := by
          refine ⟨by rw [hdc]; exact hmn.trans_le (min_le_right _ _), fun u hu' => ?_⟩
          have h1 : s + u ≤ (N : ℝ≥0) := (add_le_add le_rfl hu').trans hsN
          have h2 : s ≤ (N : ℝ≥0) := le_self_add.trans h1
          refine (hδu (s + u) ⟨zero_le, h1⟩ s ⟨zero_le, h2⟩ ?_).le
          have h3 : dist (s + u) s = (u : ℝ) := by
            rw [NNReal.dist_eq, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg u.coe_nonneg]
          rw [h3]
          calc (u : ℝ) ≤ d := by exact_mod_cast hu'
            _ = 1 / m := hdc
            _ < δ := hmn.trans_le (min_le_left _ _)
        have hrec := h ((k : ℚ) / m) ((1 : ℚ) / m)
          (hist_eq_of_driver hx hy (by rw [← hs, hsd]; exact hP)) hslow
        rw [← hs, ← hd] at hrec
        exact driver_of_hist_eq hrec t (hsum ▸ ht)
    intro t ht
    refine hgrid (N * m) le_rfl t (ht.trans_eq ?_)
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast, hdc]
    push_cast
    field_simp
  have hW : (decodeRadial x.1).W = (decodeRadial y.1).W := by
    funext t
    obtain ⟨N, hN⟩ := exists_nat_ge t
    exact hall N t hN
  obtain ⟨-, hlx, -, B, hsx⟩ := hx
  obtain ⟨-, hly, -, B', hsy⟩ := hy
  have hV : (decodeRadial x.1).V = (decodeRadial y.1).V := by
    funext i t
    exact radial_force_eq_of_driver_eq hsx hsy (T := t) (by rw [hlx]; exact le_top)
      (by rw [hly]; exact le_top) (fun u _ => congrFun hW u) t le_rfl i
  have hl : (decodeRadial x.1).life = (decodeRadial y.1).life := by rw [hlx, hly]
  revert hW hV hl
  cases decodeRadial x.1
  cases decodeRadial y.1
  rintro rfl rfl rfl
  rfl

end IGBlueprint.Lib.N24_2
