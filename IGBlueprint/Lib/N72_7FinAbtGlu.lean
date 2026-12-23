import IGBlueprint.Lib.N59_2FinBVa
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Node 72.7, `AbtField`: a boundary value is local

`mul_sob`: multiplication by a fixed smooth function of the real part is bounded in `H³`. `bv_glue`: a boundary value near each point of a set is a boundary value on
the set.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real ContDiff

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_2Fin (D3 D3_nonneg le_D3 lintegral_le sobolevSq_le sob_le_ofReal sob_ge_ofReal)

/-! ### Multiplication -/

theorem der_bd {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ 3, ∀ z : ℂ, ‖iteratedFDeriv ℝ i (fun z : ℂ => χ z.re) z‖ ≤ M := by
  have h1 : ∀ i : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ i χ x‖ ≤ M := fun i =>
    (hc.iteratedFDeriv i).exists_bound_of_continuous (hχ.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top))
  choose M hM using h1
  have h0 : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hM i 0)
  refine ⟨∑ i ∈ Finset.range 4, M i, Finset.sum_nonneg fun i _ => h0 i, fun i hi z => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_range.2 (by omega : i < 4)))
  have h2 : iteratedFDeriv ℝ i (χ ∘ Complex.reCLM) z = (iteratedFDeriv ℝ i χ (Complex.reCLM z)).compContinuousLinearMap fun _ => Complex.reCLM :=
    Complex.reCLM.iteratedFDeriv_comp_right hχ z (by exact_mod_cast le_top)
  have h3 := (iteratedFDeriv ℝ i χ (Complex.reCLM z)).norm_compContinuousLinearMap_le fun _ => Complex.reCLM
  rw [← h2, Complex.reCLM_norm] at h3
  simp only [Finset.prod_const_one, mul_one] at h3
  exact h3.trans (hM i _)

theorem mul_D3 {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → ∀ z, D3 (fun z => χ z.re * φ z) z ≤ M * D3 φ z := by
  obtain ⟨M, h0, hM⟩ := der_bd hχ hc
  refine ⟨32 * M, by positivity, fun φ hφ z => ?_⟩
  have h1 : ∀ i ∈ Finset.range 4, ‖iteratedFDeriv ℝ i (fun z : ℂ => χ z.re * φ z) z‖ ≤ 8 * (M * D3 φ z) := fun i hi => by
    have hi3 : i ≤ 3 := by have := Finset.mem_range.1 hi; omega
    have h2 := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := i) (N := ∞) (hχ.comp Complex.reCLM.contDiff) hφ z (by exact_mod_cast le_top)
    refine h2.trans ?_
    calc _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (M * D3 φ z) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj' : j ≤ 3 := by have := Finset.mem_range.1 hj; omega
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hM j hj' z) (le_D3 φ z (by omega)) (norm_nonneg _) h0) (by positivity)
      _ = 2 ^ i * (M * D3 φ z) := by rw [← Finset.sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose i
      _ ≤ 8 * (M * D3 φ z) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg h0 (D3_nonneg _ _))
          calc (2:ℝ) ^ i ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hi3
            _ = 8 := by norm_num
  refine (Finset.sum_le_sum h1).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; linarith

/-- The test times a function of the real part. -/
def mulT {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (Φ : PlaneTest) : PlaneTest :=
  ⟨fun z => χ z.re * Φ z, (hχ.comp Complex.reCLM.contDiff).mul Φ.contDiff, Φ.hasCompactSupport.mul_left, subset_univ _⟩

theorem mulT_apply {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (Φ : PlaneTest) (z : ℂ) : mulT hχ Φ z = χ z.re * Φ z := rfl

theorem mulT_sub {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (Φ : PlaneTest) : tsupport (mulT hχ Φ) ⊆ Complex.re ⁻¹' tsupport χ ∩ tsupport Φ := by
  refine closure_minimal (fun z hz => ?_) (((isClosed_tsupport χ).preimage Complex.continuous_re).inter (isClosed_tsupport _))
  have hz' : χ z.re * Φ z ≠ 0 := hz
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hz'), subset_tsupport _ (right_ne_zero_of_mul hz')⟩

/-- **Multiplication is bounded in `H³`.** -/
theorem mul_sob {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) {Φ : ℕ → PlaneTest} (h : ∃ c, ∀ n, sobolevSq 3 (Φ n) ≤ c) :
    ∃ c, ∀ n, sobolevSq 3 (mulT hχ (Φ n)) ≤ c := by
  obtain ⟨c, hc'⟩ := h
  obtain ⟨M, h0, hM⟩ := mul_D3 hχ hc
  obtain ⟨B, hB⟩ := lintegral_le
  obtain ⟨A, hA⟩ := sob_ge_ofReal
  refine ⟨A * (27 * (M.toNNReal ^ 2 * (B * c.toNNReal)) : ℝ≥0), fun n => hA _ (mulT hχ (Φ n)).contDiff (mulT hχ (Φ n)).hasCompactSupport _ ?_⟩
  refine (sobolevSq_le (mulT hχ (Φ n)).contDiff (mulT hχ (Φ n)).hasCompactSupport).trans ?_
  push_cast
  gcongr
  calc ∫⁻ z, ENNReal.ofReal (D3 (mulT hχ (Φ n)) z ^ 2) ≤ ∫⁻ z, (M.toNNReal : ℝ≥0∞) ^ 2 * ENNReal.ofReal (D3 (Φ n) z ^ 2) := by
        refine lintegral_mono fun z => ?_
        have h1 : D3 (mulT hχ (Φ n)) z ^ 2 ≤ M ^ 2 * D3 (Φ n) z ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (D3_nonneg _ _) (hM _ (Φ n).contDiff z) 2
        refine (ENNReal.ofReal_le_ofReal h1).trans ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow h0]; rfl
    _ = (M.toNNReal : ℝ≥0∞) ^ 2 * ∫⁻ z, ENNReal.ofReal (D3 (Φ n) z ^ 2) := lintegral_const_mul' _ _ (by simp)
    _ ≤ _ := by
        gcongr
        exact (hB _ (Φ n).contDiff (Φ n).hasCompactSupport).trans (by gcongr; exact sob_le_ofReal (Φ n).contDiff (Φ n).hasCompactSupport (hc' n))

/-! ### Gluing -/

variable {U : Window} {T : Fld U} {b : ℝ} {I : Set ℝ}

/-- The conclusion of a boundary value for one family. -/
def Conv (T : Fld U) (b : ℝ) (Φ : ℕ → PlaneTest) : Prop :=
  (∀ᶠ n in atTop, tsupport (thinTest (Φ n) n) ⊆ points U) ∧ Tendsto (fun n => T (asTest U (thinTest (Φ n) n)) - b * ∫ z : ℂ, (Φ n) z) atTop (𝓝 0)

theorem conv_comb {Φ A B C : ℕ → PlaneTest} (h : ∀ n z, Φ n z = A n z + B n z - C n z) (h1 : Conv T b A) (h2 : Conv T b B) (h3 : Conv T b C) : Conv T b Φ := by
  have hth : ∀ n z, thinTest (Φ n) n z = thinTest (A n) n z + thinTest (B n) n z - thinTest (C n) n z := fun n z => by
    unfold thinTest; simp only [h]; ring
  have hs : ∀ᶠ n in atTop, tsupport (thinTest (Φ n) n) ⊆ points U := by
    filter_upwards [h1.1, h2.1, h3.1] with n a1 a2 a3
    have : tsupport (thinTest (Φ n) n) ⊆ (tsupport (thinTest (A n) n) ∪ tsupport (thinTest (B n) n)) ∪ tsupport (thinTest (C n) n) := by
      refine closure_minimal (fun z hz => ?_) (((isClosed_tsupport _).union (isClosed_tsupport _)).union (isClosed_tsupport _))
      by_contra hn
      simp only [mem_union, not_or] at hn
      refine hz ?_
      rw [hth, image_eq_zero_of_notMem_tsupport hn.1.1, image_eq_zero_of_notMem_tsupport hn.1.2, image_eq_zero_of_notMem_tsupport hn.2]; ring
    exact this.trans (union_subset (union_subset a1 a2) a3)
  refine ⟨hs, ?_⟩
  have h4 := (h1.2.add h2.2).sub h3.2
  rw [add_zero, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [h1.1, h2.1, h3.1, hs] with n a1 a2 a3 a4
  have e : asTest U (thinTest (Φ n) n) = asTest U (thinTest (A n) n) + asTest U (thinTest (B n) n) - asTest U (thinTest (C n) n) := by
    refine DFunLike.ext _ _ fun z => ?_
    show _ = asTest U (thinTest (A n) n) z + asTest U (thinTest (B n) n) z - asTest U (thinTest (C n) n) z
    rw [N59_2Fin.asTest_thin a1, N59_2Fin.asTest_thin a2, N59_2Fin.asTest_thin a3, N59_2Fin.asTest_thin a4, hth]
  have i : ∀ Ψ : PlaneTest, Integrable (Ψ : ℂ → ℝ) := fun Ψ => Ψ.contDiff.continuous.integrable_of_hasCompactSupport Ψ.hasCompactSupport
  have e2 : ∫ z : ℂ, (Φ n) z = (∫ z : ℂ, (A n) z) + (∫ z : ℂ, (B n) z) - ∫ z : ℂ, (C n) z := by
    have e3 := integral_sub ((i (A n)).add (i (B n))) (i (C n))
    have e4 := integral_add (i (A n)) (i (B n))
    simp only [Pi.add_apply] at e3
    rw [← e4, ← e3]
    exact integral_congr_ae (Eventually.of_forall fun z => h n z)
  rw [e, map_sub, map_add, e2]; ring

/-- **A boundary value is local.** -/
theorem bv_glue (h : ∀ x ∈ I, ∃ r > 0, boundaryValue T (Ioo (x - r) (x + r)) b) : boundaryValue T I b := by
  intro K hK hKH hKI Φ hΦ hS
  let Q : Set ℝ → Prop := fun s => ∃ (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ), HasCompactSupport χ ∧ (∀ x ∈ s, χ x = 1) ∧
    ∀ Φ : ℕ → PlaneTest, (∀ n, tsupport (Φ n) ⊆ K) → (∃ c, ∀ n, sobolevSq 3 (Φ n) ≤ c) → Conv T b fun n => mulT hχ (Φ n)
  have key : Q (Complex.re '' K) := by
    refine (hK.image Complex.continuous_re).induction_on (p := Q) ?_ (fun s t hst ⟨χ, a1, a2, a3, a4⟩ => ⟨χ, a1, a2, fun x hx => a3 x (hst hx), a4⟩) ?_ ?_
    · refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, fun x hx => hx.elim, fun Φ _ _ => ?_⟩
      have e : ∀ n, thinTest (mulT (contDiff_const (c := (0:ℝ)) : ContDiff ℝ ∞ fun _ : ℝ => (0:ℝ)) (Φ n)) n = 0 := fun n => by
        funext z; unfold thinTest; simp [mulT_apply]
      refine ⟨Eventually.of_forall fun n => by rw [e, tsupport_zero]; exact empty_subset _, ?_⟩
      have e0 : asTest U (0 : ℂ → ℝ) = 0 := by
        refine DFunLike.ext _ _ fun z => ?_
        exact N4_7Inv.asTest_apply_of (0 : ℂ → ℝ) (contDiff_const (c := (0:ℝ))) HasCompactSupport.zero (by rw [tsupport_zero (X := ℂ) (α := ℝ)]; exact empty_subset _) z
      refine tendsto_const_nhds.congr fun n => ?_
      rw [e, e0, map_zero]
      simp [mulT_apply]
    · rintro s t ⟨χ, a1, a2, a3, a4⟩ ⟨χ', b1, b2, b3, b4⟩
      refine ⟨fun x => χ x + χ' x - χ' x * χ x, (a1.add b1).sub (b1.mul a1), (a2.add b2).sub a2.mul_left, fun x hx => ?_, fun Φ h1 h2 => ?_⟩
      · rcases hx with hx | hx
        · show χ x + χ' x - χ' x * χ x = 1
          rw [a3 x hx]; ring
        · show χ x + χ' x - χ' x * χ x = 1
          rw [b3 x hx]; ring
      · refine conv_comb (fun n z => ?_) (a4 Φ h1 h2) (b4 Φ h1 h2)
          (b4 (fun n => mulT a1 (Φ n)) (fun n => (mulT_sub a1 (Φ n)).trans (inter_subset_right.trans (h1 n))) (mul_sob a1 a2 h2))
        simp only [mulT_apply]; ring
    · intro x hx
      obtain ⟨r, hr, hb⟩ := h x (hKI hx)
      let f : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
      have h1 : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
      refine ⟨ball x (r / 4), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)), f, h1, f.hasCompactSupport,
        fun y hy => f.one_of_mem_closedBall (ball_subset_closedBall hy), fun Φ h2 h3 => ?_⟩
      have h4 : IsCompact (Complex.re ⁻¹' tsupport (f : ℝ → ℝ) ∩ K) := hK.inter_left ((isClosed_tsupport _).preimage Complex.continuous_re)
      refine hb _ h4 (inter_subset_right.trans hKH) ?_ _ (fun n => (mulT_sub h1 (Φ n)).trans (inter_subset_inter_right _ (h2 n))) (mul_sob h1 f.hasCompactSupport h3)
      rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
      rw [mem_preimage, f.tsupport_eq, Real.closedBall_eq_Icc] at hz
      exact ⟨by have := hz.1; simp only [f] at this; linarith, by have := hz.2; simp only [f] at this; linarith⟩
  obtain ⟨χ, a1, a2, a3, a4⟩ := key
  have e : (fun n => mulT a1 (Φ n)) = Φ := by
    funext n
    refine DFunLike.ext _ _ fun z => ?_
    rw [mulT_apply]
    by_cases hz : z ∈ tsupport (Φ n)
    · rw [a3 _ ⟨z, hΦ n hz, rfl⟩, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have := a4 Φ hΦ hS
  rw [e] at this
  exact this

end IGBlueprint.Lib.N72_7Fin.Abt
