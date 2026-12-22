import InteractingSLE.Spec.Sobolev.Duality
import Mathlib.Algebra.Order.Chebyshev

/-!
# Node 59.2: the `H³` norm through derivatives

For a smooth compactly supported `φ : ℂ → ℝ` the Fourier norm `sobolevSq 3 φ` is comparable with
`∫ (∑_{i ≤ 3} ‖D^i φ‖)²` (`sobolevSq_le`, `lintegral_le`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory SchwartzMap
open scoped Real FourierTransform ENNReal NNReal ContDiff LineDeriv InnerProductSpace

namespace IGBlueprint.Lib.N59_2Fin

open InteractingSLE.Sobolev

/-- The sum of the norms of the derivatives of order at most three. -/
def D3 (φ : ℂ → ℝ) (x : ℂ) : ℝ := ∑ i ∈ Finset.range 4, ‖iteratedFDeriv ℝ i φ x‖

theorem D3_nonneg (φ : ℂ → ℝ) (x : ℂ) : 0 ≤ D3 φ x := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem le_D3 (φ : ℂ → ℝ) (x : ℂ) {i : ℕ} (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i φ x‖ ≤ D3 φ x :=
  Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i φ x‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.2 (by omega))

theorem integrable_norm_sq (f : 𝓢(ℂ, ℂ)) : Integrable fun x => ‖f x‖ ^ 2 := by
  have h := (f.memLp 2 volume).integrable_norm_pow (by norm_num)
  simpa using h

theorem lintegral_plancherel (f : 𝓢(ℂ, ℂ)) :
    ∫⁻ ξ, ENNReal.ofReal (‖(𝓕 f : 𝓢(ℂ, ℂ)) ξ‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq _)
      (Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal (integrable_norm_sq _)
      (Eventually.of_forall fun _ => sq_nonneg _), SchwartzMap.integral_norm_sq_fourier]

theorem norm_fourier_lineDeriv (f : 𝓢(ℂ, ℂ)) (m ξ : ℂ) :
    ‖(𝓕 (∂_{m} f) : 𝓢(ℂ, ℂ)) ξ‖ = 2 * π * |⟪ξ, m⟫_ℝ| * ‖(𝓕 f : 𝓢(ℂ, ℂ)) ξ‖ := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have : (inner ℝ · m).HasTemperateGrowth := ((innerSL ℝ).flip m).hasTemperateGrowth
  rw [SchwartzMap.smul_apply, SchwartzMap.smulLeftCLM_apply_apply this, norm_smul, norm_smul]
  simp [abs_of_pos Real.pi_pos]
  ring

theorem norm_fourier_iter (n : ℕ) (f : 𝓢(ℂ, ℂ)) (m : Fin n → ℂ) (ξ : ℂ) :
    ‖(𝓕 (∂^{m} f) : 𝓢(ℂ, ℂ)) ξ‖ = (∏ j, (2 * π * |⟪ξ, m j⟫_ℝ|)) * ‖(𝓕 f : 𝓢(ℂ, ℂ)) ξ‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, norm_fourier_lineDeriv, ih, Fin.prod_univ_succ]
    simp only [Fin.tail]
    ring

section

variable {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)

theorem iter_apply {n : ℕ} (m : Fin n → ℂ) (x : ℂ) :
    (∂^{m} (schwartzCplx hφ hφc)) x = ((iteratedFDeriv ℝ n φ x m : ℝ) : ℂ) := by
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv, coe_schwartzCplx]
  have h : cplx φ = Complex.ofRealCLM ∘ φ := rfl
  rw [h, Complex.ofRealCLM.iteratedFDeriv_comp_left (hφ.contDiffAt) (i := n) (by exact_mod_cast le_top)]
  rfl

end

/-- The basis `1, i`. -/
def bas : Fin 2 → ℂ := ![1, Complex.I]

theorem opNorm_le_words {n : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℝ) :
    ‖T‖ ≤ ∑ r : Fin n → Fin 2, |T fun j => bas (r j)| := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    fun v => ?_
  let c : ℂ → Fin 2 → ℝ := fun z => ![z.re, z.im]
  have hc : ∀ z k, |c z k| ≤ ‖z‖ := by
    intro z k
    fin_cases k
    · exact Complex.abs_re_le_norm z
    · exact Complex.abs_im_le_norm z
  have hv : v = fun j => ∑ k, c (v j) k • bas k := by
    funext j
    simp only [Fin.sum_univ_two, c, bas, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [Complex.re_add_im]
  have h1 : T v = ∑ r : Fin n → Fin 2, T fun j => c (v j) (r j) • bas (r j) := by
    conv_lhs => rw [hv]
    exact T.toMultilinearMap.map_sum fun j k => c (v j) k • bas k
  rw [h1, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  have h2 := T.toMultilinearMap.map_smul_univ (fun j => c (v j) (r j)) fun j => bas (r j)
  have h3 : (T fun j => c (v j) (r j) • bas (r j)) = (∏ j, c (v j) (r j)) • T fun j => bas (r j) := h2
  rw [h3, smul_eq_mul, abs_mul, mul_comm, Finset.abs_prod]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hc _ _)
    (abs_nonneg _)

theorem norm_bas (k : Fin 2) : ‖bas k‖ = 1 := by
  fin_cases k <;> simp [bas]

theorem sobWeight_three (ξ : ℂ) : sobWeight 3 ξ = (1 + ‖ξ‖ ^ 2) ^ 3 := by
  rw [sobWeight]
  exact_mod_cast Real.rpow_natCast _ 3

/-- The `L²` norm of a derivative of order `n ≤ 3` in basis directions. -/
theorem word_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {n : ℕ}
    (hn : n ≤ 3) (r : Fin n → Fin 2) :
    ∫⁻ x, ENNReal.ofReal ((iteratedFDeriv ℝ n φ x fun j => bas (r j)) ^ 2) ≤
      ENNReal.ofReal ((2 * π) ^ 6) * sobolevSq 3 φ := by
  set S := schwartzCplx hφ hφc
  have h1 : ∀ x, (iteratedFDeriv ℝ n φ x fun j => bas (r j)) ^ 2 =
      ‖(∂^{fun j => bas (r j)} S) x‖ ^ 2 := fun x => by
    rw [iter_apply hφ hφc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [h1]
  rw [← lintegral_plancherel, sobolevSq, ← lintegral_const_mul']
  swap; · exact ENNReal.ofReal_ne_top
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_fourier_iter, fourier_cplx_eq hφ hφc, sobWeight_three]
  have hpi : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hp : ∏ j, (2 * π * |⟪ξ, bas (r j)⟫_ℝ|) ≤ (2 * π) ^ n * ‖ξ‖ ^ n := by
    rw [← mul_pow]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simpa [norm_bas] using abs_real_inner_le_norm ξ (bas (r j))
  have h0 : 0 ≤ ∏ j, (2 * π * |⟪ξ, bas (r j)⟫_ℝ|) := Finset.prod_nonneg fun _ _ => by positivity
  have h2 : (∏ j, (2 * π * |⟪ξ, bas (r j)⟫_ℝ|)) ^ 2 ≤ (2 * π) ^ 6 * (1 + ‖ξ‖ ^ 2) ^ 3 := by
    refine (pow_le_pow_left₀ h0 hp 2).trans ?_
    rw [mul_pow, ← pow_mul, ← pow_mul]
    refine mul_le_mul (pow_le_pow_right₀ hpi (by omega)) ?_ (by positivity) (by positivity)
    rw [mul_comm n 2, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (by linarith) n).trans
      (pow_le_pow_right₀ (by nlinarith [norm_nonneg ξ]) hn)
  rw [mul_pow]
  calc _ ≤ (2 * π) ^ 6 * (1 + ‖ξ‖ ^ 2) ^ 3 * ‖(𝓕 S : 𝓢(ℂ, ℂ)) ξ‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem measurable_word {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) {n : ℕ} (v : Fin n → ℂ) :
    Measurable fun x => iteratedFDeriv ℝ n φ x v := by
  have h := hφ.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => ℂ) ℝ v).continuous.comp h).measurable

/-- The square integral of all derivatives of order at most three is bounded by the `H³` norm. -/
theorem lintegral_le : ∃ C : ℝ≥0, ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫⁻ x, ENNReal.ofReal (D3 φ x ^ 2) ≤ C * sobolevSq 3 φ := by
  let W := Σ n : Fin 4, (Fin n → Fin 2)
  refine ⟨Fintype.card W * (Fintype.card W * (2 * NNReal.pi) ^ 6), fun φ hφ hφc => ?_⟩
  let F : W → ℂ → ℝ := fun w x => |iteratedFDeriv ℝ w.1 φ x fun j => bas (w.2 j)|
  have h1 : ∀ x, D3 φ x ^ 2 ≤ Fintype.card W * ∑ w, F w x ^ 2 := by
    intro x
    have h2 : D3 φ x ≤ ∑ w, F w x := by
      rw [Fintype.sum_sigma, D3, ← Fin.sum_univ_eq_sum_range (fun i => ‖iteratedFDeriv ℝ i φ x‖) 4]
      exact Finset.sum_le_sum fun n _ => opNorm_le_words _
    refine (pow_le_pow_left₀ (D3_nonneg _ _) h2 2).trans ?_
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun w => F w x)
  have hF : ∀ w, ∫⁻ x, ENNReal.ofReal (F w x ^ 2) ≤ ENNReal.ofReal ((2 * π) ^ 6) * sobolevSq 3 φ := by
    intro w
    simp only [F, sq_abs]
    exact word_le hφ hφc (by have := w.1.2; omega) w.2
  calc ∫⁻ x, ENNReal.ofReal (D3 φ x ^ 2)
      ≤ ∫⁻ x, (Fintype.card W : ℝ≥0∞) * ∑ w, ENNReal.ofReal (F w x ^ 2) := by
        refine lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (h1 x)).trans_eq ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    _ = Fintype.card W * ∑ w, ∫⁻ x, ENNReal.ofReal (F w x ^ 2) := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), lintegral_finsetSum']
        intro w _
        exact ((continuous_abs.measurable.comp (measurable_word hφ _)).pow_const 2).ennreal_ofReal.aemeasurable
    _ ≤ Fintype.card W * ∑ _w : W, ENNReal.ofReal ((2 * π) ^ 6) * sobolevSq 3 φ := by
        gcongr with w _
        exact hF w
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have : ENNReal.ofReal ((2 * π) ^ 6) = ((2 * NNReal.pi) ^ 6 : ℝ≥0) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          simp
        rw [this]
        push_cast
        ring

/-- The `H³` norm is bounded by the square integral of the derivatives of order at most three. -/
theorem sobolevSq_le {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    sobolevSq 3 φ ≤ 27 * ∫⁻ x, ENNReal.ofReal (D3 φ x ^ 2) := by
  set S := schwartzCplx hφ hφc
  let v : Fin 2 → Fin 3 → ℂ := fun k _ => bas k
  have hin : ∀ ξ : ℂ, ⟪ξ, bas 0⟫_ℝ = ξ.re ∧ ⟪ξ, bas 1⟫_ℝ = ξ.im := by
    intro ξ
    constructor <;> simp [bas, Complex.inner]
  have hpt : ∀ ξ, ENNReal.ofReal (‖𝓕 (cplx φ) ξ‖ ^ 2 * sobWeight 3 ξ) ≤
      9 * (ENNReal.ofReal (‖(𝓕 S : 𝓢(ℂ, ℂ)) ξ‖ ^ 2) +
        (ENNReal.ofReal (‖(𝓕 (∂^{v 0} S) : 𝓢(ℂ, ℂ)) ξ‖ ^ 2) +
        ENNReal.ofReal (‖(𝓕 (∂^{v 1} S) : 𝓢(ℂ, ℂ)) ξ‖ ^ 2))) := by
    intro ξ
    have h9 : (9 : ℝ≥0∞) = ENNReal.ofReal 9 := by norm_num
    rw [h9, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_fourier_iter, norm_fourier_iter, fourier_cplx_eq hφ hφc, sobWeight_three]
    simp only [v, Finset.prod_const, Finset.card_univ, Fintype.card_fin, (hin ξ).1, (hin ξ).2]
    set N := ‖(𝓕 S : 𝓢(ℂ, ℂ)) ξ‖
    have hx : ‖ξ‖ ^ 2 = ξ.re ^ 2 + ξ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hpi : 1 ≤ (2 * π) ^ 6 := one_le_pow₀ (by linarith [Real.pi_gt_three])
    have hpow : (1 + ‖ξ‖ ^ 2) ^ 3 ≤ 9 * (1 + (ξ.re ^ 2) ^ 3 + (ξ.im ^ 2) ^ 3) := by
      rw [hx]
      have ha := sq_nonneg ξ.re
      have hb := sq_nonneg ξ.im
      generalize ξ.re ^ 2 = x at *
      generalize ξ.im ^ 2 = y at *
      nlinarith [mul_nonneg ha (sq_nonneg (x - 1)), mul_nonneg hb (sq_nonneg (y - 1)),
        mul_nonneg ha (sq_nonneg (x - y)), mul_nonneg hb (sq_nonneg (x - y)),
        sq_nonneg (x - 1), sq_nonneg (y - 1), mul_nonneg ha hb, sq_nonneg (x - y),
        mul_nonneg ha (sq_nonneg (y - 1)), mul_nonneg hb (sq_nonneg (x - 1))]
    have h6 : ∀ t : ℝ, ((2 * π * |t|) ^ 3 * N) ^ 2 = (2 * π) ^ 6 * (t ^ 2) ^ 3 * N ^ 2 := by
      intro t
      rw [← sq_abs t]
      ring
    rw [h6, h6]
    have hN := sq_nonneg N
    have e1 : (ξ.re ^ 2) ^ 3 ≤ (2 * π) ^ 6 * (ξ.re ^ 2) ^ 3 := le_mul_of_one_le_left (by positivity) hpi
    have e2 : (ξ.im ^ 2) ^ 3 ≤ (2 * π) ^ 6 * (ξ.im ^ 2) ^ 3 := le_mul_of_one_le_left (by positivity) hpi
    calc N ^ 2 * (1 + ‖ξ‖ ^ 2) ^ 3 ≤ N ^ 2 * (9 * (1 + (2 * π) ^ 6 * (ξ.re ^ 2) ^ 3 +
          (2 * π) ^ 6 * (ξ.im ^ 2) ^ 3)) := by gcongr; linarith
      _ = _ := by ring
  have hw : ∀ f : 𝓢(ℂ, ℂ), Measurable fun ξ => ENNReal.ofReal (‖f ξ‖ ^ 2) := fun f =>
    ((f.continuous.norm.pow 2).measurable).ennreal_ofReal
  have hb : ∀ k, ∫⁻ ξ, ENNReal.ofReal (‖(𝓕 (∂^{v k} S) : 𝓢(ℂ, ℂ)) ξ‖ ^ 2) ≤
      ∫⁻ x, ENNReal.ofReal (D3 φ x ^ 2) := by
    intro k
    rw [lintegral_plancherel]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [iter_apply hφ hφc, Complex.norm_real]
    refine ((iteratedFDeriv ℝ 3 φ x).le_opNorm (v k)).trans ?_
    simp only [v, norm_bas, Finset.prod_const_one, mul_one]
    exact le_D3 φ x le_rfl
  have h0 : ∫⁻ ξ, ENNReal.ofReal (‖(𝓕 S : 𝓢(ℂ, ℂ)) ξ‖ ^ 2) ≤ ∫⁻ x, ENNReal.ofReal (D3 φ x ^ 2) := by
    rw [lintegral_plancherel]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have := le_D3 φ x (Nat.zero_le 3)
    rw [norm_iteratedFDeriv_zero] at this
    simpa [S, coe_schwartzCplx, cplx] using this
  calc sobolevSq 3 φ ≤ _ := lintegral_mono hpt
    _ = 9 * ((∫⁻ ξ, ENNReal.ofReal (‖(𝓕 S : 𝓢(ℂ, ℂ)) ξ‖ ^ 2)) +
        ((∫⁻ ξ, ENNReal.ofReal (‖(𝓕 (∂^{v 0} S) : 𝓢(ℂ, ℂ)) ξ‖ ^ 2)) +
        ∫⁻ ξ, ENNReal.ofReal (‖(𝓕 (∂^{v 1} S) : 𝓢(ℂ, ℂ)) ξ‖ ^ 2))) := by
      rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hw _),
        lintegral_add_left (hw _)]
    _ ≤ 9 * ((∫⁻ x, ENNReal.ofReal (D3 φ x ^ 2)) + ((∫⁻ x, ENNReal.ofReal (D3 φ x ^ 2)) +
        ∫⁻ x, ENNReal.ofReal (D3 φ x ^ 2))) :=
      mul_le_mul_right (add_le_add h0 (add_le_add (hb 0) (hb 1))) _
    _ = _ := by ring

end IGBlueprint.Lib.N59_2Fin
