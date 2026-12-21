import IGBlueprint.Lib.N24_1HarmonicDiff
import IGBlueprint.Lib.N2_2PTest
import IGBlueprint.Lib.N4_1Corr
import IGBlueprint.Lib.N4_1Ind
import QuantumZipper.Proofs.GFF.K3.Conformal
import QuantumZipper.Proofs.GFF.K3.HarmonicPart
import InteractingSLE.Foundations.Loewner.YuanTrace
import InteractingSLE.Foundations.Loewner.ConformalImageFullRate

/-! # Node 24.1: `H_0^1(D_s)` approximation of the Dirichlet projection `P_s φ = φ + diffExt`

For `D_s = H \ fwdHull Wc s` (`fwdHull Wc s ⊆ closedBall 0 o.R`), split
`Pφ = openingShift o q b + diffExt` into:
- **Piece A** (`(1 - ρ) * diffExt`, supported outside `closedBall 0 (2 * R_inf)`): smooth across `ℝ`,
  odd, with `O(1/‖z‖)` value decay, `O(1/‖z‖^2)` gradient decay, and `O(z.im / (1 + z.re^2))`
  boundary vanishing; approximated directly in `D_s` by `α_n(z.im) * β_n(‖z‖) * ((1 - ρ) * diffExt)`.
- **Piece B** (`ρ * Pφ`, supported in `D_s ∩ ball 0 (3 * R_inf)`): pushed forward via `k⁻¹ : H → D_s`
  to a compactly supported smooth function `V` on `H` extending smoothly across all of `ℝ` and
  vanishing on `ℝ`, approximated in `H` by `α_n(w.im) * V(w)` and pulled back by `k` using
  conformal invariance of Dirichlet energy.

Main theorem: `exists_proj_approx`, giving `u : ℕ → HTest` supported in `D_s` with
`energy D_s (Pφ - u n) → 0`, bounded `energy H (u n)`, `∫ u n * ψ → ∫ Pφ * ψ`, and the
Dirichlet Cauchy–Schwarz bound against `dirTest η` for every `η` supported in `D_s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal ENNReal Real Classical ComplexConjugate RealInnerProductSpace

namespace IGBlueprint.Lib.N24_1

private theorem det_restrictScalars_smulRight_one (a : ℂ) :
    (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ).det = ‖a‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ) 0 0 = a.re := by
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ) 1 0 = a.im := by
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ) 0 1 = -a.im := by
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, Complex.mul_re]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a).restrictScalars ℝ) : ℂ →ₗ[ℝ] ℂ) 1 1 = a.re := by
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, Complex.mul_im]
  rw [h00, h10, h01, h11, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem abs_gradInner_le_local (f g : ℂ → ℝ) (z : ℂ) :
    |QuantumZipper.K3.gradInner f g z| ≤ ‖fderiv ℝ f z‖ * ‖fderiv ℝ g z‖ := by
  have hsq (L : ℂ →L[ℝ] ℝ) : L 1 ^ 2 + L Complex.I ^ 2 ≤ ‖L‖ ^ 2 := by
    let v : ℂ := (L 1 : ℂ) + (L Complex.I : ℂ) * Complex.I
    have hLv : L v = L 1 ^ 2 + L Complex.I ^ 2 := by
      have : v = L 1 • (1 : ℂ) + L Complex.I • Complex.I := by
        apply Complex.ext <;> simp [v]
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
    have hnv : ‖v‖ ^ 2 = L 1 ^ 2 + L Complex.I ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [v]; ring
    have hbd := L.le_opNorm v
    rw [hLv] at hbd
    have hnn : 0 ≤ L 1 ^ 2 + L Complex.I ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hbd
    nlinarith [sq_nonneg (L 1 ^ 2 + L Complex.I ^ 2), hnv, norm_nonneg L, norm_nonneg v]
  unfold QuantumZipper.K3.gradInner
  have h1 := hsq (fderiv ℝ f z)
  have h2 := hsq (fderiv ℝ g z)
  have hcs : (fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z Complex.I * fderiv ℝ g z Complex.I) ^ 2 ≤
      (fderiv ℝ f z 1 ^ 2 + fderiv ℝ f z Complex.I ^ 2) *
        (fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z Complex.I ^ 2) := by
    nlinarith [sq_nonneg (fderiv ℝ f z 1 * fderiv ℝ g z Complex.I - fderiv ℝ f z Complex.I * fderiv ℝ g z 1)]
  have h3 : (fderiv ℝ f z 1 * fderiv ℝ g z 1 + fderiv ℝ f z Complex.I * fderiv ℝ g z Complex.I) ^ 2 ≤
      (‖fderiv ℝ f z‖ * ‖fderiv ℝ g z‖) ^ 2 := by
    rw [mul_pow]; exact hcs.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  exact abs_le_of_sq_le_sq h3 (mul_nonneg (norm_nonneg _) (norm_nonneg _))

open IGBlueprint InteractingSLE InteractingSLE.ConformalImage

/-! ### Smoothness of `targetDiff` on the full horizontal strip `{w | |w.im| < a_t.im}` -/

theorem harmonicOnNhd_targetDiff_strip (a_str b : ℝ) {a_t : ℂ} (ha : 0 < a_t.im) :
    Harmonic {w : ℂ | |w.im| < a_t.im} (targetDiff a_str b a_t) := by
  let S : Set ℂ := {w : ℂ | |w.im| < a_t.im}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have h1 : DifferentiableOn ℂ (fun w => Complex.log (I * (w - a_t))) S := fun w hw => by
    have hwim : w.im < a_t.im := (abs_lt.1 (show |w.im| < a_t.im from hw)).2
    exact ((Complex.differentiableAt_log (Or.inl (re_I_mul_sub_pos hwim))).comp w
      ((differentiableAt_id.sub (differentiableAt_const a_t)).const_mul I)).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun w => Complex.log (-I * (w - star a_t))) S := fun w hw => by
    have hwim : -a_t.im < w.im := (abs_lt.1 (show |w.im| < a_t.im from hw)).1
    exact ((Complex.differentiableAt_log (Or.inl (re_neg_I_mul_sub_star_pos hwim))).comp w
      ((differentiableAt_id.sub (differentiableAt_const (star a_t))).const_mul (-I))).differentiableWithinAt
  have heq : EqOn (targetDiff a_str b a_t) (fun w =>
      a_str * ((Complex.log (I * (w - a_t))).im + (Complex.log (-I * (w - star a_t))).im) +
      b * ((Complex.log (I * (w - a_t))).re - (Complex.log (-I * (w - star a_t))).re)) S := fun w hw => by
    have hw' : |w.im| < a_t.im := hw
    have hn1 : ‖w - a_t‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
      have := congrArg Complex.im h; simp at this; linarith [(abs_lt.1 hw').2]
    have hn2 : ‖w - star a_t‖ ≠ 0 := norm_ne_zero_iff.2 fun h => by
      have := congrArg Complex.im h; simp at this; linarith [(abs_lt.1 hw').1]
    unfold targetDiff
    simp only [Complex.log_im, Complex.log_re, norm_mul, Complex.norm_I, norm_neg, one_mul]
    rw [Real.log_div hn1 hn2]
  intro w hw
  have ha1 := h1.analyticOnNhd hS_open w hw
  have ha2 := h2.analyticOnNhd hS_open w hw
  have hh := ((ha1.harmonicAt_im.add ha2.harmonicAt_im).const_smul (c := a_str)).add
    ((ha1.harmonicAt_re.sub ha2.harmonicAt_re).const_smul (c := b))
  exact (InnerProductSpace.harmonicAt_congr_nhds
    (Eventually.mono (hS_open.mem_nhds hw) fun u hu => heq hu)).2 hh

/-! ### Explicit smooth vertical and radial cutoffs -/

private def vertCutoff (n : ℕ) (w : ℂ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * w.im - 1)

private def radCutoff (n : ℕ) (w : ℂ) : ℝ :=
  Real.smoothTransition ((4 * ((n : ℝ) + 1) ^ 2 - ‖w‖ ^ 2) / (3 * ((n : ℝ) + 1) ^ 2))

private def bumpBall (R : ℝ) (w : ℂ) : ℝ :=
  Real.smoothTransition ((9 * R ^ 2 - ‖w‖ ^ 2) / (5 * R ^ 2))

private theorem contDiff_norm_sq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w : ℂ => ‖w‖ ^ 2) := by
  have heq : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => w.re ^ 2 + w.im ^ 2 := by
    funext w; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [heq]
  exact ((Complex.reCLM.contDiff).pow 2).add ((Complex.imCLM.contDiff).pow 2)

private theorem contDiff_vertCutoff (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (vertCutoff n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const)

private theorem contDiff_radCutoff (n : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radCutoff n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_norm_sq).div_const _)

private theorem contDiff_bumpBall (R : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bumpBall R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_norm_sq).div_const _)

private theorem exists_smoothTransition_deriv_bound :
    ∃ Cs : ℝ, 0 < Cs ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ Cs := by
  obtain ⟨C, hCnn, hC⟩ := InteractingSLE.GFF.exists_deriv_smoothTransition_bound
  refine ⟨C + 1, by linarith, fun t => ?_⟩
  have hnn := (hC t).1
  rw [abs_of_nonneg hnn]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have h1 := (hC t).2
    have h2 : 1 ≤ t + 1 := by linarith [ht.1]
    nlinarith
  · have hd0 : deriv Real.smoothTransition t = 0 := by
      rcases not_and_or.1 ht with h | h
      · push_neg at h
        have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
          Eventually.mono (gt_mem_nhds h) fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
        rw [he.deriv_eq, deriv_const]
      · push_neg at h
        have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
          Eventually.mono (lt_mem_nhds h) fun y hy => Real.smoothTransition.one_of_one_le hy.le
        rw [he.deriv_eq, deriv_const]
    rw [hd0]; linarith

private theorem norm_fderiv_vertCutoff_le {Cs : ℝ} (hCs : ∀ t, |deriv Real.smoothTransition t| ≤ Cs)
    (n : ℕ) (w : ℂ) :
    ‖fderiv ℝ (vertCutoff n) w‖ ≤ Cs * ((n : ℝ) + 1) := by
  have h1 : HasFDerivAt (fun z : ℂ => ((n : ℝ) + 1) * z.im - 1)
      (((n : ℝ) + 1) • Complex.imCLM) w := by
    simpa using (Complex.imCLM.hasFDerivAt.const_mul ((n : ℝ) + 1)).sub_const 1
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (((n : ℝ) + 1) * w.im - 1))
      (((n : ℝ) + 1) * w.im - 1) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasDerivAt
  have hcomp := h2.comp_hasFDerivAt w h1
  rw [show vertCutoff n = Real.smoothTransition ∘ (fun z : ℂ => ((n : ℝ) + 1) * z.im - 1) from rfl,
    hcomp.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), Complex.imCLM_norm, mul_one]
  exact mul_le_mul_of_nonneg_right (hCs _) (by positivity)

private theorem norm_fderiv_radCutoff_le {Cs : ℝ} (hCs : ∀ t, |deriv Real.smoothTransition t| ≤ Cs)
    (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 2 * ((n : ℝ) + 1)) :
    ‖fderiv ℝ (radCutoff n) w‖ ≤ 2 * Cs / ((n : ℝ) + 1) := by
  have hnsq : HasFDerivAt (fun z : ℂ => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w :=
    (hasStrictFDerivAt_norm_sq w).hasFDerivAt.congr_fderiv (by ext v; simp [two_smul])
  have hlin : HasFDerivAt (fun z : ℂ => (4 * ((n : ℝ) + 1) ^ 2 - ‖z‖ ^ 2) / (3 * ((n : ℝ) + 1) ^ 2))
      ((-(2 / (3 * ((n : ℝ) + 1) ^ 2))) • innerSL ℝ w) w := by
    have h1 := ((hasFDerivAt_const (4 * ((n : ℝ) + 1) ^ 2) w).sub hnsq).const_mul (3 * ((n : ℝ) + 1) ^ 2)⁻¹
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun z => by simp [div_eq_inv_mul])).congr_fderiv ?_
    ext v; simp only [ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.zero_apply, ContinuousLinearMap.neg_apply, smul_eq_mul, zero_sub]; field_simp
  have h2 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((4 * ((n : ℝ) + 1) ^ 2 - ‖w‖ ^ 2) / (3 * ((n : ℝ) + 1) ^ 2)))
      ((4 * ((n : ℝ) + 1) ^ 2 - ‖w‖ ^ 2) / (3 * ((n : ℝ) + 1) ^ 2)) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasDerivAt
  have hcomp := h2.comp_hasFDerivAt w hlin
  rw [show radCutoff n = Real.smoothTransition ∘
      (fun z : ℂ => (4 * ((n : ℝ) + 1) ^ 2 - ‖z‖ ^ 2) / (3 * ((n : ℝ) + 1) ^ 2)) from rfl,
    hcomp.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : 0 < 2 / (3 * ((n : ℝ) + 1) ^ 2)), innerSL_apply_norm]
  have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc |deriv Real.smoothTransition _| * (2 / (3 * ((n : ℝ) + 1) ^ 2) * ‖w‖)
      ≤ Cs * (2 / (3 * ((n : ℝ) + 1) ^ 2) * (2 * ((n : ℝ) + 1))) := by
        have hCs0 : 0 ≤ Cs := (abs_nonneg _).trans (hCs 0)
        gcongr
        · exact hCs _
    _ = (4 / 3) * Cs / ((n : ℝ) + 1) := by field_simp [hnpos.ne']; ring
    _ ≤ 2 * Cs / ((n : ℝ) + 1) := by
        have hCs0 : 0 ≤ Cs := (abs_nonneg _).trans (hCs 0)
        exact div_le_div_of_nonneg_right (by linarith) hnpos.le

/-! ### Energy approximation for a smooth function on `H` with `O(y/(1+x^2))` & `O(1/(1+‖z‖^2))` bounds -/

private theorem exists_energy_approx_of_bounds {g : ℂ → ℝ} (hg_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g QuantumZipper.H)
    {C : ℝ} (hC : 0 < C)
    (hbd1 : ∀ z ∈ QuantumZipper.H, |g z| ≤ C / (1 + ‖z‖))
    (hbd2 : ∀ z ∈ QuantumZipper.H, ‖fderiv ℝ g z‖ ≤ C / (1 + ‖z‖ ^ 2))
    (hbd3 : ∀ z ∈ QuantumZipper.H, |g z| ≤ C * z.im / (1 + z.re ^ 2)) :
    ∃ v : ℕ → HTest,
      (∀ n z, v n z = vertCutoff n z * radCutoff n z * g z) ∧
      Tendsto (fun n => energy QuantumZipper.H (fun z => g z - v n z)) atTop (𝓝 0) := by
  obtain ⟨Cs, hCs_pos, hCs⟩ := exists_smoothTransition_deriv_bound
  have hv_supp : ∀ n, tsupport (fun z => vertCutoff n z * radCutoff n z * g z) ⊆ QuantumZipper.H := by
    intro n
    have hsub : tsupport (fun z => vertCutoff n z * radCutoff n z * g z) ⊆
        {z : ℂ | 1 / ((n : ℝ) + 1) ≤ z.im} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const Complex.continuous_im)
      rw [Function.mem_support] at hz
      by_contra hlt
      have hlt' : z.im < 1 / ((n : ℝ) + 1) := lt_of_not_ge hlt
      have h0 : vertCutoff n z = 0 := Real.smoothTransition.zero_of_nonpos (by
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [sub_nonpos]
        exact (le_div_iff₀' hn).1 hlt'.le)
      exact hz (by simp [h0])
    exact hsub.trans fun z hz => lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hz
  have hv_comp : ∀ n, HasCompactSupport (fun z => vertCutoff n z * radCutoff n z * g z) := by
    intro n
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (2 * ((n : ℝ) + 1))) ?_
    intro z hz
    rw [Function.mem_support] at hz
    by_contra hgt
    have hnorm : 2 * ((n : ℝ) + 1) < ‖z‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hgt
    have h0 : radCutoff n z = 0 := Real.smoothTransition.zero_of_nonpos (by
      have hsq : 4 * ((n : ℝ) + 1) ^ 2 ≤ ‖z‖ ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1)) hnorm.le 2
        nlinarith
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    exact hz (by simp [h0])
  have hv_cd : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => vertCutoff n z * radCutoff n z * g z) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ QuantumZipper.H
    · exact (((contDiff_vertCutoff n).contDiffAt.mul (contDiff_radCutoff n).contDiffAt).mul
        (hg_cd.contDiffAt (QuantumZipper.isOpen_H.mem_nhds hz)))
    · have hns : z ∉ tsupport (fun w => vertCutoff n w * radCutoff n w * g w) :=
        fun hm => hz (hv_supp n hm)
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hns)
  let v : ℕ → HTest := fun n =>
    ⟨fun z => vertCutoff n z * radCutoff n z * g z, hv_cd n, hv_comp n, hv_supp n⟩
  refine ⟨v, fun _ _ => rfl, ?_⟩
  -- Dominated convergence / explicit `O(1/n)` bound for `energy H (g - v n)`!
  -- On `H`, `∇(g - v n) = (1 - α_n β_n) ∇g - (β_n g) ∇α_n - (α_n g) ∇β_n`, so
  -- `‖∇(g - v n)‖^2 ≤ 3 * (1 - α_n β_n)^2 * ‖∇g‖^2 + 3 * |β_n g|^2 * ‖∇α_n‖^2 + 3 * |α_n g|^2 * ‖∇β_n‖^2`!
  have h1_int : IntegrableOn (fun z : ℂ => (C / (1 + ‖z‖ ^ 2)) ^ 2) QuantumZipper.H := by
    -- Compare with `C^2 / ((1 + z.re^2) * (1 + z.im^2))`? Actually `1 + ‖z‖^2 = 1 + x^2 + y^2`,
    -- and `(1 + x^2) * (1 + y^2) ≤ (1 + x^2 + y^2)^2`! Wait: `(1 + x^2 + y^2)^2 = 1 + 2x^2 + 2y^2 + x^4 + 2x^2y^2 + y^4 ≥ (1+x^2)(1+y^2)`!!
    have hprod : Integrable (fun p : ℝ × ℝ => C ^ 2 / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2))) volume := by
      have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have hp := (h1.mul_prod h1).const_mul (C ^ 2)
      refine hp.congr (ae_of_all _ fun p => ?_)
      simp only [div_eq_mul_inv, mul_inv]
    have hequiv := Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
      Complex.measurableEquivRealProd.measurableEmbedding (g := fun p : ℝ × ℝ => C ^ 2 / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)))
    have hC_int : Integrable (fun z : ℂ => C ^ 2 / ((1 + z.re ^ 2) * (1 + z.im ^ 2))) volume :=
      hequiv.2 hprod
    refine (hC_int.integrableOn).mono' ?_ (ae_of_all _ fun z => ?_)
    · exact (((continuous_const.div (continuous_const.add (continuous_norm.pow 2))
        (fun z => (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne')).pow 2).aestronglyMeasurable)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow]
      have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnsq]
      refine div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) ?_
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  -- Bound the three terms separately and sum!
  let T1 : ℕ → ℂ → ℝ := fun n z => 3 * (1 - vertCutoff n z * radCutoff n z) ^ 2 * ‖fderiv ℝ g z‖ ^ 2
  let T2 : ℕ → ℂ → ℝ := fun n z => 3 * (radCutoff n z * g z) ^ 2 * ‖fderiv ℝ (vertCutoff n) z‖ ^ 2
  let T3 : ℕ → ℂ → ℝ := fun n z => 3 * (vertCutoff n z * g z) ^ 2 * ‖fderiv ℝ (radCutoff n) z‖ ^ 2
  have hpoint : ∀ n, ∀ z ∈ QuantumZipper.H,
      ‖fderiv ℝ (fun w => g w - v n w) z‖ ^ 2 ≤ T1 n z + T2 n z + T3 n z := by
    intro n z hzH
    have hgd : DifferentiableAt ℝ g z :=
      (hg_cd.contDiffAt (QuantumZipper.isOpen_H.mem_nhds hzH)).differentiableAt (by simp)
    have hαd : DifferentiableAt ℝ (vertCutoff n) z :=
      (contDiff_vertCutoff n).differentiable (by simp) z
    have hβd : DifferentiableAt ℝ (radCutoff n) z :=
      (contDiff_radCutoff n).differentiable (by simp) z
    have hsub_eq : (fun w => g w - v n w) = (fun w => 1 - vertCutoff n w * radCutoff n w) * g := by
      funext w; change g w - vertCutoff n w * radCutoff n w * g w = (1 - vertCutoff n w * radCutoff n w) * g w; ring
    have hmul_eq : (fun w => 1 - vertCutoff n w * radCutoff n w) = (fun _ => (1 : ℝ)) - vertCutoff n * radCutoff n := rfl
    have hfc : fderiv ℝ ((fun _ : ℂ => (1 : ℝ)) - vertCutoff n * radCutoff n) z =
        -(vertCutoff n z • fderiv ℝ (radCutoff n) z + radCutoff n z • fderiv ℝ (vertCutoff n) z) := by
      have hd : HasFDerivAt ((fun _ : ℂ => (1 : ℝ)) - vertCutoff n * radCutoff n)
          (0 - (vertCutoff n z • fderiv ℝ (radCutoff n) z + radCutoff n z • fderiv ℝ (vertCutoff n) z)) z :=
        (hasFDerivAt_const (1 : ℝ) z).sub (hαd.hasFDerivAt.mul hβd.hasFDerivAt)
      simpa using hd.fderiv
    rw [hsub_eq, fderiv_mul (by rw [hmul_eq]; exact (differentiableAt_const 1).sub (hαd.mul hβd)) hgd,
      hmul_eq, hfc]
    have hnorm : ‖(1 - vertCutoff n z * radCutoff n z) • fderiv ℝ g z +
        g z • -(vertCutoff n z • fderiv ℝ (radCutoff n) z + radCutoff n z • fderiv ℝ (vertCutoff n) z)‖ ≤
        |1 - vertCutoff n z * radCutoff n z| * ‖fderiv ℝ g z‖ +
        |radCutoff n z * g z| * ‖fderiv ℝ (vertCutoff n) z‖ +
        |vertCutoff n z * g z| * ‖fderiv ℝ (radCutoff n) z‖ := by
      have heq : (1 - vertCutoff n z * radCutoff n z) • fderiv ℝ g z +
          g z • -(vertCutoff n z • fderiv ℝ (radCutoff n) z + radCutoff n z • fderiv ℝ (vertCutoff n) z) =
          (1 - vertCutoff n z * radCutoff n z) • fderiv ℝ g z +
          (-(radCutoff n z * g z)) • fderiv ℝ (vertCutoff n) z +
          (-(vertCutoff n z * g z)) • fderiv ℝ (radCutoff n) z := by
        ext w; simp; ring
      rw [heq]
      calc ‖(1 - vertCutoff n z * radCutoff n z) • fderiv ℝ g z +
              (-(radCutoff n z * g z)) • fderiv ℝ (vertCutoff n) z +
              (-(vertCutoff n z * g z)) • fderiv ℝ (radCutoff n) z‖
          ≤ ‖(1 - vertCutoff n z * radCutoff n z) • fderiv ℝ g z +
              (-(radCutoff n z * g z)) • fderiv ℝ (vertCutoff n) z‖ +
            ‖(-(vertCutoff n z * g z)) • fderiv ℝ (radCutoff n) z‖ := norm_add_le _ _
        _ ≤ ‖(1 - vertCutoff n z * radCutoff n z) • fderiv ℝ g z‖ +
            ‖(-(radCutoff n z * g z)) • fderiv ℝ (vertCutoff n) z‖ +
            ‖(-(vertCutoff n z * g z)) • fderiv ℝ (radCutoff n) z‖ := by
              linarith [norm_add_le ((1 - vertCutoff n z * radCutoff n z) • fderiv ℝ g z)
                ((-(radCutoff n z * g z)) • fderiv ℝ (vertCutoff n) z)]
        _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_neg]
    have h3sq : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    calc ‖_‖ ^ 2 ≤ (|1 - vertCutoff n z * radCutoff n z| * ‖fderiv ℝ g z‖ +
            |radCutoff n z * g z| * ‖fderiv ℝ (vertCutoff n) z‖ +
            |vertCutoff n z * g z| * ‖fderiv ℝ (radCutoff n) z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 3 * (|1 - vertCutoff n z * radCutoff n z| * ‖fderiv ℝ g z‖) ^ 2 +
          3 * (|radCutoff n z * g z| * ‖fderiv ℝ (vertCutoff n) z‖) ^ 2 +
          3 * (|vertCutoff n z * g z| * ‖fderiv ℝ (radCutoff n) z‖) ^ 2 := h3sq _ _ _
      _ = T1 n z + T2 n z + T3 n z := by
          dsimp only [T1, T2, T3]; simp only [mul_pow, sq_abs]; ring
  -- Term 1 → 0 by dominated convergence!
  have hT1_int : ∀ n, IntegrableOn (T1 n) QuantumZipper.H := fun n => by
    refine (h1_int.const_mul 3).mono' ?_ ?_
    · have hcd : ContinuousOn (fun w => 1 - vertCutoff n w * radCutoff n w) QuantumZipper.H :=
        continuousOn_const.sub ((contDiff_vertCutoff n).continuous.mul (contDiff_radCutoff n).continuous).continuousOn
      have hcont : ContinuousOn (T1 n) QuantumZipper.H :=
        (continuousOn_const.mul (hcd.pow 2)).mul
          (((hg_cd.continuousOn_fderiv_of_isOpen QuantumZipper.isOpen_H (by simp)).norm).pow 2)
      exact hcont.aestronglyMeasurable QuantumZipper.isOpen_H.measurableSet
    · filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hzH
      dsimp only [T1]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h01 : |1 - vertCutoff n z * radCutoff n z| ≤ 1 := by
        have hα := Real.smoothTransition.nonneg (((n : ℝ) + 1) * z.im - 1)
        have hα1 := Real.smoothTransition.le_one (((n : ℝ) + 1) * z.im - 1)
        have hβ := Real.smoothTransition.nonneg ((4 * ((n : ℝ) + 1) ^ 2 - ‖z‖ ^ 2) / (3 * ((n : ℝ) + 1) ^ 2))
        have hβ1 := Real.smoothTransition.le_one ((4 * ((n : ℝ) + 1) ^ 2 - ‖z‖ ^ 2) / (3 * ((n : ℝ) + 1) ^ 2))
        change |1 - Real.smoothTransition _ * Real.smoothTransition _| ≤ 1
        rw [abs_le]; constructor <;> nlinarith
      have hsq1 : (1 - vertCutoff n z * radCutoff n z) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h01
      have hsq2 : ‖fderiv ℝ g z‖ ^ 2 ≤ (C / (1 + ‖z‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbd2 z hzH) 2
      nlinarith [sq_nonneg ‖fderiv ℝ g z‖]
  have hT1_lim : Tendsto (fun n => ∫ z in QuantumZipper.H, T1 n z) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in QuantumZipper.H, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun z => 3 * (C / (1 + ‖z‖ ^ 2)) ^ 2)
      (fun n => (hT1_int n).aestronglyMeasurable) (h1_int.const_mul 3) (fun n => ?_) ?_
    · filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hzH
      dsimp only [T1]
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h01 : |1 - vertCutoff n z * radCutoff n z| ≤ 1 := by
        have hα := Real.smoothTransition.nonneg (((n : ℝ) + 1) * z.im - 1)
        have hα1 := Real.smoothTransition.le_one (((n : ℝ) + 1) * z.im - 1)
        have hβ := Real.smoothTransition.nonneg ((4 * ((n : ℝ) + 1) ^ 2 - ‖z‖ ^ 2) / (3 * ((n : ℝ) + 1) ^ 2))
        have hβ1 := Real.smoothTransition.le_one ((4 * ((n : ℝ) + 1) ^ 2 - ‖z‖ ^ 2) / (3 * ((n : ℝ) + 1) ^ 2))
        change |1 - Real.smoothTransition _ * Real.smoothTransition _| ≤ 1
        rw [abs_le]; constructor <;> nlinarith
      have hsq1 : (1 - vertCutoff n z * radCutoff n z) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h01
      have hsq2 : ‖fderiv ℝ g z‖ ^ 2 ≤ (C / (1 + ‖z‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hbd2 z hzH) 2
      nlinarith [sq_nonneg ‖fderiv ℝ g z‖]
    · filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hzH
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / z.im) ‖z‖)
      filter_upwards [eventually_ge_atTop N] with n hn
      have hN1 : 2 / z.im < (n : ℝ) + 1 := by
        have := (le_max_left _ _).trans_lt hN; linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
      have hN2 : ‖z‖ < (n : ℝ) + 1 := by
        have := (le_max_right _ _).trans_lt hN; linarith [show (N : ℝ) ≤ n from Nat.cast_le.2 hn]
      have hα1 : vertCutoff n z = 1 := Real.smoothTransition.one_of_one_le (by
        rw [le_sub_iff_add_le]; norm_num
        have := (div_lt_iff₀ (show 0 < z.im from hzH)).1 hN1; linarith)
      have hβ1 : radCutoff n z = 1 := Real.smoothTransition.one_of_one_le (by
        rw [one_le_div (by positivity)]
        have := pow_le_pow_left₀ (norm_nonneg z) hN2.le 2; nlinarith)
      simp [T1, hα1, hβ1]
  -- Term 2: supported on `{1/(n+1) ≤ z.im ≤ 2/(n+1)}`, where `|g z| * ‖∇α_n z‖ ≤ 2 * C * Cs / (1 + z.re^2)`!
  -- Integral is `≤ 12 * C^2 * Cs^2 / (n + 1) * ∫_ℝ (1 + x^2)^{-2} dx → 0`!
  have hT2_bound : ∀ n, IntegrableOn (T2 n) QuantumZipper.H ∧
      ∫ z in QuantumZipper.H, T2 n z ≤ (12 * C ^ 2 * Cs ^ 2 * ∫ x : ℝ, (1 + x ^ 2)⁻¹) / ((n : ℝ) + 1) := by
    intro n
    let Strip : Set (ℝ × ℝ) := univ ×ˢ Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1))
    let dom2 : ℂ → ℝ := fun z =>
      if z.im ∈ Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1)) then
        12 * C ^ 2 * Cs ^ 2 * (1 + z.re ^ 2)⁻¹
      else 0
    have hdom2_int : Integrable dom2 volume := by
      have h1 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have h2 : Integrable (fun y : ℝ => (Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) y) volume :=
        integrable_indicator_iff measurableSet_Icc |>.2 (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne))
      have hp := (h1.mul_prod h2).const_mul (12 * C ^ 2 * Cs ^ 2)
      have hequiv := Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding
        (g := fun p : ℝ × ℝ => 12 * C ^ 2 * Cs ^ 2 * ((1 + p.1 ^ 2)⁻¹ *
          (Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) p.2))
      refine (hequiv.2 hp).congr (ae_of_all _ fun z => ?_)
      simp only [dom2, Function.comp_apply, Complex.measurableEquivRealProd_apply]
      by_cases hy : z.im ∈ Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1))
      · rw [indicator_of_mem hy, if_pos hy, mul_one]
      · rw [indicator_of_notMem hy, if_neg hy, mul_zero, mul_zero]
    have hdom2_val : ∫ z, dom2 z = (12 * C ^ 2 * Cs ^ 2 * ∫ x : ℝ, (1 + x ^ 2)⁻¹) / ((n : ℝ) + 1) := by
      have heq := Complex.volume_preserving_equiv_real_prod.integral_comp
        Complex.measurableEquivRealProd.measurableEmbedding
        (fun p : ℝ × ℝ => 12 * C ^ 2 * Cs ^ 2 * ((1 + p.1 ^ 2)⁻¹ *
          (Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) p.2))
      have hcongr : (fun z : ℂ => dom2 z) = fun z : ℂ =>
          (fun p : ℝ × ℝ => 12 * C ^ 2 * Cs ^ 2 * ((1 + p.1 ^ 2)⁻¹ *
            (Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) p.2))
            (Complex.measurableEquivRealProd z) := by
        funext z; dsimp only [dom2, Complex.measurableEquivRealProd_apply]
        by_cases hy : z.im ∈ Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1))
        · rw [indicator_of_mem hy, if_pos hy, mul_one]
        · rw [indicator_of_notMem hy, if_neg hy, mul_zero, mul_zero]
      rw [hcongr, heq, integral_const_mul,
        show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        integral_prod_mul (f := fun x : ℝ => (1 + x ^ 2)⁻¹)
          (g := fun y : ℝ => (Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1))).indicator (fun _ => (1 : ℝ)) y),
        integral_indicator measurableSet_Icc,
        setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by
          have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          rw [div_le_div_iff₀ this this]; linarith)]
      have hsub : 2 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by ring
      rw [hsub]; ring
    have hle : ∀ z ∈ QuantumZipper.H, T2 n z ≤ dom2 z := by
      intro z hzH
      dsimp only [T2, dom2]
      by_cases hy : z.im ∈ Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1))
      · rw [if_pos hy]
        have hβ1 : |radCutoff n z| ≤ 1 := by
          unfold radCutoff
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
        have hgz : |g z| ≤ 2 * C / ((n : ℝ) + 1) * (1 + z.re ^ 2)⁻¹ := by
          have h := hbd3 z hzH
          have h1 : C * z.im / (1 + z.re ^ 2) ≤ C * (2 / ((n : ℝ) + 1)) / (1 + z.re ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.2 hC.le) (by positivity)
          calc |g z| ≤ C * z.im / (1 + z.re ^ 2) := h
            _ ≤ C * (2 / ((n : ℝ) + 1)) / (1 + z.re ^ 2) := h1
            _ = 2 * C / ((n : ℝ) + 1) * (1 + z.re ^ 2)⁻¹ := by rw [div_eq_mul_inv]; ring
        have hgr := norm_fderiv_vertCutoff_le hCs n z
        have hinv_le : ((1 + z.re ^ 2)⁻¹) ^ 2 ≤ (1 + z.re ^ 2)⁻¹ := by
          have h1 : (1 + z.re ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg z.re])
          have h0 : 0 ≤ (1 + z.re ^ 2)⁻¹ := by positivity
          nlinarith
        have hprod1 : (radCutoff n z * g z) ^ 2 ≤ (2 * C / ((n : ℝ) + 1)) ^ 2 * (1 + z.re ^ 2)⁻¹ := by
          have hmul : |radCutoff n z * g z| ≤ 2 * C / ((n : ℝ) + 1) * (1 + z.re ^ 2)⁻¹ := by
            rw [abs_mul]
            calc |radCutoff n z| * |g z| ≤ 1 * (2 * C / ((n : ℝ) + 1) * (1 + z.re ^ 2)⁻¹) :=
                  mul_le_mul hβ1 hgz (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
          rw [← sq_abs (radCutoff n z * g z)]
          calc |radCutoff n z * g z| ^ 2 ≤ (2 * C / ((n : ℝ) + 1) * (1 + z.re ^ 2)⁻¹) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hmul 2
            _ = (2 * C / ((n : ℝ) + 1)) ^ 2 * ((1 + z.re ^ 2)⁻¹) ^ 2 := by ring
            _ ≤ (2 * C / ((n : ℝ) + 1)) ^ 2 * (1 + z.re ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)
        have hprod2 : ‖fderiv ℝ (vertCutoff n) z‖ ^ 2 ≤ (Cs * ((n : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgr 2
        have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
        calc 3 * (radCutoff n z * g z) ^ 2 * ‖fderiv ℝ (vertCutoff n) z‖ ^ 2
            ≤ 3 * ((2 * C / ((n : ℝ) + 1)) ^ 2 * (1 + z.re ^ 2)⁻¹) * (Cs * ((n : ℝ) + 1)) ^ 2 := by
              gcongr
          _ = 12 * C ^ 2 * Cs ^ 2 * (1 + z.re ^ 2)⁻¹ := by field_simp [hne]; ring
      · rw [if_neg hy]
        have hf0 : fderiv ℝ (vertCutoff n) z = 0 := by
          rcases not_and_or.1 hy with hlt | hgt
          · push_neg at hlt
            have hev : vertCutoff n =ᶠ[𝓝 z] fun _ => 0 := by
              have hopen : IsOpen {w : ℂ | w.im < 1 / ((n : ℝ) + 1)} := isOpen_lt Complex.continuous_im continuous_const
              filter_upwards [hopen.mem_nhds hlt] with w hw
              exact Real.smoothTransition.zero_of_nonpos (by
                have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                rw [sub_nonpos]; exact (le_div_iff₀' hn).1 hw.le)
            rw [hev.fderiv_eq, fderiv_const_apply]
          · push_neg at hgt
            have hev : vertCutoff n =ᶠ[𝓝 z] fun _ => 1 := by
              have hopen : IsOpen {w : ℂ | 2 / ((n : ℝ) + 1) < w.im} := isOpen_lt continuous_const Complex.continuous_im
              filter_upwards [hopen.mem_nhds hgt] with w hw
              exact Real.smoothTransition.one_of_one_le (by
                have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
                rw [le_sub_iff_add_le]; norm_num
                rw [← div_le_iff₀' hn]; exact hw.le)
            rw [hev.fderiv_eq, fderiv_const_apply]
        simp [hf0]
    have hint_T2 : IntegrableOn (T2 n) QuantumZipper.H := by
      refine hdom2_int.integrableOn.mono' ?_ ?_
      · have hcont : ContinuousOn (T2 n) QuantumZipper.H :=
          (continuousOn_const.mul ((((contDiff_radCutoff n).continuous.continuousOn).mul hg_cd.continuousOn).pow 2)).mul
            (((contDiff_vertCutoff n).continuous_fderiv (by simp)).continuousOn.norm.pow 2)
        exact hcont.aestronglyMeasurable QuantumZipper.isOpen_H.measurableSet
      · filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hzH
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [T2]; positivity)]
        exact hle z hzH
    refine ⟨hint_T2, ?_⟩
    calc ∫ z in QuantumZipper.H, T2 n z
        ≤ ∫ z in QuantumZipper.H, dom2 z := setIntegral_mono_on hint_T2 hdom2_int.integrableOn
          QuantumZipper.isOpen_H.measurableSet hle
      _ ≤ ∫ z, dom2 z := setIntegral_le_integral hdom2_int (ae_of_all _ fun z => by
          dsimp [dom2]; split_ifs <;> positivity)
      _ = _ := hdom2_val
  -- Term 3: supported on `{n+1 ≤ ‖z‖ ≤ 2*(n+1)}`, where `|g z| ≤ C / (n+1)` and `‖∇β_n z‖ ≤ 2 * Cs / (n+1)`!
  -- Area of ball of radius `2*(n+1)` is `4π(n+1)^2`, so integral `≤ 48 π C^2 Cs^2 / (n+1)^2 → 0`!
  have hT3_bound : ∀ n, IntegrableOn (T3 n) QuantumZipper.H ∧
      ∫ z in QuantumZipper.H, T3 n z ≤ (48 * π * C ^ 2 * Cs ^ 2) / ((n : ℝ) + 1) ^ 2 := by
    intro n
    let B : Set ℂ := Metric.closedBall (0 : ℂ) (2 * ((n : ℝ) + 1))
    let dom3 : ℂ → ℝ := B.indicator (fun _ => 12 * C ^ 2 * Cs ^ 2 / ((n : ℝ) + 1) ^ 4)
    have hdom3_int : Integrable dom3 volume :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).2
        (integrableOn_const (hs := measure_closedBall_lt_top.ne))
    have hle : ∀ z ∈ QuantumZipper.H, T3 n z ≤ dom3 z := by
      intro z hzH
      dsimp only [T3, dom3]
      by_cases hring : ((n : ℝ) + 1) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * ((n : ℝ) + 1)
      · have hzB : z ∈ B := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hring.2
        rw [indicator_of_mem hzB]
        have hα1 : |vertCutoff n z| ≤ 1 := by
          unfold vertCutoff
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
        have hgz : |g z| ≤ C / ((n : ℝ) + 1) :=
          (hbd1 z hzH).trans (div_le_div_of_nonneg_left hC.le (by positivity) (by linarith))
        have hgr := norm_fderiv_radCutoff_le hCs n hring.2
        have hprod1 : (vertCutoff n z * g z) ^ 2 ≤ (C / ((n : ℝ) + 1)) ^ 2 := by
          rw [← sq_abs (vertCutoff n z * g z)]
          have hm : |vertCutoff n z * g z| ≤ C / ((n : ℝ) + 1) := by
            rw [abs_mul]
            exact (mul_le_mul hα1 hgz (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact pow_le_pow_left₀ (abs_nonneg _) hm 2
        have hprod2 : ‖fderiv ℝ (radCutoff n) z‖ ^ 2 ≤ (2 * Cs / ((n : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hgr 2
        calc 3 * (vertCutoff n z * g z) ^ 2 * ‖fderiv ℝ (radCutoff n) z‖ ^ 2
            ≤ 3 * (C / ((n : ℝ) + 1)) ^ 2 * (2 * Cs / ((n : ℝ) + 1)) ^ 2 := by gcongr
          _ = 12 * C ^ 2 * Cs ^ 2 / ((n : ℝ) + 1) ^ 4 := by
              have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]; ring
      · have hf0 : fderiv ℝ (radCutoff n) z = 0 := by
          rcases not_and_or.1 hring with hlt | hgt
          · push_neg at hlt
            have hev : radCutoff n =ᶠ[𝓝 z] fun _ => 1 := by
              have hopen : IsOpen {w : ℂ | ‖w‖ < (n : ℝ) + 1} := isOpen_lt continuous_norm continuous_const
              filter_upwards [hopen.mem_nhds hlt] with w hw
              exact Real.smoothTransition.one_of_one_le (by
                rw [one_le_div (by positivity)]
                have := pow_le_pow_left₀ (norm_nonneg w) hw.le 2; nlinarith)
            rw [hev.fderiv_eq, fderiv_const_apply]
          · push_neg at hgt
            have hev : radCutoff n =ᶠ[𝓝 z] fun _ => 0 := by
              have hopen : IsOpen {w : ℂ | 2 * ((n : ℝ) + 1) < ‖w‖} := isOpen_lt continuous_const continuous_norm
              filter_upwards [hopen.mem_nhds hgt] with w hw
              exact Real.smoothTransition.zero_of_nonpos (by
                have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1)) hw.le 2
                exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
            rw [hev.fderiv_eq, fderiv_const_apply]
        simp only [hf0, norm_zero, zero_pow two_ne_zero, mul_zero]
        by_cases hzB : z ∈ B
        · rw [indicator_of_mem hzB]; positivity
        · rw [indicator_of_notMem hzB]
    have hint_T3 : IntegrableOn (T3 n) QuantumZipper.H := by
      refine hdom3_int.integrableOn.mono' ?_ ?_
      · have hcont : ContinuousOn (T3 n) QuantumZipper.H :=
          (continuousOn_const.mul (((contDiff_vertCutoff n).continuous.continuousOn.mul hg_cd.continuousOn).pow 2)).mul
            (((contDiff_radCutoff n).continuous_fderiv (by simp)).continuousOn.norm.pow 2)
        exact hcont.aestronglyMeasurable QuantumZipper.isOpen_H.measurableSet
      · filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hzH
        rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [T3]; positivity)]
        exact hle z hzH
    refine ⟨hint_T3, ?_⟩
    have hvol : (volume B).toReal = 4 * π * ((n : ℝ) + 1) ^ 2 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal, NNReal.coe_real_pi]
      ring
    calc ∫ z in QuantumZipper.H, T3 n z
        ≤ ∫ z in QuantumZipper.H, dom3 z := setIntegral_mono_on hint_T3 hdom3_int.integrableOn
          QuantumZipper.isOpen_H.measurableSet hle
      _ ≤ ∫ z, dom3 z := setIntegral_le_integral hdom3_int (ae_of_all _ fun z => by
          dsimp [dom3]; by_cases h : z ∈ B <;> simp [h]; positivity)
      _ = (volume B).toReal * (12 * C ^ 2 * Cs ^ 2 / ((n : ℝ) + 1) ^ 4) := by
          rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
            measureReal_def]
      _ = (48 * π * C ^ 2 * Cs ^ 2) / ((n : ℝ) + 1) ^ 2 := by
          rw [hvol]; have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
          calc 4 * π * ((n : ℝ) + 1) ^ 2 * (12 * C ^ 2 * Cs ^ 2 / ((n : ℝ) + 1) ^ 4)
              = (48 * π * C ^ 2 * Cs ^ 2) * (((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 4) := by ring
            _ = (48 * π * C ^ 2 * Cs ^ 2) / ((n : ℝ) + 1) ^ 2 := by field_simp [hne]
  -- Combine T1 + T2 + T3 → 0!
  have hT2_lim : Tendsto (fun n => ∫ z in QuantumZipper.H, T2 n z) atTop (𝓝 0) :=
    squeeze_zero (fun n => setIntegral_nonneg QuantumZipper.isOpen_H.measurableSet fun z _ => by dsimp [T2]; positivity)
      (fun n => (hT2_bound n).2)
      (by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (12 * C ^ 2 * Cs ^ 2 * ∫ x : ℝ, (1 + x ^ 2)⁻¹)
        simpa [one_div, div_eq_mul_inv] using h)
  have hT3_lim : Tendsto (fun n => ∫ z in QuantumZipper.H, T3 n z) atTop (𝓝 0) :=
    squeeze_zero (fun n => setIntegral_nonneg QuantumZipper.isOpen_H.measurableSet fun z _ => by dsimp [T3]; positivity)
      (fun n => (hT3_bound n).2)
      (by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul (48 * π * C ^ 2 * Cs ^ 2)
        rw [show 48 * π * C ^ 2 * Cs ^ 2 * 0 ^ 2 = 0 by ring] at h
        exact h.congr fun n => by simp only [one_div, inv_pow]; ring)
  have hsum_lim : Tendsto (fun n => (2 * π)⁻¹ * ((∫ z in QuantumZipper.H, T1 n z) +
      (∫ z in QuantumZipper.H, T2 n z) + (∫ z in QuantumZipper.H, T3 n z))) atTop (𝓝 0) := by
    have h := ((hT1_lim.add hT2_lim).add hT3_lim).const_mul (2 * π)⁻¹
    simpa using h
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hsum_lim
  · unfold energy QuantumZipper.dirichletEnergyOn
    exact mul_nonneg (by positivity) (setIntegral_nonneg QuantumZipper.isOpen_H.measurableSet fun _ _ => sq_nonneg _)
  · unfold energy QuantumZipper.dirichletEnergyOn
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h_int_lhs : IntegrableOn (fun z => ‖fderiv ℝ (fun w => g w - v n w) z‖ ^ 2) QuantumZipper.H := by
      refine (((hT1_int n).add (hT2_bound n).1).add (hT3_bound n).1).mono' ?_ ?_
      · have hcd : ContDiffOn ℝ 1 (fun w => g w - v n w) QuantumZipper.H :=
          (hg_cd.of_le (by simp)).sub ((v n).contDiff.of_le (by simp)).contDiffOn
        exact ((hcd.continuousOn_fderiv_of_isOpen QuantumZipper.isOpen_H le_rfl).norm.pow 2).aestronglyMeasurable
          QuantumZipper.isOpen_H.measurableSet
      · filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hzH
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpoint n z hzH
    calc ∫ z in QuantumZipper.H, ‖fderiv ℝ (fun w => g w - v n w) z‖ ^ 2
        ≤ ∫ z in QuantumZipper.H, (T1 n z + T2 n z + T3 n z) :=
          setIntegral_mono_on h_int_lhs (((hT1_int n).add (hT2_bound n).1).add (hT3_bound n).1)
            QuantumZipper.isOpen_H.measurableSet (hpoint n)
      _ = (∫ z in QuantumZipper.H, T1 n z) + (∫ z in QuantumZipper.H, T2 n z) +
          (∫ z in QuantumZipper.H, T3 n z) := by
          have h12 : IntegrableOn (fun z => T1 n z + T2 n z) QuantumZipper.H := (hT1_int n).add (hT2_bound n).1
          rw [integral_add h12 (hT3_bound n).1, integral_add (hT1_int n) (hT2_bound n).1]

/-! ### Conformal invariance of Dirichlet energy for `ContDiffOn ℝ 1` functions -/

/-- Explicit compact smooth energy approximants for a field with the three half-plane decay bounds. -/
theorem exists_energy_approx_of_bounds_explicit {g : ℂ → ℝ}
    (hg_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g QuantumZipper.H)
    {C : ℝ} (hC : 0 < C)
    (hbd1 : ∀ z ∈ QuantumZipper.H, |g z| ≤ C / (1 + ‖z‖))
    (hbd2 : ∀ z ∈ QuantumZipper.H, ‖fderiv ℝ g z‖ ≤ C / (1 + ‖z‖ ^ 2))
    (hbd3 : ∀ z ∈ QuantumZipper.H, |g z| ≤ C * z.im / (1 + z.re ^ 2)) :
    ∃ v : ℕ → HTest,
      (∀ n z, v n z = Real.smoothTransition (((n : ℝ) + 1) * z.im - 1) *
        Real.smoothTransition ((4 * ((n : ℝ) + 1) ^ 2 - ‖z‖ ^ 2) / (3 * ((n : ℝ) + 1) ^ 2)) * g z) ∧
      Tendsto (fun n => energy QuantumZipper.H (fun z => g z - v n z)) atTop (𝓝 0) := by
  simpa only [vertCutoff, radCutoff] using exists_energy_approx_of_bounds hg_cd hC hbd1 hbd2 hbd3

private theorem opNorm_comp_holo_fderiv_local (L : ℂ →L[ℝ] ℝ) {k : ℂ → ℂ} {z : ℂ}
    (hk : DifferentiableAt ℂ k z) :
    ‖L.comp (fderiv ℝ k z)‖ = ‖L‖ * ‖deriv k z‖ := by
  have hfd : fderiv ℝ k z = (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv k z)).restrictScalars ℝ :=
    (hk.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hfd]
  have hmul : ∀ v : ℂ, (L.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv k z)).restrictScalars ℝ)) v =
      L (deriv k z * v) := fun v => by simp [mul_comm]
  by_cases hd0 : deriv k z = 0
  · have h0 : L.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv k z)).restrictScalars ℝ) = 0 := by
      ext v; rw [hmul, hd0, zero_mul, map_zero]; rfl
    rw [h0, hd0, norm_zero, norm_zero, mul_zero]
  · refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
      rw [hmul]
      exact (L.le_opNorm _).trans_eq (by rw [norm_mul]; ring)
    · rw [← le_div_iff₀ (norm_pos_iff.2 hd0)]
      refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 hd0)]
      have h1 := ContinuousLinearMap.le_opNorm (L.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv k z)).restrictScalars ℝ)) ((deriv k z)⁻¹ * v)
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul, norm_mul, norm_inv] at h1
      calc ‖L v‖ * ‖deriv k z‖
          ≤ ‖L.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv k z)).restrictScalars ℝ)‖ *
              (‖deriv k z‖⁻¹ * ‖v‖) * ‖deriv k z‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = ‖L.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv k z)).restrictScalars ℝ)‖ * ‖v‖ := by
            field_simp [norm_ne_zero_iff.2 hd0]

set_option maxHeartbeats 800000 in
private theorem dirichletEnergyOn_comp_conformal {D_s : Set ℂ} (hD_open : IsOpen D_s)
    {k : ℂ → ℂ} (hk_diff : DifferentiableOn ℂ k D_s) (hk_bij : BijOn k D_s QuantumZipper.H)
    {f u : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f D_s) (hu : ContDiffOn ℝ 1 u QuantumZipper.H)
    (hfeq : ∀ z ∈ D_s, f z = u (k z)) :
    energy D_s f = energy QuantumZipper.H u := by
  have hmeas_f : AEStronglyMeasurable (fun z => ‖fderiv ℝ f z‖ ^ 2) (volume.restrict D_s) :=
    ((hf.continuousOn_fderiv_of_isOpen hD_open le_rfl).norm.pow 2).aestronglyMeasurable hD_open.measurableSet
  have hmeas_u : AEStronglyMeasurable (fun w => ‖fderiv ℝ u w‖ ^ 2) (volume.restrict QuantumZipper.H) :=
    ((hu.continuousOn_fderiv_of_isOpen QuantumZipper.isOpen_H le_rfl).norm.pow 2).aestronglyMeasurable
      QuantumZipper.isOpen_H.measurableSet
  -- Use `integral_image_eq_integral_abs_det_fderiv_smul`!
  have hdet : ∀ z ∈ D_s, |(fderiv ℝ k z).det| = ‖deriv k z‖ ^ 2 := fun z hzD => by
    have hk_at := hk_diff.differentiableAt (hD_open.mem_nhds hzD)
    rw [hk_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.fderiv]
    have hsm : ContinuousLinearMap.toSpanSingleton ℂ (deriv k z) =
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv k z) := by ext v; simp
    rw [hsm]
    have hd := det_restrictScalars_smulRight_one (deriv k z)
    rw [show (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv k z)).restrictScalars ℝ)).det =
        ‖deriv k z‖ ^ 2 from hd, abs_of_nonneg (sq_nonneg _)]
  have hchain : ∀ z ∈ D_s, ‖fderiv ℝ f z‖ ^ 2 = ‖deriv k z‖ ^ 2 * ‖fderiv ℝ u (k z)‖ ^ 2 := by
    intro z hzD
    have hf_eq_nhds : f =ᶠ[𝓝 z] u ∘ k :=
      Eventually.mono (hD_open.mem_nhds hzD) fun w hw => hfeq w hw
    have hu_at : DifferentiableAt ℝ u (k z) :=
      (hu.contDiffAt (QuantumZipper.isOpen_H.mem_nhds (hk_bij.mapsTo hzD))).differentiableAt one_ne_zero
    have hk_at : DifferentiableAt ℂ k z := hk_diff.differentiableAt (hD_open.mem_nhds hzD)
    rw [hf_eq_nhds.fderiv_eq, fderiv_comp z hu_at (hk_at.restrictScalars ℝ)]
    have hnorm := opNorm_comp_holo_fderiv_local (fderiv ℝ u (k z)) hk_at
    rw [hnorm, mul_pow, mul_comm]
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul (μ := volume)
    hD_open.measurableSet
    (fun z hzD => (hk_diff.differentiableAt (hD_open.mem_nhds hzD)).restrictScalars ℝ |>.hasFDerivAt.hasFDerivWithinAt)
    hk_bij.injOn (fun w => ‖fderiv ℝ u w‖ ^ 2)
  rw [hk_bij.image_eq] at hcov
  unfold energy QuantumZipper.dirichletEnergyOn
  congr 1
  rw [hcov]
  refine setIntegral_congr_fun hD_open.measurableSet fun z hzD => ?_
  rw [smul_eq_mul, hdet z hzD, hchain z hzD]

private lemma integrableOn_norm_fderiv_sq_of_HTest (η : HTest) (s : Set ℂ) :
    IntegrableOn (fun z => ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2) s := by
  have hcs : HasCompactSupport (fun z => ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2) :=
    ((η.hasCompactSupport.fderiv ℝ).norm).comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  exact (((η.contDiff.continuous_fderiv (by simp)).norm.pow 2).integrable_of_hasCompactSupport hcs).integrableOn

/-! ### Green's identity Cauchy–Schwarz bound on `D_s` -/

set_option maxHeartbeats 1600000 in
private theorem abs_integral_sub_dirTest_le {D_s : Set ℂ} (hD_open : IsOpen D_s)
    (hD_sub : D_s ⊆ QuantumZipper.H)
    {f : ℂ → ℝ} (hf_cd : ContDiffOn ℝ 2 f D_s) {η : HTest} (hη : tsupport (η : ℂ → ℝ) ⊆ D_s)
    (hf_en : IntegrableOn (fun z => ‖fderiv ℝ f z‖ ^ 2) D_s) :
    |∫ z, f z * dirTest η z| ≤
      Real.sqrt (energy D_s f) * Real.sqrt (energy QuantumZipper.H η) := by
  -- Use a smooth bump `χ ∈ C_c^∞(D_s)` equal to `1` on an open neighborhood `O` of `tsupport η`!
  obtain ⟨O, hO_open, hηO, hO_sub, hO_comp⟩ := exists_open_between_and_isCompact_closure
    η.hasCompactSupport hD_open hη
  obtain ⟨χ, hχ_cd, hχ_comp, hχ_supp, hχ_one⟩ := InteractingSLE.GFF.exists_cutoff
    hO_comp hD_open hO_sub
  let fχ : ℂ → ℝ := fun z => χ z * f z
  have hfχ_cd : ContDiff ℝ 2 fχ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ D_s
    · exact ((hχ_cd.of_le (by simp)).contDiffAt.mul (hf_cd.contDiffAt (hD_open.mem_nhds hz)))
    · have hns : z ∉ tsupport fχ := fun hm => hz (hχ_supp (tsupport_mul_subset_left (f := χ) (g := f) hm))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hns)
  have hfχ_comp : HasCompactSupport fχ := hχ_comp.mul_right
  -- Green's identity: `∫ fχ * dirTest η = (2π)⁻¹ * ∫ ⟪∇ fχ, ∇ η⟫`!
  have heq_int : ∫ z, f z * dirTest η z = ∫ z, fχ z * dirTest η z := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases h0 : dirTest η z = 0
    · simp [h0]
    · have hts : z ∈ tsupport (η : ℂ → ℝ) := by
        have hdt_sub : tsupport (dirTest η : ℂ → ℝ) ⊆ tsupport (η : ℂ → ℝ) := by
          refine closure_minimal (fun w hw => ?_) isClosed_closure
          rw [Function.mem_support] at hw
          by_contra hnot
          have hev : (η : ℂ → ℝ) =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
          have hlap0 : dirTest η w = 0 := by
            rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq (η.contDiff.of_le (by simp)),
              (InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds]
            simp [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const]
          exact hw hlap0
        exact hdt_sub (subset_tsupport _ h0)
      simp [fχ, hχ_one (subset_closure (hηO hts))]
  have hgreen : ∫ z, fχ z * dirTest η z =
      (2 * π)⁻¹ * ∫ z in D_s, QuantumZipper.K3.gradInner fχ η z := by
    have h1 := QuantumZipper.K3.integral_gradInner_eq_neg_integral_mul_laplacian
      (hfχ_cd.of_le (by simp)) (η.contDiff.of_le (by simp)) η.hasCompactSupport
    have h2 : ∫ z, fχ z * dirTest η z = (2 * π)⁻¹ * ∫ z, QuantumZipper.K3.gradInner fχ η z := by
      have he : (fun z => fχ z * dirTest η z) = fun z => -(2 * π)⁻¹ * (fχ z * Laplacian.laplacian (η : ℂ → ℝ) z) := by
        funext z
        rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq (η.contDiff.of_le (by simp))]
        ring
      rw [he, integral_const_mul]
      rw [h1]; ring
    rw [h2]
    congr 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    have hns : z ∉ tsupport (η : ℂ → ℝ) := fun hm => hz (hη hm)
    have hfd0 : fderiv ℝ (η : ℂ → ℝ) z = 0 := by
      have hev : (η : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hns
      rw [hev.fderiv_eq, fderiv_const_apply]
    simp [QuantumZipper.K3.gradInner, hfd0]
  -- On `tsupport η`, `O ∈ 𝓝 z` and `χ = 1` on `O`, so `fderiv ℝ fχ z = fderiv ℝ f z`!
  have hgrad_eq : ∫ z in D_s, QuantumZipper.K3.gradInner fχ η z =
      ∫ z in D_s, QuantumZipper.K3.gradInner f η z := by
    refine setIntegral_congr_fun hD_open.measurableSet fun z hzD => ?_
    by_cases hts : z ∈ tsupport (η : ℂ → ℝ)
    · have hev : fχ =ᶠ[𝓝 z] f :=
        Eventually.mono (hO_open.mem_nhds (hηO hts)) fun w hw => by simp [fχ, hχ_one (subset_closure hw)]
      simp [QuantumZipper.K3.gradInner, hev.fderiv_eq]
    · have hfd0 : fderiv ℝ (η : ℂ → ℝ) z = 0 := by
        have hev : (η : ℂ → ℝ) =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hts
        rw [hev.fderiv_eq, fderiv_const_apply]
      simp [QuantumZipper.K3.gradInner, hfd0]
  -- Cauchy–Schwarz on `|gradInner f η z| ≤ ‖fderiv ℝ f z‖ * ‖fderiv ℝ η z‖`!
  have hgi_le : ∀ z, |QuantumZipper.K3.gradInner f η z| ≤ ‖fderiv ℝ f z‖ * ‖fderiv ℝ (η : ℂ → ℝ) z‖ :=
    fun z => abs_gradInner_le_local f η z
  have hη_en : IntegrableOn (fun z => ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2) D_s :=
    integrableOn_norm_fderiv_sq_of_HTest η D_s
  have hf_mem : MemLp (fun z => ‖fderiv ℝ f z‖) 2 (volume.restrict D_s) :=
    (memLp_two_iff_integrable_sq ((hf_cd.continuousOn_fderiv_of_isOpen hD_open (by simp)).norm.aestronglyMeasurable
      hD_open.measurableSet)).2 hf_en
  have hη_mem : MemLp (fun z => ‖fderiv ℝ (η : ℂ → ℝ) z‖) 2 (volume.restrict D_s) :=
    (memLp_two_iff_integrable_sq ((η.contDiff.continuous_fderiv (by simp)).norm.aestronglyMeasurable).restrict).2 hη_en
  rw [heq_int, hgreen, hgrad_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  have hcs : ∫ z in D_s, ‖fderiv ℝ f z‖ * ‖fderiv ℝ (η : ℂ → ℝ) z‖ ≤
      Real.sqrt (∫ z in D_s, ‖fderiv ℝ f z‖ ^ 2) * Real.sqrt (∫ z in D_s, ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2) := by
    have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (f := fun z => ‖fderiv ℝ f z‖) (g := fun z => ‖fderiv ℝ (η : ℂ → ℝ) z‖)
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ => norm_nonneg _)
      (by simpa only [ENNReal.ofReal_ofNat] using hf_mem)
      (by simpa only [ENNReal.ofReal_ofNat] using hη_mem)
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using h
  have hcont_gi : ContinuousOn (fun z => |QuantumZipper.K3.gradInner f (η : ℂ → ℝ) z|) D_s := by
    have hfc := hf_cd.continuousOn_fderiv_of_isOpen hD_open (by norm_num)
    have hηc : ContinuousOn (fderiv ℝ (η : ℂ → ℝ)) D_s := (η.contDiff.continuous_fderiv (by simp)).continuousOn
    exact ((((hfc.clm_apply continuousOn_const).mul (hηc.clm_apply continuousOn_const)).add
      ((hfc.clm_apply continuousOn_const).mul (hηc.clm_apply continuousOn_const)))).abs
  have h1 : |∫ z in D_s, QuantumZipper.K3.gradInner f η z| ≤
      ∫ z in D_s, ‖fderiv ℝ f z‖ * ‖fderiv ℝ (η : ℂ → ℝ) z‖ := by
    calc |∫ z in D_s, QuantumZipper.K3.gradInner f η z|
        ≤ ∫ z in D_s, |QuantumZipper.K3.gradInner f η z| := abs_integral_le_integral_abs
      _ ≤ ∫ z in D_s, ‖fderiv ℝ f z‖ * ‖fderiv ℝ (η : ℂ → ℝ) z‖ :=
          setIntegral_mono_on
            (hf_mem.integrable_mul hη_mem |>.mono'
              (hcont_gi.aestronglyMeasurable hD_open.measurableSet)
              (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_abs]; exact hgi_le z))
            (hf_mem.integrable_mul hη_mem) hD_open.measurableSet (fun z _ => hgi_le z)
  have hη_eq : ∫ z in D_s, ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2 = ∫ z in QuantumZipper.H, ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2 := by
    have := N2_2Integrand.energy_eq hη hD_sub
    unfold QuantumZipper.dirichletEnergyOn at this
    exact mul_left_cancel₀ (by positivity : (2 * π)⁻¹ ≠ 0) this
  calc (2 * π)⁻¹ * |∫ z in D_s, QuantumZipper.K3.gradInner f η z|
      ≤ (2 * π)⁻¹ * (Real.sqrt (∫ z in D_s, ‖fderiv ℝ f z‖ ^ 2) *
          Real.sqrt (∫ z in D_s, ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans hcs) (by positivity)
    _ = Real.sqrt ((2 * π)⁻¹ * ∫ z in D_s, ‖fderiv ℝ f z‖ ^ 2) *
        Real.sqrt ((2 * π)⁻¹ * ∫ z in QuantumZipper.H, ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2) := by
        rw [hη_eq, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have hsq : Real.sqrt (2 * π)⁻¹ * Real.sqrt (2 * π)⁻¹ = (2 * π)⁻¹ :=
          Real.mul_self_sqrt (by positivity)
        calc (2 * π)⁻¹ * (Real.sqrt (∫ z in D_s, ‖fderiv ℝ f z‖ ^ 2) *
                Real.sqrt (∫ z in QuantumZipper.H, ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2))
            = (Real.sqrt (2 * π)⁻¹ * Real.sqrt (2 * π)⁻¹) *
                (Real.sqrt (∫ z in D_s, ‖fderiv ℝ f z‖ ^ 2) *
                  Real.sqrt (∫ z in QuantumZipper.H, ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2)) := by rw [hsq]
          _ = Real.sqrt (2 * π)⁻¹ * Real.sqrt (∫ z in D_s, ‖fderiv ℝ f z‖ ^ 2) *
                (Real.sqrt (2 * π)⁻¹ * Real.sqrt (∫ z in QuantumZipper.H, ‖fderiv ℝ (η : ℂ → ℝ) z‖ ^ 2)) := by ring

/-! ### Main `H_0^1(D_s)` approximation theorem -/

set_option maxHeartbeats 1600000 in
/-- **Dirichlet projection approximation on `D_s = H \ fwdHull Wc s`**:
`Pφ = openingShift o q b + diffExt` is approximated in `H_0^1(D_s)` energy by `u : ℕ → HTest`
supported in `D_s`, yielding the exact Cauchy–Schwarz pairing bound against every `dirTest η`. -/
theorem exists_proj_approx {q b : ℝ} {o : Opening} (hR : 0 < o.R) (hz : 8 * o.R < o.z.im)
    {Wc : ℝ → ℝ} (hWc : Continuous Wc) (hW0 : Wc 0 = 0) {s : ℝ} (hs : 0 ≤ s)
    (hK : QuantumZipper.fwdHull Wc s ⊆ Metric.closedBall (0 : ℂ) o.R)
    {diffExt : ℂ → ℝ} {R_inf C_inf : ℝ} (hR_inf : 4 * o.R < R_inf) (hC_inf : 0 < C_inf)
    (hHarm : Harmonic (QuantumZipper.H \ QuantumZipper.fwdHull Wc s) diffExt)
    (hEq : EqOn diffExt (fun z => targetDiff (o.a.strength q) b (QuantumZipper.fwdMap Wc s o.z + Wc s)
        (QuantumZipper.fwdMap Wc s z + Wc s) - targetDiff (o.a.strength q) b o.z z)
      ((QuantumZipper.H \ QuantumZipper.fwdHull Wc s) ∩ {z : ℂ | z.im < 6 * o.R}))
    (hRefl : ∀ z, R_inf < ‖z‖ →
      InnerProductSpace.HarmonicAt diffExt z ∧ diffExt (star z) = -diffExt z ∧ |diffExt z| ≤ C_inf / ‖z‖)
    (hGrad : ∀ z, 2 * R_inf < ‖z‖ → ‖fderiv ℝ diffExt z‖ ≤ C_inf / ‖z‖ ^ 2) :
    let D_s := QuantumZipper.H \ QuantumZipper.fwdHull Wc s
    let Pφ : ℂ → ℝ := fun z => openingShift o q b z + diffExt z
    ∃ u : ℕ → HTest,
      (∀ n, tsupport (u n : ℂ → ℝ) ⊆ D_s) ∧
      Tendsto (fun n => energy D_s (fun z => Pφ z - u n z)) atTop (𝓝 0) ∧
      (∃ C : ℝ, ∀ n, energy QuantumZipper.H (u n) ≤ C) ∧
      (∀ ψ : HTest, tsupport (ψ : ℂ → ℝ) ⊆ D_s →
        Tendsto (fun n => ∫ z, u n z * ψ z) atTop (𝓝 (∫ z, Pφ z * ψ z))) ∧
      (∀ (n : ℕ) (η : HTest), tsupport (η : ℂ → ℝ) ⊆ D_s →
        |(∫ z, openingShift o q b z * dirTest η z) - (∫ z, u n z * dirTest η z)| ≤
          Real.sqrt (energy D_s (fun z => Pφ z - u n z)) * Real.sqrt (energy QuantumZipper.H η)) := by
  intro D_s Pφ
  have hR_inf_pos : 0 < R_inf := by linarith
  have hKH : IsHPHull (QuantumZipper.fwdHull Wc s) := isHPHull_fwdHull hWc hs
  have hD_open : IsOpen D_s := hKH.isOpen
  let k : ℂ → ℂ := fun z => QuantumZipper.fwdMap Wc s z + Wc s
  let k_inv : ℂ → ℂ := fun w => QuantumZipper.fwdMapInv Wc s (w - Wc s)
  have hg : IsMapOut (QuantumZipper.fwdHull Wc s) k := isMapOut_fwdMap hWc hW0 hs
  have ha_im : 6 * o.R < (k o.z).im := im_mapOut_oz_gt hR hz hWc hW0 hs hK
  -- Split `Pφ = gA + gB` using `ρ := bumpBall (2 * R_inf)` (`= 1` on `closedBall 0 (4 * R_inf)`,
  -- `tsupport ρ ⊆ ball 0 (6 * R_inf)`):
  -- `gA z := (1 - ρ z) * diffExt z` (vanishes on `closedBall 0 (4 * R_inf)`),
  -- `gB z := ρ z * Pφ z` (supported in `ball 0 (6 * R_inf)`).
  let ρ : ℂ → ℝ := bumpBall (2 * R_inf)
  let gA : ℂ → ℝ := fun z => (1 - ρ z) * diffExt z
  let gB : ℂ → ℝ := fun z => ρ z * Pφ z
  have hρ1 : ∀ z, ‖z‖ ≤ 4 * R_inf → ρ z = 1 := fun z hz4 => by
    unfold ρ bumpBall
    apply Real.smoothTransition.one_of_one_le
    have hsq : ‖z‖ ^ 2 ≤ 16 * R_inf ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg z) hz4 2; nlinarith
    rw [one_le_div (by positivity)]; linarith
  have hρ0 : ∀ z, 6 * R_inf ≤ ‖z‖ → ρ z = 0 := fun z hz6 => by
    unfold ρ bumpBall
    apply Real.smoothTransition.zero_of_nonpos
    have hsq : 36 * R_inf ^ 2 ≤ ‖z‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 6 * R_inf) hz6 2; nlinarith
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hPφ_split : ∀ z, Pφ z = gA z + gB z := fun z => by
    dsimp only [Pφ, gA, gB]
    by_cases h4 : ‖z‖ ≤ 4 * R_inf
    · rw [hρ1 z h4]; ring
    · push_neg at h4
      have hsh0 : openingShift o q b z = 0 := by
        unfold openingShift
        rw [openingCutoff_eq_zero_of_norm_ge hR (by linarith), zero_mul]
      rw [hsh0, zero_add]; ring
  -- **Piece A**: `gA` satisfies the global `O(1/(1+‖z‖))`, `O(1/(1+‖z‖^2))`, `O(z.im/(1+z.re^2))` bounds on `H`!
  have hgA_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) gA QuantumZipper.H := by
    intro z hzH
    by_cases h3 : 3 * R_inf < ‖z‖
    · exact (((contDiff_const.sub (contDiff_bumpBall (2 * R_inf))).contDiffAt.mul
        ((_root_.HarmonicAt.analyticAt (hRefl z (by linarith)).1).contDiffAt)).contDiffWithinAt)
    · have hev : gA =ᶠ[𝓝 z] fun _ => 0 := by
        have hopen : IsOpen {w : ℂ | ‖w‖ < 4 * R_inf} := isOpen_lt continuous_norm continuous_const
        filter_upwards [hopen.mem_nhds (by linarith : ‖z‖ < 4 * R_inf)] with w hw
        simp [gA, hρ1 w hw.le]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  have hgA_bounds : ∃ CA > 0,
      (∀ z ∈ QuantumZipper.H, |gA z| ≤ CA / (1 + ‖z‖)) ∧
      (∀ z ∈ QuantumZipper.H, ‖fderiv ℝ gA z‖ ≤ CA / (1 + ‖z‖ ^ 2)) ∧
      (∀ z ∈ QuantumZipper.H, |gA z| ≤ CA * z.im / (1 + z.re ^ 2)) := by
    obtain ⟨Mρ, hMρ⟩ := (isCompact_closedBall (0 : ℂ) (6 * R_inf)).exists_bound_of_continuousOn
      ((contDiff_bumpBall (2 * R_inf)).continuous_fderiv (by simp)).continuousOn
    let CA_grad : ℝ := max (2 * C_inf * (1 + 1 / (6 * R_inf) ^ 2))
      ((C_inf / (4 * R_inf) ^ 2 + (C_inf / (4 * R_inf)) * |Mρ|) * (1 + (6 * R_inf) ^ 2)) + 1
    have hCAg_pos : 0 < CA_grad := by dsimp only [CA_grad]; positivity
    have hgrad_all : ∀ z : ℂ, ‖fderiv ℝ gA z‖ ≤ CA_grad / (1 + ‖z‖ ^ 2) := by
      intro z
      by_cases h4 : ‖z‖ < 4 * R_inf
      · have hev : gA =ᶠ[𝓝 z] fun _ => 0 :=
          Eventually.mono ((isOpen_lt continuous_norm continuous_const).mem_nhds h4) fun w hw => by
            simp [gA, hρ1 w hw.le]
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
      · push_neg at h4
        have hde_d : DifferentiableAt ℝ diffExt z :=
          (_root_.HarmonicAt.analyticAt (hRefl z (by linarith)).1).differentiableAt
        have hρ_d : DifferentiableAt ℝ (fun w => 1 - ρ w) z :=
          (contDiff_const.sub (contDiff_bumpBall (2 * R_inf))).differentiable (by simp) z
        have hfd : fderiv ℝ gA z = (1 - ρ z) • fderiv ℝ diffExt z + diffExt z • (-(fderiv ℝ ρ z)) := by
          have hgA_eq : gA = (fun w => 1 - ρ w) * diffExt := rfl
          have hρ_d' : DifferentiableAt ℝ ρ z := (contDiff_bumpBall (2 * R_inf)).differentiable (by simp) z
          have hfc : fderiv ℝ ((fun _ : ℂ => (1 : ℝ)) - ρ) z = -(fderiv ℝ ρ z) := by
            have hd := (hasFDerivAt_const (1 : ℝ) z).sub hρ_d'.hasFDerivAt
            simpa using hd.fderiv
          rw [hgA_eq, fderiv_mul hρ_d hde_d, show (fun w => 1 - ρ w) = (fun _ : ℂ => (1 : ℝ)) - ρ from rfl, hfc]
        rw [hfd]
        have h01 : |1 - ρ z| ≤ 1 := by
          have h1 := Real.smoothTransition.nonneg ((9 * (2 * R_inf) ^ 2 - ‖z‖ ^ 2) / (5 * (2 * R_inf) ^ 2))
          have h2 := Real.smoothTransition.le_one ((9 * (2 * R_inf) ^ 2 - ‖z‖ ^ 2) / (5 * (2 * R_inf) ^ 2))
          change |1 - Real.smoothTransition ((9 * (2 * R_inf) ^ 2 - ‖z‖ ^ 2) / (5 * (2 * R_inf) ^ 2))| ≤ 1
          rw [abs_le]; constructor <;> linarith
        have hgr := hGrad z (by linarith)
        by_cases h6 : 6 * R_inf < ‖z‖
        · have hρ0_fd : fderiv ℝ ρ z = 0 := by
            have hev : ρ =ᶠ[𝓝 z] fun _ => 0 :=
              Eventually.mono ((isOpen_lt continuous_const continuous_norm).mem_nhds h6) fun w hw => hρ0 w hw.le
            rw [hev.fderiv_eq, fderiv_const_apply]
          rw [hρ0_fd, neg_zero, smul_zero, add_zero, norm_smul, Real.norm_eq_abs]
          have h1 : |1 - ρ z| * ‖fderiv ℝ diffExt z‖ ≤ C_inf / ‖z‖ ^ 2 :=
            (mul_le_mul h01 hgr (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hCA1 : 2 * C_inf * (1 + 1 / (6 * R_inf) ^ 2) ≤ CA_grad := by
            dsimp only [CA_grad]; linarith [le_max_left (2 * C_inf * (1 + 1 / (6 * R_inf) ^ 2))
              ((C_inf / (4 * R_inf) ^ 2 + C_inf / (4 * R_inf) * |Mρ|) * (1 + (6 * R_inf) ^ 2))]
          refine h1.trans ?_
          have hz_pos : 0 < ‖z‖ := by linarith
          rw [div_le_div_iff₀ (pow_pos hz_pos 2) (by positivity)]
          have hzsq : (6 * R_inf) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) h6.le 2
          have hdiv : 1 / ‖z‖ ^ 2 ≤ 1 / (6 * R_inf) ^ 2 :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) hzsq
          have hmul : (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2 ≤ 1 + 1 / (6 * R_inf) ^ 2 := by
            rw [add_div, div_self (pow_pos hz_pos 2).ne']; linarith
          have h2 : C_inf * (1 + ‖z‖ ^ 2) ≤ C_inf * (1 + 1 / (6 * R_inf) ^ 2) * ‖z‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ ‖z‖ ^ 2)
            rw [div_mul_cancel₀ _ (pow_pos hz_pos 2).ne'] at this
            nlinarith [hC_inf]
          nlinarith [hCA1, sq_nonneg ‖z‖, hC_inf]
        · push_neg at h6
          have hM : ‖fderiv ℝ ρ z‖ ≤ |Mρ| :=
            (hMρ z (by simpa [Metric.mem_closedBall, dist_zero_right] using h6)).trans (le_abs_self _)
          have hde := (hRefl z (by linarith)).2.2
          have hnorm_sum : ‖(1 - ρ z) • fderiv ℝ diffExt z + diffExt z • -fderiv ℝ ρ z‖ ≤
              C_inf / (4 * R_inf) ^ 2 + (C_inf / (4 * R_inf)) * |Mρ| := by
            calc ‖(1 - ρ z) • fderiv ℝ diffExt z + diffExt z • -fderiv ℝ ρ z‖
                ≤ ‖(1 - ρ z) • fderiv ℝ diffExt z‖ + ‖diffExt z • -fderiv ℝ ρ z‖ := norm_add_le _ _
              _ = |1 - ρ z| * ‖fderiv ℝ diffExt z‖ + |diffExt z| * ‖fderiv ℝ ρ z‖ := by
                  simp [norm_smul, Real.norm_eq_abs]
              _ ≤ 1 * (C_inf / ‖z‖ ^ 2) + (C_inf / ‖z‖) * |Mρ| := by gcongr
              _ ≤ C_inf / (4 * R_inf) ^ 2 + (C_inf / (4 * R_inf)) * |Mρ| := by
                  rw [one_mul]
                  have hsq : (4 * R_inf) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
                  gcongr
          have hCA2 : (C_inf / (4 * R_inf) ^ 2 + (C_inf / (4 * R_inf)) * |Mρ|) * (1 + (6 * R_inf) ^ 2) ≤ CA_grad := by
            dsimp only [CA_grad]; linarith [le_max_right (2 * C_inf * (1 + 1 / (6 * R_inf) ^ 2))
              ((C_inf / (4 * R_inf) ^ 2 + C_inf / (4 * R_inf) * |Mρ|) * (1 + (6 * R_inf) ^ 2))]
          refine hnorm_sum.trans ?_
          rw [le_div_iff₀ (by positivity)]
          have hzsq : 1 + ‖z‖ ^ 2 ≤ 1 + (6 * R_inf) ^ 2 := by
            have := pow_le_pow_left₀ (norm_nonneg z) h6 2; linarith
          nlinarith [hCA2, hzsq, show 0 ≤ C_inf / (4 * R_inf) ^ 2 + C_inf / (4 * R_inf) * |Mρ| by positivity]
    let CA : ℝ := max (max CA_grad (C_inf * (1 + 1 / (4 * R_inf))))
      (5 * C_inf * (1 + 1 / (4 * R_inf) ^ 2)) + 1
    have hCA_pos : 0 < CA := by dsimp only [CA]; positivity
    refine ⟨CA, hCA_pos, fun z _ => ?_, fun z _ => ?_, fun z hzH => ?_⟩
    · by_cases h4 : ‖z‖ ≤ 4 * R_inf
      · simp only [gA, hρ1 z h4, sub_self, zero_mul, abs_zero]; positivity
      · push_neg at h4
        have h01 : |1 - ρ z| ≤ 1 := by
          have h1 := Real.smoothTransition.nonneg ((9 * (2 * R_inf) ^ 2 - ‖z‖ ^ 2) / (5 * (2 * R_inf) ^ 2))
          have h2 := Real.smoothTransition.le_one ((9 * (2 * R_inf) ^ 2 - ‖z‖ ^ 2) / (5 * (2 * R_inf) ^ 2))
          change |1 - Real.smoothTransition ((9 * (2 * R_inf) ^ 2 - ‖z‖ ^ 2) / (5 * (2 * R_inf) ^ 2))| ≤ 1
          rw [abs_le]; constructor <;> linarith
        have hde := (hRefl z (by linarith)).2.2
        have h1 : |gA z| ≤ C_inf / ‖z‖ := by
          dsimp only [gA]; rw [abs_mul]
          exact (mul_le_mul h01 hde (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have hCA1 : C_inf * (1 + 1 / (4 * R_inf)) ≤ CA := by
          dsimp only [CA]
          exact ((le_max_right CA_grad (C_inf * (1 + 1 / (4 * R_inf)))).trans
            (le_max_left (max CA_grad (C_inf * (1 + 1 / (4 * R_inf)))) (5 * C_inf * (1 + 1 / (4 * R_inf) ^ 2)))).trans
            (le_add_of_nonneg_right zero_le_one)
        refine h1.trans ?_
        have hz_pos : 0 < ‖z‖ := by linarith
        rw [div_le_div_iff₀ hz_pos (by positivity)]
        have hdiv : 1 / ‖z‖ ≤ 1 / (4 * R_inf) := div_le_div_of_nonneg_left zero_le_one (by positivity) h4.le
        have hmul : (1 + ‖z‖) / ‖z‖ ≤ 1 + 1 / (4 * R_inf) := by
          rw [add_div, div_self hz_pos.ne']; linarith
        have h2 : 1 + ‖z‖ ≤ (1 + 1 / (4 * R_inf)) * ‖z‖ := by
          have := mul_le_mul_of_nonneg_right hmul hz_pos.le
          rwa [div_mul_cancel₀ _ hz_pos.ne'] at this
        have h3 : C_inf * (1 + ‖z‖) ≤ C_inf * (1 + 1 / (4 * R_inf)) * ‖z‖ := by
          nlinarith [h2, hC_inf]
        exact h3.trans (mul_le_mul_of_nonneg_right hCA1 hz_pos.le)
    · exact (hgrad_all z).trans (div_le_div_of_nonneg_right (by
        dsimp only [CA]
        exact ((le_max_left CA_grad (C_inf * (1 + 1 / (4 * R_inf)))).trans
          (le_max_left (max CA_grad (C_inf * (1 + 1 / (4 * R_inf)))) (5 * C_inf * (1 + 1 / (4 * R_inf) ^ 2)))).trans
          (le_add_of_nonneg_right zero_le_one)) (by positivity))
    · by_cases h4 : ‖z‖ ≤ 4 * R_inf
      · simp only [gA, hρ1 z h4, sub_self, zero_mul, abs_zero]
        exact div_nonneg (mul_nonneg hCA_pos.le (show 0 < z.im from hzH).le) (by positivity)
      · push_neg at h4
        by_cases hcone : |z.re| ≤ 2 * z.im
        · -- In the vertical cone `|x| ≤ 2y`, `‖z‖^2 ≤ 5 y^2`, so `C_inf / ‖z‖ ≤ 5 * C_inf * (1 + 1/(4 R_inf)^2) * y / (1 + x^2)`!
          have h01 : |1 - ρ z| ≤ 1 := by
            have h1 := Real.smoothTransition.nonneg ((9 * (2 * R_inf) ^ 2 - ‖z‖ ^ 2) / (5 * (2 * R_inf) ^ 2))
            have h2 := Real.smoothTransition.le_one ((9 * (2 * R_inf) ^ 2 - ‖z‖ ^ 2) / (5 * (2 * R_inf) ^ 2))
            change |1 - Real.smoothTransition ((9 * (2 * R_inf) ^ 2 - ‖z‖ ^ 2) / (5 * (2 * R_inf) ^ 2))| ≤ 1
            rw [abs_le]; constructor <;> linarith
          have h1 : |gA z| ≤ C_inf / ‖z‖ := by
            change |(1 - ρ z) * diffExt z| ≤ C_inf / ‖z‖
            rw [abs_mul]
            exact (mul_le_mul h01 (hRefl z (by linarith)).2.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          have h5y : ‖z‖ ^ 2 ≤ 5 * z.im ^ 2 := by
            have hxsq : z.re ^ 2 ≤ 4 * z.im ^ 2 := by
              rw [← sq_abs z.re]; nlinarith [hcone, abs_nonneg z.re]
            linarith
          have hCA3 : 5 * C_inf * (1 + 1 / (4 * R_inf) ^ 2) ≤ CA := by
            dsimp only [CA]
            exact (le_max_right (max CA_grad (C_inf * (1 + 1 / (4 * R_inf))))
              (5 * C_inf * (1 + 1 / (4 * R_inf) ^ 2))).trans (le_add_of_nonneg_right zero_le_one)
          have hz_ge_y : z.im ≤ ‖z‖ := Complex.im_le_norm z
          have h1_le : 1 + z.re ^ 2 ≤ (1 + 1 / (4 * R_inf) ^ 2) * ‖z‖ ^ 2 := by
            have hx : z.re ^ 2 ≤ ‖z‖ ^ 2 := by linarith [sq_nonneg z.im]
            have h1' : 1 ≤ (1 / (4 * R_inf) ^ 2) * ‖z‖ ^ 2 := by
              rw [one_div_mul_eq_div, one_le_div (by positivity)]
              exact pow_le_pow_left₀ (by positivity) h4.le 2
            nlinarith
          refine h1.trans ?_
          have hz_pos : 0 < ‖z‖ := by linarith
          rw [div_le_div_iff₀ hz_pos (by positivity)]
          have hyz : C_inf * (1 + z.re ^ 2) ≤ C_inf * (1 + 1 / (4 * R_inf) ^ 2) * (5 * z.im ^ 2) := by
            have hpos1 : (0 : ℝ) < 1 + 1 / (4 * R_inf) ^ 2 := by positivity
            calc C_inf * (1 + z.re ^ 2)
                ≤ C_inf * ((1 + 1 / (4 * R_inf) ^ 2) * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left h1_le hC_inf.le
              _ ≤ C_inf * ((1 + 1 / (4 * R_inf) ^ 2) * (5 * z.im ^ 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5y hpos1.le) hC_inf.le
              _ = _ := by ring
          have hyz2 : C_inf * (1 + z.re ^ 2) ≤ 5 * C_inf * (1 + 1 / (4 * R_inf) ^ 2) * z.im * ‖z‖ := by
            have hmul : z.im ^ 2 ≤ z.im * ‖z‖ := by
              rw [sq]; exact mul_le_mul_of_nonneg_left hz_ge_y (show 0 < z.im from hzH).le
            have hpos2 : 0 ≤ 5 * C_inf * (1 + 1 / (4 * R_inf) ^ 2) := by positivity
            exact hyz.trans (by nlinarith [mul_le_mul_of_nonneg_left hmul hpos2])
          exact hyz2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCA3 (show 0 < z.im from hzH).le) hz_pos.le)
        · -- Outside the cone (`2 * z.im < |z.re|`), MVT along the vertical segment `t ↦ z.re + t * I`!
          push_neg at hcone
          have hre_big : 2 * R_inf < |z.re| := by
            have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            have hsq4 : (4 * R_inf) ^ 2 < ‖z‖ ^ 2 := pow_lt_pow_left₀ h4 (by positivity) two_ne_zero
            have hy : z.im ^ 2 < z.re ^ 2 / 4 := by
              have := pow_lt_pow_left₀ hcone (by linarith [show 0 < z.im from hzH]) two_ne_zero
              rw [sq_abs] at this; nlinarith
            have hx2 : (2 * R_inf) ^ 2 < |z.re| ^ 2 := by rw [sq_abs]; nlinarith
            exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg z.re) hx2
          let seg : ℝ → ℝ := fun t => gA ((z.re : ℂ) + (t : ℂ) * I)
          have hseg0 : seg 0 = 0 := by
            dsimp only [seg, gA]
            simp only [Complex.ofReal_zero, zero_mul, add_zero]
            have hodd := (hRefl (z.re : ℂ) (by simpa [Real.norm_eq_abs] using (by linarith : R_inf < |z.re|))).2.1
            have hst : star (z.re : ℂ) = (z.re : ℂ) := by simp
            rw [hst] at hodd
            have h0 : diffExt (z.re : ℂ) = 0 := by linarith
            rw [h0, mul_zero]
          have hseg_d : ∀ t ∈ Icc (0 : ℝ) z.im, DifferentiableAt ℝ seg t := fun t _ => by
            have hwR : 2 * R_inf < ‖(z.re : ℂ) + (t : ℂ) * I‖ :=
              lt_of_lt_of_le hre_big (by simpa using Complex.abs_re_le_norm ((z.re : ℂ) + (t : ℂ) * I))
            have hgAd : DifferentiableAt ℝ gA ((z.re : ℂ) + (t : ℂ) * I) :=
              ((contDiff_const.sub (contDiff_bumpBall (2 * R_inf))).differentiable (by simp) _).mul
                ((_root_.HarmonicAt.analyticAt (hRefl _ (by linarith)).1).differentiableAt)
            exact hgAd.comp t ((differentiableAt_const _).add (Complex.ofRealCLM.differentiableAt.mul (differentiableAt_const I)))
          have hseg_bd : ∀ t ∈ Icc (0 : ℝ) z.im, ‖deriv seg t‖ ≤ CA_grad / (1 + z.re ^ 2) := fun t ht => by
            have hwR : 2 * R_inf < ‖(z.re : ℂ) + (t : ℂ) * I‖ :=
              lt_of_lt_of_le hre_big (by simpa using Complex.abs_re_le_norm ((z.re : ℂ) + (t : ℂ) * I))
            have hgAd : DifferentiableAt ℝ gA ((z.re : ℂ) + (t : ℂ) * I) :=
              ((contDiff_const.sub (contDiff_bumpBall (2 * R_inf))).differentiable (by simp) _).mul
                ((_root_.HarmonicAt.analyticAt (hRefl _ (by linarith)).1).differentiableAt)
            have hpath : HasDerivAt (fun r : ℝ => (z.re : ℂ) + (r : ℂ) * I) I t :=
              ((hasDerivAt_const t (z.re : ℂ)).add (Complex.ofRealCLM.hasDerivAt.mul_const I)).congr_deriv (by simp)
            have hd : HasDerivAt seg (fderiv ℝ gA ((z.re : ℂ) + (t : ℂ) * I) I) t := by
              change HasDerivAt (gA ∘ fun r : ℝ => (z.re : ℂ) + (r : ℂ) * I) _ t
              exact hgAd.hasFDerivAt.comp_hasDerivAt t hpath
            rw [hd.deriv, Real.norm_eq_abs]
            have hle1 : |(fderiv ℝ gA ((z.re : ℂ) + (t : ℂ) * I)) I| ≤
                ‖fderiv ℝ gA ((z.re : ℂ) + (t : ℂ) * I)‖ * ‖I‖ := by
              simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ gA ((z.re : ℂ) + (t : ℂ) * I)) I
            rw [Complex.norm_I, mul_one] at hle1
            have hnsq : z.re ^ 2 ≤ ‖(z.re : ℂ) + (t : ℂ) * I‖ ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
              simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
                Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
                Complex.mul_im]
              nlinarith [sq_nonneg t]
            exact hle1.trans ((hgrad_all _).trans (div_le_div_of_nonneg_left hCAg_pos.le (by positivity) (by linarith)))
          have hmvt := (convex_Icc (0 : ℝ) z.im).norm_image_sub_le_of_norm_deriv_le
            hseg_d hseg_bd
            (left_mem_Icc.2 (show 0 < z.im from hzH).le) (right_mem_Icc.2 (show 0 < z.im from hzH).le)
          have hseg_end : seg z.im = gA z := by
            dsimp only [seg]; congr 1; apply Complex.ext <;> simp
          rw [hseg_end, hseg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (show 0 < z.im from hzH)] at hmvt
          have hCA_ge : CA_grad ≤ CA := by
            dsimp only [CA]
            exact ((le_max_left CA_grad (C_inf * (1 + 1 / (4 * R_inf)))).trans
              (le_max_left (max CA_grad (C_inf * (1 + 1 / (4 * R_inf)))) (5 * C_inf * (1 + 1 / (4 * R_inf) ^ 2)))).trans
              (le_add_of_nonneg_right zero_le_one)
          calc |gA z| ≤ CA_grad / (1 + z.re ^ 2) * z.im := hmvt
            _ = CA_grad * z.im / (1 + z.re ^ 2) := by ring
            _ ≤ CA * z.im / (1 + z.re ^ 2) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCA_ge (show 0 < z.im from hzH).le) (by positivity)
  obtain ⟨CA, hCA_pos, hgA1, hgA2, hgA3⟩ := hgA_bounds
  obtain ⟨vA, hvA_eq, hvA_lim⟩ := exists_energy_approx_of_bounds hgA_cd hCA_pos hgA1 hgA2 hgA3
  have hvA_supp : ∀ n, tsupport (vA n : ℂ → ℝ) ⊆ D_s := fun n => by
    have hsub : tsupport (vA n : ℂ → ℝ) ⊆ {z : ℂ | 4 * R_inf ≤ ‖z‖} := by
      refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const continuous_norm)
      rw [Function.mem_support] at hz
      by_contra hlt
      exact hz (by rw [hvA_eq n z]; simp [gA, hρ1 z (le_of_not_ge hlt)])
    intro z hz
    refine ⟨(vA n).tsupport_subset hz, fun hm => ?_⟩
    have h1 := mem_closedBall_zero_iff.1 (hK hm)
    have h2 : 4 * R_inf ≤ ‖z‖ := hsub hz
    linarith
  -- **Piece B**: push `gB` to `H` via `k_inv`, approximate on `H`, and pull back via `k`!
  have hk_diff : DifferentiableOn ℂ k D_s := hg.1.1
  have hk_bij : BijOn k D_s QuantumZipper.H := hg.1.2
  have hkinv_diff : DifferentiableOn ℂ k_inv QuantumZipper.H := fun w hw => by
    have hsub : w - (Wc s : ℂ) ∈ QuantumZipper.H := by show 0 < (w - (Wc s : ℂ)).im; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hw
    exact ((QuantumZipper.RS.differentiableOn_fwdMapInv hWc hW0 hs (w - (Wc s : ℂ)) hsub).differentiableAt
      (QuantumZipper.isOpen_H.mem_nhds hsub)).comp w
      (differentiableAt_id.sub (differentiableAt_const _)) |>.differentiableWithinAt
  have hkinv_maps : MapsTo k_inv QuantumZipper.H D_s := fun w hw => by
    have hsub : w - (Wc s : ℂ) ∈ QuantumZipper.H := by show 0 < (w - (Wc s : ℂ)).im; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hw
    exact ⟨QuantumZipper.RS.fwdMapInv_mem_H hWc hW0 hs hsub,
      (QuantumZipper.RS.fwdMapInv_mem_compl_fwdHull hWc hW0 hs hsub).2⟩
  have hk_kinv : ∀ w ∈ QuantumZipper.H, k (k_inv w) = w := fun w hw => by
    have hsub : w - (Wc s : ℂ) ∈ QuantumZipper.H := by show 0 < (w - (Wc s : ℂ)).im; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hw
    dsimp only [k, k_inv]; rw [QuantumZipper.RS.fwdMap_fwdMapInv hWc hW0 hs hsub]; ring
  have hkinv_k : ∀ z ∈ D_s, k_inv (k z) = z := fun z hzD => by
    dsimp only [k, k_inv]; rw [add_sub_cancel_right]; exact QuantumZipper.RS.fwdMapInv_fwdMap hWc hW0 hs hzD
  let V : ℂ → ℝ := fun w => gB (k_inv w)
  have hPφ_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Pφ D_s := by
    intro z hzD
    have hsh_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (openingShift o q b) z := by
      by_cases h3 : z ∈ Metric.ball (0 : ℂ) (3 * o.R)
      · have htd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (targetDiff (o.a.strength q) b o.z) z :=
          ((_root_.HarmonicAt.analyticAt (harmonicOnNhd_targetDiff (o.a.strength q) b (by linarith) z
            (Metric.ball_subset_ball (by linarith) h3))).contDiffAt).of_le le_top
        exact (contDiff_openingCutoff o).contDiffAt.mul htd
      · have hns : z ∉ tsupport (openingCutoff o) := fun hm => h3 (tsupport_openingCutoff_subset hR hm)
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 hns) fun w hw => by
            have hw0 : openingCutoff o w = 0 := hw
            simp [openingShift, hw0])
    have hd_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) diffExt z :=
      ((_root_.HarmonicAt.analyticAt (hHarm z hzD)).contDiffAt).of_le le_top
    exact (hsh_cd.add hd_cd).contDiffWithinAt
  have hV_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V QuantumZipper.H := fun w hw => by
    have hki_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k_inv w :=
      ((hkinv_diff.analyticOnNhd QuantumZipper.isOpen_H w hw).restrictScalars.contDiffAt).of_le le_top
    have hρ_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ (k_inv w) :=
      (contDiff_bumpBall (2 * R_inf)).contDiffAt
    exact ((hρ_cd.mul (hPφ_cd.contDiffAt (hD_open.mem_nhds (hkinv_maps hw)))).comp w hki_cd).contDiffWithinAt
  -- By `tendsto_fwdMapInv_cobounded`, there is `R_B > 0` such that `V w = 0` for `w ∈ H` with `R_B ≤ ‖w‖`!
  obtain ⟨R_B, hRB_pos, hV_zero_out⟩ : ∃ R_B > 0, ∀ w ∈ QuantumZipper.H, R_B ≤ ‖w‖ → V w = 0 := by
    have hcb := InteractingSLE.tendsto_fwdMapInv_cobounded hWc hW0 hs
    have hev := (hcb.eventually (eventually_cobounded_le_norm (6 * R_inf + 1))).mono
      fun z hz => (by linarith : 6 * R_inf < ‖QuantumZipper.fwdMapInv Wc s z‖)
    -- `eventually (cobounded ℂ ⊓ 𝓟 H)` means `∃ M, ∀ u ∈ H, M ≤ ‖u‖ → 6 * R_inf < ‖fwdMapInv Wc s u‖`
    rw [Filter.eventually_inf_principal] at hev
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (Bornology.isBounded_compl_iff.2 hev)
    refine ⟨max M 0 + |Wc s| + 1, by positivity, fun w hwH hwR => ?_⟩
    have huH : w - (Wc s : ℂ) ∈ QuantumZipper.H := by
      show 0 < (w - (Wc s : ℂ)).im; simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]; exact hwH
    have hu_gt : M < ‖w - (Wc s : ℂ)‖ := by
      have := norm_sub_norm_le w (Wc s : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith [le_max_left M 0]
    have hnot : w - (Wc s : ℂ) ∉ {u | u ∈ QuantumZipper.H → 6 * R_inf < ‖QuantumZipper.fwdMapInv Wc s u‖}ᶜ := by
      intro hmem; linarith [hM _ hmem]
    simp only [mem_compl_iff, mem_setOf_eq, not_not] at hnot
    have h6 : 6 * R_inf < ‖k_inv w‖ := hnot huH
    simp [V, gB, hρ0 _ h6.le]
  -- Local smooth extension across every boundary point `w₀ ∈ Hbar ∩ closedBall 0 R_B`!
  have hV_loc_bd : ∀ w₀ ∈ QuantumZipper.Hbar ∩ Metric.closedBall (0 : ℂ) R_B,
      ∃ δ > 0, ∃ C > 0, ∀ w ∈ Metric.ball w₀ δ ∩ QuantumZipper.H,
        ‖fderiv ℝ V w‖ ≤ C ∧ |V w| ≤ C * w.im := by
    intro w₀ ⟨hw0Hbar, _⟩
    rcases lt_or_eq_of_le (show 0 ≤ w₀.im from hw0Hbar) with hw0_pos | hw0_zero
    · -- Interior point `w₀ ∈ H`: `V` is `C^∞` at `w₀`!
      set δ := w₀.im / 2
      have hδpos : 0 < δ := by positivity
      have hsubH : Metric.closedBall w₀ δ ⊆ QuantumZipper.H := fun w hw => by
        have habs := (Complex.abs_im_le_norm (w - w₀)).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
        rw [Complex.sub_im, abs_le] at habs
        dsimp only [δ] at habs
        show 0 < w.im; linarith [habs.1, hw0_pos]
      obtain ⟨M1, hM1⟩ := (isCompact_closedBall w₀ δ).exists_bound_of_continuousOn
        ((hV_cd.continuousOn_fderiv_of_isOpen QuantumZipper.isOpen_H (by simp)).mono hsubH)
      obtain ⟨M2, hM2⟩ := (isCompact_closedBall w₀ δ).exists_bound_of_continuousOn
        (hV_cd.continuousOn.mono hsubH)
      refine ⟨δ, hδpos, max (|M1| + 1) ((|M2| + 1) / δ), by positivity, fun w ⟨hwB, _⟩ => ?_⟩
      have hwCl : w ∈ Metric.closedBall w₀ δ := Metric.ball_subset_closedBall hwB
      have hwim : δ ≤ w.im := by
        have habs := (Complex.abs_im_le_norm (w - w₀)).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hwCl)
        have hδ_def : δ = w₀.im / 2 := rfl
        rw [Complex.sub_im, abs_le] at habs; linarith [habs.1, hw0_pos, hδ_def]
      refine ⟨(hM1 w hwCl).trans ((le_abs_self M1).trans (by linarith [le_max_left (|M1| + 1) ((|M2| + 1) / δ)])), ?_⟩
      have hvle : |V w| ≤ |M2| := by simpa [Real.norm_eq_abs] using (hM2 w hwCl).trans (le_abs_self M2)
      calc |V w| ≤ |M2| + 1 := by linarith
        _ = ((|M2| + 1) / δ) * δ := by field_simp [hδpos.ne']
        _ ≤ max (|M1| + 1) ((|M2| + 1) / δ) * w.im :=
            mul_le_mul (le_max_right _ _) hwim hδpos.le (by positivity)
    · -- Boundary point `w₀.im = 0`: split into Case 1 (`∃ x₀, 3*o.R/2 < |x₀| ∧ reflectMapOut k x₀ = w₀`) vs Case 2!
      have hw0_im : w₀.im = 0 := hw0_zero.symm
      by_cases hCase1 : ∃ x₀ : ℝ, 3 * o.R / 2 < |x₀| ∧ reflectMapOut k (x₀ : ℂ) = w₀
      · obtain ⟨x₀, hx0_gt, hx0_eq⟩ := hCase1
        set ρ₀ := (|x₀| - o.R) / 2
        have hρ0_pos : 0 < ρ₀ := by dsimp only [ρ₀]; linarith
        have hdisj : Disjoint (Metric.ball (x₀ : ℂ) ρ₀) (QuantumZipper.fwdHull Wc s) := by
          rw [Set.disjoint_left]
          intro z hzB hzK
          have h1 := mem_closedBall_zero_iff.1 (hK hzK)
          have h2 : ‖z - (x₀ : ℂ)‖ < ρ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hzB
          have h3 := norm_sub_norm_le (x₀ : ℂ) z
          have hρ_def : ρ₀ = (|x₀| - o.R) / 2 := rfl
          rw [hρ_def] at h2
          rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs] at h3
          linarith [h1, h2, h3, hx0_gt, hR]
        obtain ⟨G, hGd, hGS, hGconj, hGx, -, hGinj, hGup, hGlo, hGreal⟩ :=
          ConformalImageFull.IsMapOut.exists_reflection_full hKH hg hρ0_pos hdisj
        set rG := ρ₀ / 2
        have hrG_pos : 0 < rG := by positivity
        have hGx_eq : G (x₀ : ℂ) = w₀ := hGx.trans (by rw [← reflectMapOut_of_eq k (by simp), hx0_eq])
        have hGdnz : deriv G (x₀ : ℂ) ≠ 0 :=
          QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hGd hGinj (mem_ball_self hrG_pos)
        have hstrict : HasStrictDerivAt G (deriv G (x₀ : ℂ)) (x₀ : ℂ) :=
          (hGd.analyticOnNhd isOpen_ball (x₀ : ℂ) (mem_ball_self hrG_pos)).hasStrictDerivAt
        let φh : OpenPartialHomeomorph ℂ ℂ :=
          (hstrict.hasStrictFDerivAt_equiv hGdnz).toOpenPartialHomeomorph G
        let Hinv : ℂ → ℂ := φh.symm
        have hw0_tgt : w₀ ∈ φh.target := by
          rw [← hGx_eq]
          exact (hstrict.hasStrictFDerivAt_equiv hGdnz).image_mem_toOpenPartialHomeomorph_target
        have hHinv_0 : Hinv w₀ = (x₀ : ℂ) := by
          rw [← hGx_eq]
          exact (hstrict.hasStrictFDerivAt_equiv hGdnz).localInverse_apply_image
        have hHinv_cont : ContinuousAt Hinv w₀ := φh.continuousAt_symm hw0_tgt
        -- Shrink to a ball `ball w₀ δ₁` inside `φh.target` where `Hinv` lands in `ball x₀ (rG / 2) ∩ {|z.im| < 6*o.R}` and `deriv G ≠ 0`
        have hev_all : ∀ᶠ w in 𝓝 w₀,
            w ∈ φh.target ∧ Hinv w ∈ Metric.ball (x₀ : ℂ) (rG / 2) ∧
              |(Hinv w).im| < 6 * o.R ∧ deriv G (Hinv w) ≠ 0 := by
          have h1 : ∀ᶠ w in 𝓝 w₀, w ∈ φh.target := φh.open_target.mem_nhds hw0_tgt
          have h2 : ∀ᶠ w in 𝓝 w₀, Hinv w ∈ Metric.ball (x₀ : ℂ) (rG / 2) ∧ |(Hinv w).im| < 6 * o.R := by
            have hopen : IsOpen (Metric.ball (x₀ : ℂ) (rG / 2) ∩ {z : ℂ | |z.im| < 6 * o.R}) :=
              isOpen_ball.inter (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
            have hmem : Hinv w₀ ∈ Metric.ball (x₀ : ℂ) (rG / 2) ∩ {z : ℂ | |z.im| < 6 * o.R} := by
              rw [hHinv_0]; exact ⟨mem_ball_self (by positivity), by simp; linarith⟩
            exact hHinv_cont.eventually (hopen.mem_nhds hmem)
          have h3 : ∀ᶠ w in 𝓝 w₀, deriv G (Hinv w) ≠ 0 := by
            have hd_ne : ∀ᶠ z in 𝓝 (x₀ : ℂ), deriv G z ≠ 0 :=
              ((hGd.deriv isOpen_ball).continuousOn.continuousAt
                (isOpen_ball.mem_nhds (mem_ball_self hrG_pos))).eventually_ne hGdnz
            rw [← hHinv_0] at hd_ne
            exact hHinv_cont.eventually hd_ne
          filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
          exact ⟨hw1, hw2.1, hw2.2, hw3⟩
        obtain ⟨δ₁, hδ1_pos, hδ1⟩ := Metric.eventually_nhds_iff.1 hev_all
        set δ := min δ₁ ((k o.z).im / 2)
        have hδ_pos : 0 < δ := lt_min hδ1_pos (by linarith)
        have hBall : ∀ w ∈ Metric.ball w₀ δ,
            w ∈ φh.target ∧ Hinv w ∈ Metric.ball (x₀ : ℂ) (rG / 2) ∧
              |(Hinv w).im| < 6 * o.R ∧ deriv G (Hinv w) ≠ 0 := fun w hw =>
          hδ1 (lt_of_lt_of_le (Metric.mem_ball.1 hw) (min_le_left _ _))
        have hG_Hinv_on : ∀ w ∈ Metric.ball w₀ δ, G (Hinv w) = w := fun w hw =>
          φh.right_inv (hBall w hw).1
        have hHinv_diff : DifferentiableOn ℂ Hinv (Metric.ball w₀ δ) := fun w hw => by
          obtain ⟨hwt, hwb, _, hwd⟩ := hBall w hw
          have hwb' : Hinv w ∈ Metric.ball (x₀ : ℂ) rG := Metric.ball_subset_ball (by linarith) hwb
          have hGw : HasDerivAt G (deriv G (Hinv w)) (Hinv w) :=
            (hGd.differentiableAt (isOpen_ball.mem_nhds hwb')).hasDerivAt
          exact (φh.hasDerivAt_symm hwt hwd hGw).differentiableAt.differentiableWithinAt
        -- On `ball w₀ δ ∩ H`, `Hinv w = k_inv w`; on `ball w₀ δ ∩ ℝ`, `(Hinv w).im = 0`!
        have hHinv_eq_kinv : ∀ w ∈ Metric.ball w₀ δ ∩ QuantumZipper.H, Hinv w = k_inv w := by
          intro w ⟨hwB, hwH⟩
          have hwb : Hinv w ∈ Metric.ball (x₀ : ℂ) rG := Metric.ball_subset_ball (by show rG / 2 ≤ rG; linarith) (hBall w hwB).2.1
          have hGw : G (Hinv w) = w := hG_Hinv_on w hwB
          have hpos : 0 < (Hinv w).im := by
            rcases lt_trichotomy (Hinv w).im 0 with hneg | hzero | hpos
            · have := hGlo (Hinv w) hwb hneg; rw [hGw] at this; linarith [show 0 < w.im from hwH]
            · have := hGreal (Hinv w) hwb hzero; rw [hGw] at this; linarith [show 0 < w.im from hwH]
            · exact hpos
          have hzD : Hinv w ∈ D_s :=
            ⟨hpos, fun hm => Set.disjoint_left.1 hdisj (Metric.ball_subset_ball (by show rG ≤ ρ₀; dsimp only [rG]; linarith) hwb) hm⟩
          have hk_eq : k (Hinv w) = w := by rw [← hGS ⟨hwb, hpos⟩, hGw]
          rw [← hkinv_k (Hinv w) hzD, hk_eq]
        have hHinv_real : ∀ w ∈ Metric.ball w₀ δ, w.im = 0 → (Hinv w).im = 0 := by
          intro w hwB hwim
          have hwb : Hinv w ∈ Metric.ball (x₀ : ℂ) rG := Metric.ball_subset_ball (by show rG / 2 ≤ rG; linarith) (hBall w hwB).2.1
          have hGw : G (Hinv w) = w := hG_Hinv_on w hwB
          rcases lt_trichotomy (Hinv w).im 0 with hneg | hzero | hpos
          · have := hGlo (Hinv w) hwb hneg; rw [hGw, hwim] at this; linarith
          · exact hzero
          · have := hGup (Hinv w) hwb hpos; rw [hGw, hwim] at this; linarith
        -- Smooth extension `Vext` across `ℝ` on `ball w₀ δ`:
        let Vext : ℂ → ℝ := fun w =>
          ρ (Hinv w) * ((openingCutoff o (Hinv w) - 1) * targetDiff (o.a.strength q) b o.z (Hinv w) +
            targetDiff (o.a.strength q) b (k o.z) w)
        have hVext_eq : ∀ w ∈ Metric.ball w₀ δ ∩ QuantumZipper.H, V w = Vext w := by
          intro w ⟨hwB, hwH⟩
          have hHeq := hHinv_eq_kinv w ⟨hwB, hwH⟩
          have hzim : (k_inv w).im < 6 * o.R := by
            rw [← hHeq]; exact (le_abs_self _).trans_lt (hBall w hwB).2.2.1
          dsimp only [V, Vext, gB, Pφ, openingShift]
          rw [hHeq, hEq ⟨hkinv_maps hwH, hzim⟩]
          dsimp only
          rw [show QuantumZipper.fwdMap Wc s (k_inv w) + (Wc s : ℂ) = k (k_inv w) from rfl,
            hk_kinv w hwH]
          ring
        have hVext_real : ∀ w ∈ Metric.ball w₀ δ, w.im = 0 → Vext w = 0 := by
          intro w hwB hwim
          have hH_im : (Hinv w).im = 0 := hHinv_real w hwB hwim
          have hHw : Hinv w = ((Hinv w).re : ℂ) := Complex.ext rfl (by simp [hH_im])
          have hw_r : w = (w.re : ℂ) := Complex.ext rfl (by simp [hwim])
          dsimp only [Vext]
          rw [hHw, targetDiff_real (o.a.strength q) b (by linarith), hw_r,
            targetDiff_real (o.a.strength q) b (by linarith)]
          ring
        have hVext_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Vext (Metric.ball w₀ δ) := by
          intro w hwB
          have hH_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Hinv w :=
            (hHinv_diff.analyticOnNhd isOpen_ball w hwB).restrictScalars.contDiffAt
          have hρ_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => ρ (Hinv u)) w :=
            (contDiff_bumpBall (2 * R_inf)).contDiffAt.comp w hH_cd
          have hcut_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => openingCutoff o (Hinv u) - 1) w :=
            ((contDiff_openingCutoff o).contDiffAt.comp w hH_cd).sub contDiffAt_const
          have htd1_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun u => targetDiff (o.a.strength q) b o.z (Hinv u)) w :=
            ((_root_.HarmonicAt.analyticAt (harmonicOnNhd_targetDiff_strip (o.a.strength q) b (by linarith) (Hinv w)
              (lt_trans (hBall w hwB).2.2.1 (by linarith)))).contDiffAt).comp w hH_cd
          have hwim_lt : |w.im| < (k o.z).im := by
            have h1 := (Complex.abs_im_le_norm (w - w₀)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hwB)
            rw [Complex.sub_im, hw0_im, sub_zero] at h1
            have h2 : δ ≤ (k o.z).im / 2 := min_le_right _ _
            have h3 : 0 < (k o.z).im := by linarith
            linarith
          have htd2_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (targetDiff (o.a.strength q) b (k o.z)) w :=
            (_root_.HarmonicAt.analyticAt (harmonicOnNhd_targetDiff_strip (o.a.strength q) b (by linarith) w hwim_lt)).contDiffAt
          exact (hρ_cd.mul ((hcut_cd.mul htd1_cd).add htd2_cd)).contDiffWithinAt
        obtain ⟨M, hM⟩ := (isCompact_closedBall w₀ (δ / 2)).exists_bound_of_continuousOn
          ((hVext_cd.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono
            (Metric.closedBall_subset_ball (by linarith)))
        refine ⟨δ / 2, by positivity, |M| + 1, by positivity, fun w ⟨hwB, hwH⟩ => ?_⟩
        have hopen_inter : Metric.ball w₀ δ ∩ QuantumZipper.H ∈ 𝓝 w :=
          (isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds ⟨Metric.ball_subset_ball (by linarith) hwB, hwH⟩
        have hev : V =ᶠ[𝓝 w] Vext := Eventually.mono hopen_inter fun u hu => hVext_eq u hu
        rw [hev.fderiv_eq, hVext_eq w ⟨Metric.ball_subset_ball (by linarith) hwB, hwH⟩]
        have h1 : ‖fderiv ℝ Vext w‖ ≤ |M| + 1 :=
          (hM w (Metric.ball_subset_closedBall hwB)).trans (by linarith [le_abs_self M])
        refine ⟨h1, ?_⟩
        -- MVT along vertical segment from `(w.re : ℂ)` to `w` inside `closedBall w₀ (δ / 2)`!
        have hseg_in : ∀ t ∈ Icc (0 : ℝ) w.im, ((w.re : ℂ) + (t : ℂ) * I) ∈ Metric.closedBall w₀ (δ / 2) := fun t ht => by
          have hw_dist : ‖w - w₀‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hwB
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hnsq : ‖((w.re : ℂ) + (t : ℂ) * I) - w₀‖ ^ 2 ≤ ‖w - w₀‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
              Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
              Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im, mul_zero, add_zero, hw0_im, sub_zero]
            nlinarith [ht.1, ht.2]
          exact (le_of_sq_le_sq hnsq (norm_nonneg _)).trans hw_dist.le
        let seg : ℝ → ℝ := fun t => Vext ((w.re : ℂ) + (t : ℂ) * I)
        have hseg_d : ∀ t ∈ Icc (0 : ℝ) w.im,
            HasDerivAt seg (fderiv ℝ Vext ((w.re : ℂ) + (t : ℂ) * I) I) t := fun t ht => by
          have hpath : HasDerivAt (fun r : ℝ => (w.re : ℂ) + (r : ℂ) * I) I t :=
            ((hasDerivAt_const t (w.re : ℂ)).add (Complex.ofRealCLM.hasDerivAt.mul_const I)).congr_deriv (by simp)
          exact ((hVext_cd.contDiffAt (isOpen_ball.mem_nhds
            (Metric.closedBall_subset_ball (by linarith) (hseg_in t ht)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hpath
        have hmvt := (convex_Icc (0 : ℝ) w.im).norm_image_sub_le_of_norm_deriv_le
          (f := seg) (C := |M| + 1)
          (fun t ht => (hseg_d t ht).differentiableAt)
          (fun t ht => by
            rw [(hseg_d t ht).deriv]
            have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ Vext ((w.re : ℂ) + (t : ℂ) * I)) I
            rw [Complex.norm_I, mul_one] at hle
            exact hle.trans ((hM ((w.re : ℂ) + (t : ℂ) * I) (hseg_in t ht)).trans (by linarith [le_abs_self M])))
          (left_mem_Icc.2 (show 0 < w.im from hwH).le) (right_mem_Icc.2 (show 0 < w.im from hwH).le)
        have hseg0 : seg 0 = 0 := by
          dsimp only [seg]
          exact hVext_real _ (Metric.closedBall_subset_ball (by linarith)
            (hseg_in 0 (left_mem_Icc.2 (show 0 < w.im from hwH).le))) (by simp)
        have hseg_end : seg w.im = Vext w := by
          dsimp only [seg]; congr 1; apply Complex.ext <;> simp
        rw [hseg_end, hseg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (show 0 < w.im from hwH)] at hmvt
        exact hmvt
      · -- Case 2: `∀ x₀ : ℝ, 3 * o.R / 2 < |x₀| → reflectMapOut k x₀ ≠ w₀`!
        -- Then `V w = targetDiff (o.a.strength q) b (k o.z) w` on `ball w₀ δ ∩ H` for small `δ > 0`!
        push_neg at hCase1
        -- Pick `R_C > 2 * o.R` with `‖reflectMapOut k z - z‖ ≤ 1` for `‖z‖ ≥ R_C`
        obtain ⟨R_C0, hRC0⟩ := exists_norm_reflectMapOut_sub_le hKH hg (x := 0) (by simpa using hK) zero_lt_one
        let R_C : ℝ := max (max R_C0 (2 * o.R + 1)) (‖w₀‖ + 2)
        -- Compact set `C := {z ∈ Hbar | 2 * o.R ≤ ‖z‖ ∧ ‖z‖ ≤ R_C}`
        let C : Set ℂ := QuantumZipper.Hbar ∩ {z : ℂ | 2 * o.R ≤ ‖z‖} ∩ Metric.closedBall (0 : ℂ) R_C
        have hC_comp : IsCompact C :=
          (isCompact_closedBall (0 : ℂ) R_C).of_isClosed_subset
            (((isClosed_le continuous_const Complex.continuous_im).inter
              (isClosed_le continuous_const continuous_norm)).inter isClosed_closedBall)
            inter_subset_right
        have hG_cont_C : ContinuousOn (reflectMapOut k) C := fun z hzC =>
          (differentiableAt_reflectMapOut hKH hg (x := 0) (by simpa using hK)
            (show o.R < ‖z - (0 : ℝ)‖ by
              rw [Complex.ofReal_zero, sub_zero]
              have h2 : 2 * o.R ≤ ‖z‖ := hzC.1.2
              linarith [hR])).continuousAt.continuousWithinAt
        have hG_ne_w0 : ∀ z ∈ C, reflectMapOut k z ≠ w₀ := by
          intro z ⟨⟨hzHbar, hz2R⟩, _⟩
          rcases lt_or_eq_of_le (show 0 ≤ z.im from hzHbar) with hzpos | hzzero
          · intro heq
            rw [reflectMapOut_of_pos k hzpos] at heq
            have : 0 < (k z).im := hk_bij.mapsTo ⟨hzpos, fun hm => by
              have hle : ‖z‖ ≤ o.R := mem_closedBall_zero_iff.1 (hK hm)
              have hz2 : 2 * o.R ≤ ‖z‖ := hz2R
              linarith [hR]⟩
            rw [heq, hw0_im] at this; exact lt_irrefl 0 this
          · have hzreal : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzzero.symm])
            have hgt : 3 * o.R / 2 < |z.re| := by
              have hz2 : 2 * o.R ≤ ‖z‖ := hz2R
              rw [hzreal, Complex.norm_real, Real.norm_eq_abs] at hz2; linarith [hR]
            rw [hzreal]; exact hCase1 z.re hgt
        -- Positive distance `δ₁ := min 1 (inf_{z ∈ C} ‖reflectMapOut k z - w₀‖)`!
        have hδ1_ex : ∃ δ₁ > 0, ∀ z ∈ QuantumZipper.H, 2 * o.R ≤ ‖z‖ → δ₁ ≤ ‖k z - w₀‖ := by
          by_cases hCne : C.Nonempty
          · obtain ⟨z0, hz0C, hz0min⟩ := hC_comp.exists_isMinOn hCne
              ((hG_cont_C.sub continuousOn_const).norm)
            have hpos0 : 0 < ‖reflectMapOut k z0 - w₀‖ :=
              norm_pos_iff.2 (sub_ne_zero.2 (hG_ne_w0 z0 hz0C))
            refine ⟨min 1 ‖reflectMapOut k z0 - w₀‖, lt_min zero_lt_one hpos0, fun z hzH hz2R => ?_⟩
            by_cases hzRC : ‖z‖ ≤ R_C
            · have hzC : z ∈ C := ⟨⟨(show 0 < z.im from hzH).le, hz2R⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hzRC⟩
              have hmin : ‖reflectMapOut k z0 - w₀‖ ≤ ‖reflectMapOut k z - w₀‖ := hz0min hzC
              rw [reflectMapOut_of_pos k hzH] at hmin
              exact (min_le_right _ _).trans hmin
            · push_neg at hzRC
              have h1 := hRC0 z (by linarith [le_max_left R_C0 (2 * o.R + 1), le_max_left (max R_C0 (2 * o.R + 1)) (‖w₀‖ + 2)])
              rw [reflectMapOut_of_pos k hzH] at h1
              have h2 : ‖w₀‖ + 2 < ‖z‖ := (le_max_right _ _).trans_lt hzRC
              have h3 : ‖k z - w₀‖ ≥ ‖z‖ - ‖k z - z‖ - ‖w₀‖ := by
                have ha := norm_sub_norm_le z w₀
                have hb := norm_sub_le (z - w₀) (z - k z)
                rw [show (z - w₀) - (z - k z) = k z - w₀ by ring, norm_sub_rev z (k z)] at hb
                have hc := norm_sub_norm_le (z - w₀) (k z - z)
                have hd : ‖(z - w₀) + (k z - z)‖ = ‖k z - w₀‖ := by ring_nf
                have := norm_sub_le (z - w₀) (z - k z)
                have htri : ‖z - w₀‖ ≤ ‖k z - w₀‖ + ‖k z - z‖ := by
                  calc ‖z - w₀‖ = ‖(k z - w₀) - (k z - z)‖ := by ring_nf
                    _ ≤ ‖k z - w₀‖ + ‖k z - z‖ := norm_sub_le _ _
                linarith
              exact (min_le_left _ _).trans (by linarith)
          · refine ⟨1, zero_lt_one, fun z hzH hz2R => ?_⟩
            have hzRC : R_C < ‖z‖ := by
              by_contra hle; push_neg at hle
              exact hCne ⟨z, ⟨(show 0 < z.im from hzH).le, hz2R⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hle⟩
            have h1 := hRC0 z (by linarith [le_max_left R_C0 (2 * o.R + 1), le_max_left (max R_C0 (2 * o.R + 1)) (‖w₀‖ + 2)])
            rw [reflectMapOut_of_pos k hzH] at h1
            have h2 : ‖w₀‖ + 2 < ‖z‖ := (le_max_right _ _).trans_lt hzRC
            have htri : ‖z - w₀‖ ≤ ‖k z - w₀‖ + ‖k z - z‖ := by
              calc ‖z - w₀‖ = ‖(k z - w₀) - (k z - z)‖ := by ring_nf
                _ ≤ ‖k z - w₀‖ + ‖k z - z‖ := norm_sub_le _ _
            linarith [norm_sub_norm_le z w₀]
        obtain ⟨δ₁, hδ1_pos, hδ1⟩ := hδ1_ex
        set δ := min δ₁ ((k o.z).im / 2)
        have hδ_pos : 0 < δ := lt_min hδ1_pos (by linarith)
        -- On `ball w₀ δ ∩ H`, `‖k_inv w‖ < 2 * o.R`, so `V w = targetDiff (o.a.strength q) b (k o.z) w`!
        have hV_eq_td : ∀ w ∈ Metric.ball w₀ δ ∩ QuantumZipper.H,
            V w = targetDiff (o.a.strength q) b (k o.z) w := by
          intro w ⟨hwB, hwH⟩
          have hnorm_lt : ‖k_inv w‖ < 2 * o.R := by
            by_contra hge; push_neg at hge
            have h1 := hδ1 (k_inv w) (hkinv_maps hwH).1 hge
            rw [hk_kinv w hwH] at h1
            have h2 : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hwB
            linarith [min_le_left δ₁ ((k o.z).im / 2)]
          have hz_im : (k_inv w).im < 6 * o.R :=
            (Complex.im_le_norm _).trans_lt (by linarith)
          dsimp only [V, gB, Pφ]
          rw [hρ1 _ (by linarith), one_mul, openingShift_eq_targetDiff hR q b hnorm_lt.le,
            hEq ⟨hkinv_maps hwH, hz_im⟩]
          dsimp only
          rw [show QuantumZipper.fwdMap Wc s (k_inv w) + (Wc s : ℂ) = k (k_inv w) from rfl,
            hk_kinv w hwH]
          ring
        -- `targetDiff` is smooth on `closedBall w₀ (δ / 2)` and vanishes on `ℝ`!
        have htd_sub : Metric.closedBall w₀ (δ / 2) ⊆ {w : ℂ | |w.im| < (k o.z).im} := fun w hw => by
          have h1 := (Complex.abs_im_le_norm (w - w₀)).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hw)
          rw [Complex.sub_im, hw0_im, sub_zero] at h1
          have h2 : δ ≤ (k o.z).im / 2 := min_le_right _ _
          show |w.im| < (k o.z).im; linarith
        have htd_cd : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (targetDiff (o.a.strength q) b (k o.z))
            {w : ℂ | |w.im| < (k o.z).im} := fun w hw =>
          (_root_.HarmonicAt.analyticAt (harmonicOnNhd_targetDiff_strip (o.a.strength q) b (by linarith) w hw)).contDiffAt.contDiffWithinAt
        obtain ⟨M, hM⟩ := (isCompact_closedBall w₀ (δ / 2)).exists_bound_of_continuousOn
          ((htd_cd.continuousOn_fderiv_of_isOpen
            (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const) (by simp)).mono htd_sub)
        refine ⟨δ / 2, by positivity, |M| + 1, by positivity, fun w ⟨hwB, hwH⟩ => ?_⟩
        have hopen_inter : Metric.ball w₀ δ ∩ QuantumZipper.H ∈ 𝓝 w :=
          (isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds ⟨Metric.ball_subset_ball (by linarith) hwB, hwH⟩
        have hev : V =ᶠ[𝓝 w] targetDiff (o.a.strength q) b (k o.z) :=
          Eventually.mono hopen_inter fun u hu => hV_eq_td u hu
        rw [hev.fderiv_eq, hV_eq_td w ⟨Metric.ball_subset_ball (by linarith) hwB, hwH⟩]
        have h1 : ‖fderiv ℝ (targetDiff (o.a.strength q) b (k o.z)) w‖ ≤ |M| + 1 :=
          (hM w (Metric.ball_subset_closedBall hwB)).trans (by linarith [le_abs_self M])
        refine ⟨h1, ?_⟩
        -- MVT along vertical segment from `(w.re : ℂ)` to `w` inside `closedBall w₀ (δ / 2)`!
        have hseg_in : ∀ t ∈ Icc (0 : ℝ) w.im, ((w.re : ℂ) + (t : ℂ) * I) ∈ Metric.closedBall w₀ (δ / 2) := fun t ht => by
          have hw_dist : ‖w - w₀‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hwB
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hnsq : ‖((w.re : ℂ) + (t : ℂ) * I) - w₀‖ ^ 2 ≤ ‖w - w₀‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
              Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
              Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
              Complex.sub_im, Complex.add_im, zero_add, Complex.mul_im, mul_zero, add_zero, hw0_im, sub_zero]
            nlinarith [ht.1, ht.2]
          exact (le_of_sq_le_sq hnsq (norm_nonneg _)).trans hw_dist.le
        let seg : ℝ → ℝ := fun t => targetDiff (o.a.strength q) b (k o.z) ((w.re : ℂ) + (t : ℂ) * I)
        have hseg_d : ∀ t ∈ Icc (0 : ℝ) w.im,
            HasDerivAt seg (fderiv ℝ (targetDiff (o.a.strength q) b (k o.z)) ((w.re : ℂ) + (t : ℂ) * I) I) t := fun t ht => by
          have hpath : HasDerivAt (fun r : ℝ => (w.re : ℂ) + (r : ℂ) * I) I t :=
            ((hasDerivAt_const t (w.re : ℂ)).add (Complex.ofRealCLM.hasDerivAt.mul_const I)).congr_deriv (by simp)
          exact ((htd_cd.contDiffAt ((isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
            (htd_sub (hseg_in t ht)))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hpath
        have hmvt := (convex_Icc (0 : ℝ) w.im).norm_image_sub_le_of_norm_deriv_le
          (f := seg) (C := |M| + 1)
          (fun t ht => (hseg_d t ht).differentiableAt)
          (fun t ht => by
            rw [(hseg_d t ht).deriv]
            have hle := ContinuousLinearMap.le_opNorm (fderiv ℝ (targetDiff (o.a.strength q) b (k o.z)) ((w.re : ℂ) + (t : ℂ) * I)) I
            rw [Complex.norm_I, mul_one] at hle
            exact hle.trans ((hM ((w.re : ℂ) + (t : ℂ) * I) (hseg_in t ht)).trans (by linarith [le_abs_self M])))
          (left_mem_Icc.2 (show 0 < w.im from hwH).le) (right_mem_Icc.2 (show 0 < w.im from hwH).le)
        have hseg0 : seg 0 = 0 := by
          dsimp only [seg]
          rw [Complex.ofReal_zero, zero_mul, add_zero]
          exact targetDiff_real (o.a.strength q) b (by linarith) w.re
        have hseg_end : seg w.im = targetDiff (o.a.strength q) b (k o.z) w := by
          dsimp only [seg]; congr 1; apply Complex.ext <;> simp
        rw [hseg_end, hseg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (show 0 < w.im from hwH)] at hmvt
        exact hmvt
  -- Extract a uniform bound `C_B > 0` on `H` by finite compactness cover of `Hbar ∩ closedBall 0 R_B`!
  have hV_unif : ∃ CB > 0,
      (∀ w ∈ QuantumZipper.H, |V w| ≤ CB / (1 + ‖w‖)) ∧
      (∀ w ∈ QuantumZipper.H, ‖fderiv ℝ V w‖ ≤ CB / (1 + ‖w‖ ^ 2)) ∧
      (∀ w ∈ QuantumZipper.H, |V w| ≤ CB * w.im / (1 + w.re ^ 2)) := by
    choose δ hδ_pos C hC_pos hbd using hV_loc_bd
    let S_B : Set ℂ := QuantumZipper.Hbar ∩ Metric.closedBall (0 : ℂ) R_B
    have hcomp : IsCompact S_B :=
      (isCompact_closedBall (0 : ℂ) R_B).of_isClosed_subset
        ((isClosed_le continuous_const Complex.continuous_im).inter isClosed_closedBall)
        inter_subset_right
    have hcov : S_B ⊆
        ⋃ p : {w₀ // w₀ ∈ S_B}, Metric.ball p.1 (δ p.1 p.2) :=
      fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self (hδ_pos w hw)⟩
    obtain ⟨F, hFcov⟩ := hcomp.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
    have h0_mem : (0 : ℂ) ∈ S_B :=
      ⟨by simp [QuantumZipper.Hbar], mem_closedBall_self hRB_pos.le⟩
    have hFne : F.Nonempty := by
      obtain ⟨p, hpF, -⟩ := mem_iUnion₂.1 (hFcov h0_mem)
      exact ⟨p, hpF⟩
    let Cmax : ℝ := F.sup' hFne (fun p => C p.1 p.2)
    have hCmax_pos : 0 < Cmax := by
      obtain ⟨p, hpF, -⟩ := mem_iUnion₂.1 (hFcov h0_mem)
      exact (hC_pos p.1 p.2).trans_le (Finset.le_sup' (fun p => C p.1 p.2) hpF)
    let CB : ℝ := Cmax * (1 + R_B ^ 2) * (1 + R_B) + 1
    have hCB_pos : 0 < CB := by dsimp only [CB]; positivity
    have hloc_all : ∀ w ∈ QuantumZipper.H, ‖w‖ ≤ R_B → ‖fderiv ℝ V w‖ ≤ Cmax ∧ |V w| ≤ Cmax * w.im := by
      intro w hwH hwR
      have hwmem : w ∈ S_B :=
        ⟨(show 0 < w.im from hwH).le, by simpa [Metric.mem_closedBall, dist_zero_right] using hwR⟩
      obtain ⟨p, hpF, hwp⟩ := mem_iUnion₂.1 (hFcov hwmem)
      have h1 := hbd p.1 p.2 w ⟨hwp, hwH⟩
      have hle : C p.1 p.2 ≤ Cmax := Finset.le_sup' (fun p => C p.1 p.2) hpF
      exact ⟨h1.1.trans hle, h1.2.trans (mul_le_mul_of_nonneg_right hle (show 0 < w.im from hwH).le)⟩
    refine ⟨CB, hCB_pos, fun w hwH => ?_, fun w hwH => ?_, fun w hwH => ?_⟩
    · by_cases hwR : ‖w‖ ≤ R_B
      · have h1 := (hloc_all w hwH hwR).2
        have hy : w.im ≤ R_B := (Complex.im_le_norm w).trans hwR
        rw [le_div_iff₀ (by positivity)]
        calc |V w| * (1 + ‖w‖) ≤ (Cmax * w.im) * (1 + R_B) :=
              mul_le_mul h1 (by linarith) (by positivity) (mul_nonneg hCmax_pos.le (show 0 < w.im from hwH).le)
          _ ≤ (Cmax * R_B) * (1 + R_B) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hCmax_pos.le) (by positivity)
          _ ≤ Cmax * (1 + R_B ^ 2) * (1 + R_B) + 1 := by
              have hrb : R_B ≤ 1 + R_B ^ 2 := by nlinarith [sq_nonneg (R_B - 1)]
              nlinarith [mul_le_mul_of_nonneg_left hrb hCmax_pos.le, hRB_pos]
      · push_neg at hwR; rw [hV_zero_out w hwH hwR.le, abs_zero]; positivity
    · by_cases hwR : ‖w‖ < R_B
      · have h1 := (hloc_all w hwH hwR.le).1
        rw [le_div_iff₀ (by positivity)]
        have hsq : 1 + ‖w‖ ^ 2 ≤ 1 + R_B ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg w) hwR.le 2; linarith
        calc ‖fderiv ℝ V w‖ * (1 + ‖w‖ ^ 2) ≤ Cmax * (1 + R_B ^ 2) :=
              mul_le_mul h1 hsq (by positivity) hCmax_pos.le
          _ ≤ Cmax * (1 + R_B ^ 2) * (1 + R_B) + 1 := by
              nlinarith [mul_nonneg hCmax_pos.le (show (0 : ℝ) ≤ 1 + R_B ^ 2 by positivity), hRB_pos]
      · push_neg at hwR
        by_cases hwgt : R_B < ‖w‖
        · have hev : V =ᶠ[𝓝 w] fun _ => 0 :=
            Eventually.mono ((isOpen_lt continuous_const continuous_norm).inter QuantumZipper.isOpen_H |>.mem_nhds ⟨hwgt, hwH⟩)
              fun u hu => hV_zero_out u hu.2 hu.1.le
          rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; positivity
        · have hweq : ‖w‖ = R_B := le_antisymm (not_lt.1 hwgt) hwR
          have h1 := (hloc_all w hwH hweq.le).1
          rw [le_div_iff₀ (by positivity), hweq]
          calc ‖fderiv ℝ V w‖ * (1 + R_B ^ 2) ≤ Cmax * (1 + R_B ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ ≤ Cmax * (1 + R_B ^ 2) * (1 + R_B) + 1 := by
                nlinarith [mul_nonneg hCmax_pos.le (show (0 : ℝ) ≤ 1 + R_B ^ 2 by positivity), hRB_pos]
    · by_cases hwR : ‖w‖ ≤ R_B
      · have h1 := (hloc_all w hwH hwR).2
        have hxsq : 1 + w.re ^ 2 ≤ 1 + R_B ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg w.re) ((Complex.abs_re_le_norm w).trans hwR) 2
          rw [sq_abs] at this; linarith
        rw [le_div_iff₀ (by positivity)]
        calc |V w| * (1 + w.re ^ 2) ≤ (Cmax * w.im) * (1 + R_B ^ 2) :=
              mul_le_mul h1 hxsq (by positivity) (mul_nonneg hCmax_pos.le (show 0 < w.im from hwH).le)
          _ ≤ (Cmax * (1 + R_B ^ 2) * (1 + R_B) + 1) * w.im := by
              have h1' : Cmax * (1 + R_B ^ 2) ≤ Cmax * (1 + R_B ^ 2) * (1 + R_B) + 1 := by
                nlinarith [mul_nonneg hCmax_pos.le (show (0 : ℝ) ≤ 1 + R_B ^ 2 by positivity), hRB_pos]
              have := mul_le_mul_of_nonneg_right h1' (show 0 < w.im from hwH).le
              linarith
      · push_neg at hwR; rw [hV_zero_out w hwH hwR.le, abs_zero]
        exact div_nonneg (mul_nonneg hCB_pos.le (show 0 < w.im from hwH).le) (by positivity)
  obtain ⟨CB, hCB_pos, hV1, hV2, hV3⟩ := hV_unif
  obtain ⟨vB, hvB_eq, hvB_lim⟩ := exists_energy_approx_of_bounds hV_cd hCB_pos hV1 hV2 hV3
  -- Pull `vB n` back from `H` to `D_s` via `k` (`uB n z := if z ∈ D_s then vB n (k z) else 0`)!
  let uB_fn : ℕ → ℂ → ℝ := fun n z => if z ∈ D_s then vB n (k z) else 0
  have huB_supp : ∀ n, tsupport (uB_fn n) ⊆ D_s := by
    intro n
    have hcomp_img : IsCompact (k_inv '' tsupport (vB n : ℂ → ℝ)) :=
      (vB n).hasCompactSupport.image_of_continuousOn (hkinv_diff.continuousOn.mono (vB n).tsupport_subset)
    have hsub_img : tsupport (uB_fn n) ⊆ k_inv '' tsupport (vB n : ℂ → ℝ) := by
      refine closure_minimal (fun z hz => ?_) hcomp_img.isClosed
      rw [Function.mem_support] at hz
      by_cases hzD : z ∈ D_s
      · simp only [uB_fn, if_pos hzD] at hz
        exact ⟨k z, subset_tsupport _ hz, hkinv_k z hzD⟩
      · simp [uB_fn, hzD] at hz
    exact hsub_img.trans fun z hz => by
      rcases hz with ⟨w, hw, rfl⟩
      exact hkinv_maps ((vB n).tsupport_subset hw)
  have huB_comp : ∀ n, HasCompactSupport (uB_fn n) := by
    intro n
    have hcomp_img : IsCompact (k_inv '' tsupport (vB n : ℂ → ℝ)) :=
      (vB n).hasCompactSupport.image_of_continuousOn (hkinv_diff.continuousOn.mono (vB n).tsupport_subset)
    refine HasCompactSupport.of_support_subset_isCompact hcomp_img fun z hz => ?_
    rw [Function.mem_support] at hz
    by_cases hzD : z ∈ D_s
    · simp only [uB_fn, if_pos hzD] at hz
      exact ⟨k z, subset_tsupport _ hz, hkinv_k z hzD⟩
    · simp [uB_fn, hzD] at hz
  have huB_cd : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uB_fn n) := by
    intro n
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzD : z ∈ D_s
    · have hev : uB_fn n =ᶠ[𝓝 z] fun w => vB n (k w) :=
        Eventually.mono (hD_open.mem_nhds hzD) fun w hw => by
          have hwD : w ∈ D_s := hw
          simp only [uB_fn, if_pos hwD]
      exact (((vB n).contDiff.contDiffAt.comp z
        ((hk_diff.analyticOnNhd hD_open z hzD).restrictScalars.contDiffAt.of_le le_top)).congr_of_eventuallyEq hev)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun hm => hzD (huB_supp n hm))
  let uB : ℕ → HTest := fun n => ⟨uB_fn n, huB_cd n, huB_comp n, (huB_supp n).trans diff_subset⟩
  -- Combine `u n := vA n + uB n`!
  let u : ℕ → HTest := fun n => vA n + uB n
  have hu_supp : ∀ n, tsupport (u n : ℂ → ℝ) ⊆ D_s := fun n =>
    (tsupport_add (vA n : ℂ → ℝ) (uB n : ℂ → ℝ)).trans (union_subset (hvA_supp n) (huB_supp n))
  -- Energy convergence: `energy D_s (Pφ - u n) ≤ 2 * energy D_s (gA - vA n) + 2 * energy D_s (gB - uB n) → 0`!
  have huB_lim : Tendsto (fun n => energy D_s (fun z => gB z - uB n z)) atTop (𝓝 0) := by
    have heq : ∀ n, energy D_s (fun z => gB z - uB n z) = energy QuantumZipper.H (fun w => V w - vB n w) := fun n => by
      refine dirichletEnergyOn_comp_conformal hD_open hk_diff hk_bij ?_ ?_ fun z hzD => ?_
      · exact (((contDiff_bumpBall (2 * R_inf)).contDiffOn.mul hPφ_cd).sub (uB n).contDiff.contDiffOn).of_le (by simp)
      · exact (hV_cd.sub (vB n).contDiff.contDiffOn).of_le (by simp)
      · change gB z - (if z ∈ D_s then vB n (k z) else 0) = gB (k_inv (k z)) - vB n (k z)
        rw [if_pos hzD, hkinv_k z hzD]
    simpa only [heq] using hvB_lim
  have hvA_lim_D : Tendsto (fun n => energy D_s (fun z => gA z - vA n z)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => mul_nonneg (by positivity) (setIntegral_nonneg hD_open.measurableSet fun _ _ => sq_nonneg _))
      (fun n => ?_) hvA_lim
    unfold energy QuantumZipper.dirichletEnergyOn
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun _ h => h.1)
    -- `‖∇(gA - vA n)‖^2` is integrable on `H` since `energy H (gA - vA n) → 0` — wait: let's check directly!
    have hcdA : ContDiffOn ℝ 1 (fun z => gA z - vA n z) QuantumZipper.H :=
      (hgA_cd.of_le (by simp)).sub ((vA n).contDiff.of_le (by simp)).contDiffOn
    -- `‖∇(gA - vA n)‖^2 ≤ 2 ‖∇gA‖^2 + 2 ‖∇(vA n)‖^2`, both integrable on `H`!
    have h1 : IntegrableOn (fun z => ‖fderiv ℝ gA z‖ ^ 2) QuantumZipper.H := by
      have hprod : Integrable (fun z : ℂ => CA ^ 2 / ((1 + z.re ^ 2) * (1 + z.im ^ 2))) volume := by
        have h0 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
        have hp := (h0.mul_prod h0).const_mul (CA ^ 2)
        have heq := Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
          Complex.measurableEquivRealProd.measurableEmbedding
          (g := fun p : ℝ × ℝ => CA ^ 2 / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)))
        exact heq.2 (hp.congr (ae_of_all _ fun p => by simp only [div_eq_mul_inv, mul_inv]))
      refine hprod.integrableOn.mono'
        (((hgA_cd.continuousOn_fderiv_of_isOpen QuantumZipper.isOpen_H (by simp)).norm.pow 2).aestronglyMeasurable
          QuantumZipper.isOpen_H.measurableSet) ?_
      filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hzH
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      calc ‖fderiv ℝ gA z‖ ^ 2 ≤ (CA / (1 + ‖z‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgA2 z hzH) 2
        _ = CA ^ 2 / (1 + z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [div_pow, hnsq]; ring
        _ ≤ CA ^ 2 / ((1 + z.re ^ 2) * (1 + z.im ^ 2)) := by
            refine div_le_div_of_nonneg_left (sq_nonneg CA) (by positivity) ?_
            nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have h2 : IntegrableOn (fun z => ‖fderiv ℝ (vA n : ℂ → ℝ) z‖ ^ 2) QuantumZipper.H :=
      integrableOn_norm_fderiv_sq_of_HTest (vA n) QuantumZipper.H
    refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
      ((hcdA.continuousOn_fderiv_of_isOpen QuantumZipper.isOpen_H le_rfl).norm.pow 2 |>.aestronglyMeasurable
        QuantumZipper.isOpen_H.measurableSet) ?_
    filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hzH
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hfd : fderiv ℝ (fun w => gA w - vA n w) z = fderiv ℝ gA z - fderiv ℝ (vA n : ℂ → ℝ) z :=
      fderiv_sub ((hgA_cd.contDiffAt (QuantumZipper.isOpen_H.mem_nhds hzH)).differentiableAt (by simp))
        ((vA n).contDiff.differentiable (by simp) z)
    rw [hfd]
    have htri := norm_sub_le (fderiv ℝ gA z) (fderiv ℝ (vA n : ℂ → ℝ) z)
    calc ‖fderiv ℝ gA z - fderiv ℝ (vA n : ℂ → ℝ) z‖ ^ 2
        ≤ (‖fderiv ℝ gA z‖ + ‖fderiv ℝ (vA n : ℂ → ℝ) z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖fderiv ℝ gA z‖ ^ 2 + 2 * ‖fderiv ℝ (vA n : ℂ → ℝ) z‖ ^ 2 := by
          nlinarith [sq_nonneg (‖fderiv ℝ gA z‖ - ‖fderiv ℝ (vA n : ℂ → ℝ) z‖)]
  have hi_AB : ∀ n,
      IntegrableOn (fun z => ‖fderiv ℝ (fun w => gA w - vA n w) z‖ ^ 2) D_s ∧
      IntegrableOn (fun z => ‖fderiv ℝ (fun w => gB w - uB n w) z‖ ^ 2) D_s ∧
      IntegrableOn (fun z => ‖fderiv ℝ (fun w => Pφ w - u n w) z‖ ^ 2) D_s ∧
      (∀ z ∈ D_s, ‖fderiv ℝ (fun w => Pφ w - u n w) z‖ ^ 2 ≤
        2 * ‖fderiv ℝ (fun w => gA w - vA n w) z‖ ^ 2 + 2 * ‖fderiv ℝ (fun w => gB w - uB n w) z‖ ^ 2) := by
    intro n
    have hsplit : ∀ z ∈ D_s, fderiv ℝ (fun w => Pφ w - u n w) z =
        fderiv ℝ (fun w => gA w - vA n w) z + fderiv ℝ (fun w => gB w - uB n w) z := fun z hzD => by
      have hev : (fun w => Pφ w - u n w) = fun w => (gA w - vA n w) + (gB w - uB n w) := funext fun w => by
        change Pφ w - (vA n w + uB n w) = _; rw [hPφ_split w]; ring
      rw [hev]
      exact fderiv_add
        (((hgA_cd.contDiffAt (QuantumZipper.isOpen_H.mem_nhds hzD.1)).differentiableAt (by simp)).sub
          ((vA n).contDiff.differentiable (by simp) z))
        ((((contDiff_bumpBall (2 * R_inf)).differentiable (by simp) z).mul
          ((hPφ_cd.contDiffAt (hD_open.mem_nhds hzD)).differentiableAt (by simp))).sub
          ((uB n).contDiff.differentiable (by simp) z))
    have hpt : ∀ z ∈ D_s, ‖fderiv ℝ (fun w => Pφ w - u n w) z‖ ^ 2 ≤
        2 * ‖fderiv ℝ (fun w => gA w - vA n w) z‖ ^ 2 + 2 * ‖fderiv ℝ (fun w => gB w - uB n w) z‖ ^ 2 := fun z hzD => by
      rw [hsplit z hzD]
      have htri := norm_add_le (fderiv ℝ (fun w => gA w - vA n w) z) (fderiv ℝ (fun w => gB w - uB n w) z)
      nlinarith [sq_nonneg (‖fderiv ℝ (fun w => gA w - vA n w) z‖ - ‖fderiv ℝ (fun w => gB w - uB n w) z‖),
        norm_nonneg (fderiv ℝ (fun w => gA w - vA n w) z + fderiv ℝ (fun w => gB w - uB n w) z)]
    have hiA : IntegrableOn (fun z => ‖fderiv ℝ (fun w => gA w - vA n w) z‖ ^ 2) D_s := by
      have hcdA : ContDiffOn ℝ 1 (fun z => gA z - vA n z) QuantumZipper.H :=
        (hgA_cd.of_le (by simp)).sub ((vA n).contDiff.of_le (by simp)).contDiffOn
      have h1 : IntegrableOn (fun z => ‖fderiv ℝ gA z‖ ^ 2) QuantumZipper.H := by
        have hprod : Integrable (fun z : ℂ => CA ^ 2 / ((1 + z.re ^ 2) * (1 + z.im ^ 2))) volume := by
          have h0 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
          have hp := (h0.mul_prod h0).const_mul (CA ^ 2)
          have heq := Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
            Complex.measurableEquivRealProd.measurableEmbedding
            (g := fun p : ℝ × ℝ => CA ^ 2 / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)))
          exact heq.2 (hp.congr (ae_of_all _ fun p => by simp only [div_eq_mul_inv, mul_inv]))
        refine hprod.integrableOn.mono'
          (((hgA_cd.continuousOn_fderiv_of_isOpen QuantumZipper.isOpen_H (by simp)).norm.pow 2).aestronglyMeasurable
            QuantumZipper.isOpen_H.measurableSet) ?_
        filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with z hzH
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        calc ‖fderiv ℝ gA z‖ ^ 2 ≤ (CA / (1 + ‖z‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgA2 z hzH) 2
          _ = CA ^ 2 / (1 + z.re ^ 2 + z.im ^ 2) ^ 2 := by rw [div_pow, hnsq]; ring
          _ ≤ CA ^ 2 / ((1 + z.re ^ 2) * (1 + z.im ^ 2)) := by
              refine div_le_div_of_nonneg_left (sq_nonneg CA) (by positivity) ?_; nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      have h2 : IntegrableOn (fun z => ‖fderiv ℝ (vA n : ℂ → ℝ) z‖ ^ 2) QuantumZipper.H :=
        integrableOn_norm_fderiv_sq_of_HTest (vA n) QuantumZipper.H
      have hdomA : IntegrableOn (fun z => 2 * ‖fderiv ℝ gA z‖ ^ 2 + 2 * ‖fderiv ℝ (vA n : ℂ → ℝ) z‖ ^ 2) D_s :=
        IntegrableOn.mono_set ((h1.const_mul 2).add (h2.const_mul 2)) diff_subset
      refine hdomA.mono'
        ((hcdA.continuousOn_fderiv_of_isOpen QuantumZipper.isOpen_H le_rfl).norm.pow 2 |>.mono diff_subset |>.aestronglyMeasurable
          hD_open.measurableSet) ?_
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hzD
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hfd : fderiv ℝ (fun w => gA w - vA n w) z = fderiv ℝ gA z - fderiv ℝ (vA n : ℂ → ℝ) z :=
        fderiv_sub ((hgA_cd.contDiffAt (QuantumZipper.isOpen_H.mem_nhds hzD.1)).differentiableAt (by simp))
          ((vA n).contDiff.differentiable (by simp) z)
      rw [hfd]
      have htri := norm_sub_le (fderiv ℝ gA z) (fderiv ℝ (vA n : ℂ → ℝ) z)
      calc ‖fderiv ℝ gA z - fderiv ℝ (vA n : ℂ → ℝ) z‖ ^ 2
          ≤ (‖fderiv ℝ gA z‖ + ‖fderiv ℝ (vA n : ℂ → ℝ) z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * ‖fderiv ℝ gA z‖ ^ 2 + 2 * ‖fderiv ℝ (vA n : ℂ → ℝ) z‖ ^ 2 := by
            nlinarith [sq_nonneg (‖fderiv ℝ gA z‖ - ‖fderiv ℝ (vA n : ℂ → ℝ) z‖)]
    have hiB : IntegrableOn (fun z => ‖fderiv ℝ (fun w => gB w - uB n w) z‖ ^ 2) D_s := by
      have hH_int : IntegrableOn (fun w => ‖fderiv ℝ (fun y => V y - vB n y) w‖ ^ 2) QuantumZipper.H := by
        have h1 : IntegrableOn (fun w => ‖fderiv ℝ V w‖ ^ 2) QuantumZipper.H := by
          have hprod : Integrable (fun z : ℂ => CB ^ 2 / ((1 + z.re ^ 2) * (1 + z.im ^ 2))) volume := by
            have h0 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) volume := integrable_inv_one_add_sq
            have hp := (h0.mul_prod h0).const_mul (CB ^ 2)
            have heq := Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
              Complex.measurableEquivRealProd.measurableEmbedding
              (g := fun p : ℝ × ℝ => CB ^ 2 / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)))
            exact heq.2 (hp.congr (ae_of_all _ fun p => by simp only [div_eq_mul_inv, mul_inv]))
          refine hprod.integrableOn.mono'
            (((hV_cd.continuousOn_fderiv_of_isOpen QuantumZipper.isOpen_H (by simp)).norm.pow 2).aestronglyMeasurable
              QuantumZipper.isOpen_H.measurableSet) ?_
          filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with w hwH
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hnsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          calc ‖fderiv ℝ V w‖ ^ 2 ≤ (CB / (1 + ‖w‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hV2 w hwH) 2
            _ = CB ^ 2 / (1 + w.re ^ 2 + w.im ^ 2) ^ 2 := by rw [div_pow, hnsq]; ring
            _ ≤ CB ^ 2 / ((1 + w.re ^ 2) * (1 + w.im ^ 2)) := by
                refine div_le_div_of_nonneg_left (sq_nonneg CB) (by positivity) ?_; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
        have h2 : IntegrableOn (fun w => ‖fderiv ℝ (vB n : ℂ → ℝ) w‖ ^ 2) QuantumZipper.H :=
          integrableOn_norm_fderiv_sq_of_HTest (vB n) QuantumZipper.H
        have hcdV : ContDiffOn ℝ 1 (fun w => V w - vB n w) QuantumZipper.H :=
          (hV_cd.of_le (by simp)).sub ((vB n).contDiff.of_le (by simp)).contDiffOn
        refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
          ((hcdV.continuousOn_fderiv_of_isOpen QuantumZipper.isOpen_H le_rfl).norm.pow 2 |>.aestronglyMeasurable
            QuantumZipper.isOpen_H.measurableSet) ?_
        filter_upwards [ae_restrict_mem QuantumZipper.isOpen_H.measurableSet] with w hwH
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hfd : fderiv ℝ (fun y => V y - vB n y) w = fderiv ℝ V w - fderiv ℝ (vB n : ℂ → ℝ) w :=
          fderiv_sub ((hV_cd.contDiffAt (QuantumZipper.isOpen_H.mem_nhds hwH)).differentiableAt (by simp))
            ((vB n).contDiff.differentiable (by simp) w)
        rw [hfd]
        have htri := norm_sub_le (fderiv ℝ V w) (fderiv ℝ (vB n : ℂ → ℝ) w)
        calc ‖fderiv ℝ V w - fderiv ℝ (vB n : ℂ → ℝ) w‖ ^ 2
            ≤ (‖fderiv ℝ V w‖ + ‖fderiv ℝ (vB n : ℂ → ℝ) w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
          _ ≤ 2 * ‖fderiv ℝ V w‖ ^ 2 + 2 * ‖fderiv ℝ (vB n : ℂ → ℝ) w‖ ^ 2 := by
              nlinarith [sq_nonneg (‖fderiv ℝ V w‖ - ‖fderiv ℝ (vB n : ℂ → ℝ) w‖)]
      have hcov_int := (MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul (μ := volume)
        hD_open.measurableSet
        (fun z hzD => (hk_diff.differentiableAt (hD_open.mem_nhds hzD)).restrictScalars ℝ |>.hasFDerivAt.hasFDerivWithinAt)
        hk_bij.injOn (g := fun w => ‖fderiv ℝ (fun y => V y - vB n y) w‖ ^ 2)).1 (by rwa [hk_bij.image_eq])
      refine hcov_int.congr_fun (fun z hzD => ?_) hD_open.measurableSet
      have hdet : |(fderiv ℝ k z).det| = ‖deriv k z‖ ^ 2 := by
        have hk_at := hk_diff.differentiableAt (hD_open.mem_nhds hzD)
        rw [hk_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ |>.fderiv]
        have hd : ((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (deriv k z))) : ℂ →ₗ[ℝ] ℂ).det =
            ‖deriv k z‖ ^ 2 := det_restrictScalars_smulRight_one (deriv k z)
        change |((ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.toSpanSingleton ℂ (deriv k z))) : ℂ →ₗ[ℝ] ℂ).det| = ‖deriv k z‖ ^ 2
        rw [hd, abs_of_nonneg (sq_nonneg _)]
      have hev : (fun w => gB w - uB n w) =ᶠ[𝓝 z] (fun y => V y - vB n y) ∘ k :=
        Eventually.mono (hD_open.mem_nhds hzD) fun w hw => by
          have hwD : w ∈ D_s := hw
          change gB w - (if w ∈ D_s then vB n (k w) else 0) = gB (k_inv (k w)) - vB n (k w)
          rw [if_pos hwD, hkinv_k w hwD]
      have hk_at := hk_diff.differentiableAt (hD_open.mem_nhds hzD)
      have hu_at : DifferentiableAt ℝ (fun y => V y - vB n y) (k z) :=
        ((hV_cd.contDiffAt (QuantumZipper.isOpen_H.mem_nhds (hk_bij.mapsTo hzD))).differentiableAt (by simp)).sub
          ((vB n).contDiff.differentiable (by simp) (k z))
      dsimp only
      rw [smul_eq_mul, hdet, hev.fderiv_eq, fderiv_comp z hu_at (hk_at.restrictScalars ℝ),
        opNorm_comp_holo_fderiv_local _ hk_at, mul_pow, mul_comm]
    have hiP : IntegrableOn (fun z => ‖fderiv ℝ (fun w => Pφ w - u n w) z‖ ^ 2) D_s := by
      have hcdP : ContDiffOn ℝ 1 (fun w => Pφ w - u n w) D_s :=
        (hPφ_cd.of_le (by simp)).sub ((u n).contDiff.of_le (by simp)).contDiffOn
      refine ((hiA.const_mul 2).add (hiB.const_mul 2)).mono'
        ((hcdP.continuousOn_fderiv_of_isOpen hD_open le_rfl).norm.pow 2 |>.aestronglyMeasurable hD_open.measurableSet) ?_
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hzD
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpt z hzD
    exact ⟨hiA, hiB, hiP, hpt⟩
  have hE_lim : Tendsto (fun n => energy D_s (fun z => Pφ z - u n z)) atTop (𝓝 0) := by
    have hsum0 : Tendsto (fun n => 2 * energy D_s (fun z => gA z - vA n z) +
        2 * energy D_s (fun z => gB z - uB n z)) atTop (𝓝 0) := by
      simpa using (hvA_lim_D.const_mul 2).add (huB_lim.const_mul 2)
    refine squeeze_zero (fun n => mul_nonneg (by positivity) (setIntegral_nonneg hD_open.measurableSet fun _ _ => sq_nonneg _))
      (fun n => ?_) hsum0
    obtain ⟨hiA, hiB, hiP, hpt⟩ := hi_AB n
    have hAB_int : IntegrableOn (fun z => 2 * ‖fderiv ℝ (fun w => gA w - vA n w) z‖ ^ 2 +
        2 * ‖fderiv ℝ (fun w => gB w - uB n w) z‖ ^ 2) D_s :=
      (hiA.const_mul 2).add (hiB.const_mul 2)
    unfold energy QuantumZipper.dirichletEnergyOn
    calc (2 * π)⁻¹ * ∫ z in D_s, ‖fderiv ℝ (fun w => Pφ w - u n w) z‖ ^ 2
        ≤ (2 * π)⁻¹ * ∫ z in D_s, (2 * ‖fderiv ℝ (fun w => gA w - vA n w) z‖ ^ 2 +
            2 * ‖fderiv ℝ (fun w => gB w - uB n w) z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_on hiP hAB_int hD_open.measurableSet hpt) (by positivity)
      _ = 2 * ((2 * π)⁻¹ * ∫ z in D_s, ‖fderiv ℝ (fun w => gA w - vA n w) z‖ ^ 2) +
          2 * ((2 * π)⁻¹ * ∫ z in D_s, ‖fderiv ℝ (fun w => gB w - uB n w) z‖ ^ 2) := by
          rw [integral_add (hiA.const_mul 2) (hiB.const_mul 2), integral_const_mul, integral_const_mul]; ring
  -- Boundedness of `energy H (u n)`
  have hE_bdd : ∃ C : ℝ, ∀ n, energy QuantumZipper.H (u n) ≤ C := by
    have hiP0 : IntegrableOn (fun z => ‖fderiv ℝ Pφ z‖ ^ 2) D_s := by
      have hi_u0 : IntegrableOn (fun z => ‖fderiv ℝ (u 0 : ℂ → ℝ) z‖ ^ 2) D_s :=
        integrableOn_norm_fderiv_sq_of_HTest (u 0) D_s
      have hdom0 : IntegrableOn (fun z => 2 * ‖fderiv ℝ (fun w => Pφ w - u 0 w) z‖ ^ 2 +
          2 * ‖fderiv ℝ (u 0 : ℂ → ℝ) z‖ ^ 2) D_s :=
        ((hi_AB 0).2.2.1.const_mul 2).add (hi_u0.const_mul 2)
      refine hdom0.mono'
        (((hPφ_cd.continuousOn_fderiv_of_isOpen hD_open (by simp)).norm.pow 2).aestronglyMeasurable
          hD_open.measurableSet) ?_
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hzD
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hfd : fderiv ℝ Pφ z = fderiv ℝ (fun w => Pφ w - u 0 w) z + fderiv ℝ (u 0 : ℂ → ℝ) z := by
        have heq : Pφ = fun w => (Pφ w - u 0 w) + u 0 w := funext fun w => by ring
        conv_lhs => rw [heq]
        exact fderiv_add (((hPφ_cd.contDiffAt (hD_open.mem_nhds hzD)).differentiableAt (by simp)).sub
          ((u 0).contDiff.differentiable (by simp) z)) ((u 0).contDiff.differentiable (by simp) z)
      rw [hfd]
      have htri := norm_add_le (fderiv ℝ (fun w => Pφ w - u 0 w) z) (fderiv ℝ (u 0 : ℂ → ℝ) z)
      calc ‖fderiv ℝ (fun w => Pφ w - u 0 w) z + fderiv ℝ (u 0 : ℂ → ℝ) z‖ ^ 2
          ≤ (‖fderiv ℝ (fun w => Pφ w - u 0 w) z‖ + ‖fderiv ℝ (u 0 : ℂ → ℝ) z‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * ‖fderiv ℝ (fun w => Pφ w - u 0 w) z‖ ^ 2 + 2 * ‖fderiv ℝ (u 0 : ℂ → ℝ) z‖ ^ 2 := by
            nlinarith [sq_nonneg (‖fderiv ℝ (fun w => Pφ w - u 0 w) z‖ - ‖fderiv ℝ (u 0 : ℂ → ℝ) z‖)]
    have hE_u_le : ∀ n, energy QuantumZipper.H (u n) ≤
        2 * energy D_s Pφ + 2 * energy D_s (fun z => Pφ z - u n z) := fun n => by
      have h1 : energy QuantumZipper.H (u n) = energy D_s (u n) :=
        (N2_2Integrand.energy_eq (hu_supp n) diff_subset).symm
      rw [h1]
      have hi_un : IntegrableOn (fun z => ‖fderiv ℝ (u n : ℂ → ℝ) z‖ ^ 2) D_s :=
        integrableOn_norm_fderiv_sq_of_HTest (u n) D_s
      have hpt : ∀ z ∈ D_s, ‖fderiv ℝ (u n : ℂ → ℝ) z‖ ^ 2 ≤
          2 * ‖fderiv ℝ Pφ z‖ ^ 2 + 2 * ‖fderiv ℝ (fun w => Pφ w - u n w) z‖ ^ 2 := fun z hzD => by
        have hfd : fderiv ℝ (u n : ℂ → ℝ) z = fderiv ℝ Pφ z - fderiv ℝ (fun w => Pφ w - u n w) z := by
          have heq : (u n : ℂ → ℝ) = fun w => Pφ w - (Pφ w - u n w) := funext fun w => by ring
          conv_lhs => rw [heq]
          exact fderiv_sub ((hPφ_cd.contDiffAt (hD_open.mem_nhds hzD)).differentiableAt (by simp))
            (((hPφ_cd.contDiffAt (hD_open.mem_nhds hzD)).differentiableAt (by simp)).sub
              ((u n).contDiff.differentiable (by simp) z))
        rw [hfd]
        have htri := norm_sub_le (fderiv ℝ Pφ z) (fderiv ℝ (fun w => Pφ w - u n w) z)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖fderiv ℝ Pφ z‖ - ‖fderiv ℝ (fun w => Pφ w - u n w) z‖)]
      have hdom_un : IntegrableOn (fun z => 2 * ‖fderiv ℝ Pφ z‖ ^ 2 +
          2 * ‖fderiv ℝ (fun w => Pφ w - u n w) z‖ ^ 2) D_s :=
        (hiP0.const_mul 2).add ((hi_AB n).2.2.1.const_mul 2)
      unfold energy QuantumZipper.dirichletEnergyOn
      calc (2 * π)⁻¹ * ∫ z in D_s, ‖fderiv ℝ (u n : ℂ → ℝ) z‖ ^ 2
          ≤ (2 * π)⁻¹ * ∫ z in D_s, (2 * ‖fderiv ℝ Pφ z‖ ^ 2 + 2 * ‖fderiv ℝ (fun w => Pφ w - u n w) z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_on hi_un hdom_un hD_open.measurableSet hpt) (by positivity)
        _ = 2 * ((2 * π)⁻¹ * ∫ z in D_s, ‖fderiv ℝ Pφ z‖ ^ 2) +
            2 * ((2 * π)⁻¹ * ∫ z in D_s, ‖fderiv ℝ (fun w => Pφ w - u n w) z‖ ^ 2) := by
            rw [integral_add (hiP0.const_mul 2) ((hi_AB n).2.2.1.const_mul 2), integral_const_mul, integral_const_mul]; ring
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hE_lim.eventually (gt_mem_nhds zero_lt_one))
    let C0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N)⟩
      (fun k => energy QuantumZipper.H (u k))
    refine ⟨max C0 (2 * energy D_s Pφ + 2), fun n => ?_⟩
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (fun k => energy QuantumZipper.H (u k)) (Finset.mem_range.2 hn)).trans (le_max_left _ _)
    · exact (hE_u_le n).trans (by linarith [hN n (by omega), le_max_right C0 (2 * energy D_s Pφ + 2)])
  -- Pairing convergence `∫ u n * ψ → ∫ Pφ * ψ` for `tsupport ψ ⊆ D_s`
  have hPair_lim : ∀ ψ : HTest, tsupport (ψ : ℂ → ℝ) ⊆ D_s →
      Tendsto (fun n => ∫ z, u n z * ψ z) atTop (𝓝 (∫ z, Pφ z * ψ z)) := by
    intro ψ hψ
    have hdom : Integrable (fun z => (|gA z| + |gB z|) * |ψ z|) volume := by
      have hcont : ContinuousOn (fun z => (|gA z| + |gB z|) * |ψ z|) D_s :=
        ((hgA_cd.continuousOn.mono diff_subset |>.abs).add
          (((contDiff_bumpBall (2 * R_inf)).continuous.continuousOn.mul hPφ_cd.continuousOn).abs)).mul ψ.continuous.continuousOn.abs
      have hcont_all : Continuous (fun z => (|gA z| + |gB z|) * |ψ z|) := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hz : z ∈ D_s
        · exact hcont.continuousAt (hD_open.mem_nhds hz)
        · exact (continuousAt_const (y := (0 : ℝ))).congr (Eventually.mono
            (notMem_tsupport_iff_eventuallyEq.1 fun hm => hz (hψ hm)) fun w hw => by simp [hw])
      exact hcont_all.integrable_of_hasCompactSupport (ψ.hasCompactSupport.abs.mul_left)
    refine tendsto_integral_of_dominated_convergence (fun z => (|gA z| + |gB z|) * |ψ z|)
      (fun n => ((u n).continuous.mul ψ.continuous).aestronglyMeasurable) hdom (fun n => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · by_cases hz : z ∈ D_s
      · rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hu_val : u n z = vertCutoff n z * radCutoff n z * gA z +
            vertCutoff n (k z) * radCutoff n (k z) * gB z := by
          change vA n z + (if z ∈ D_s then vB n (k z) else 0) = _
          rw [hvA_eq n z, if_pos hz, hvB_eq n (k z)]
          dsimp only [V]; rw [hkinv_k z hz]
        rw [hu_val]
        have hle1 : ∀ w, |vertCutoff n w * radCutoff n w| ≤ 1 := fun w => by
          dsimp only [vertCutoff, radCutoff]
          rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        calc |vertCutoff n z * radCutoff n z * gA z + vertCutoff n (k z) * radCutoff n (k z) * gB z|
            ≤ |vertCutoff n z * radCutoff n z * gA z| + |vertCutoff n (k z) * radCutoff n (k z) * gB z| := abs_add_le _ _
          _ = |vertCutoff n z * radCutoff n z| * |gA z| + |vertCutoff n (k z) * radCutoff n (k z)| * |gB z| := by
              rw [abs_mul (vertCutoff n z * radCutoff n z), abs_mul (vertCutoff n (k z) * radCutoff n (k z))]
          _ ≤ 1 * |gA z| + 1 * |gB z| :=
              add_le_add (mul_le_mul_of_nonneg_right (hle1 z) (abs_nonneg _))
                (mul_le_mul_of_nonneg_right (hle1 (k z)) (abs_nonneg _))
          _ = |gA z| + |gB z| := by ring
      · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hψ hm)
        simp [hψ0]
    · by_cases hz : z ∈ D_s
      · refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (max (max (2 / z.im) ‖z‖) (max (2 / (k z).im) ‖k z‖))
        filter_upwards [eventually_ge_atTop N] with n hn
        have hcut1 : ∀ w ∈ QuantumZipper.H, 2 / w.im < (n : ℝ) + 1 → ‖w‖ < (n : ℝ) + 1 →
            vertCutoff n w * radCutoff n w = 1 := fun w hwH h1 h2 => by
          have ha : vertCutoff n w = 1 := Real.smoothTransition.one_of_one_le (by
            rw [le_sub_iff_add_le]; norm_num; linarith [(div_lt_iff₀ (show 0 < w.im from hwH)).1 h1])
          have hb : radCutoff n w = 1 := Real.smoothTransition.one_of_one_le (by
            rw [one_le_div (by positivity)]; have := pow_le_pow_left₀ (norm_nonneg w) h2.le 2; nlinarith)
          rw [ha, hb, mul_one]
        have hn_ge : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
        have hc1 := hcut1 z hz.1 (by linarith [(le_max_left _ _).trans (le_max_left _ _) |>.trans_lt hN])
          (by linarith [(le_max_right _ _).trans (le_max_left _ _) |>.trans_lt hN])
        have hc2 := hcut1 (k z) (hk_bij.mapsTo hz)
          (by linarith [(le_max_left _ _).trans (le_max_right _ _) |>.trans_lt hN])
          (by linarith [(le_max_right _ _).trans (le_max_right _ _) |>.trans_lt hN])
        congr 1
        change Pφ z = vA n z + (if z ∈ D_s then vB n (k z) else 0)
        rw [hvA_eq n z, if_pos hz, hvB_eq n (k z)]
        dsimp only [V]
        rw [hkinv_k z hz, hc1, hc2, one_mul, one_mul, ← hPφ_split z]
      · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hψ hm)
        simp [hψ0]
  refine ⟨u, hu_supp, hE_lim, hE_bdd, hPair_lim, fun n η hη => ?_⟩
  -- Since `diffExt` is harmonic on `D_s` and `tsupport η ⊆ D_s`, `∫ diffExt * dirTest η = 0`!
  have hdiff_zero : ∫ z, diffExt z * dirTest η z = 0 := by
    obtain ⟨O, hO_open, hηO, hO_sub, hO_comp⟩ :=
      exists_open_between_and_isCompact_closure η.hasCompactSupport hD_open hη
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_supp, hχ_one⟩ :=
      InteractingSLE.GFF.exists_cutoff hO_comp hD_open hO_sub
    let w : ℂ → ℝ := fun z => χ z * diffExt z
    have hw_cd : ContDiff ℝ 2 w := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hzD : z ∈ D_s
      · exact ((hχ_cd.of_le (by simp)).contDiffAt).mul (hHarm z hzD).1
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm => hzD (hχ_supp hm)) fun y hy => by simp [w, hy])
    have hw_cs : HasCompactSupport w := hχ_cs.mul_right
    have hF1 := QuantumZipper.K3.integral_gradInner_eq_neg_integral_mul_laplacian
      (hw_cd.of_le (by simp)) (η.contDiff.of_le (by simp)) η.hasCompactSupport
    have hF2 := QuantumZipper.K3.integral_gradInner_eq_neg_integral_mul_laplacian
      (η.contDiff.of_le (by simp)) hw_cd hw_cs
    simp only [QuantumZipper.K3.gradInner_comm_k3 w (η : ℂ → ℝ)] at hF1
    have hlap_eq : ∫ z, w z * Laplacian.laplacian (η : ℂ → ℝ) z =
        ∫ z, (η : ℂ → ℝ) z * Laplacian.laplacian w z := by linarith
    have hlap_w_zero : ∀ z, (η : ℂ → ℝ) z * Laplacian.laplacian w z = 0 := by
      intro z
      by_cases hts : z ∈ tsupport (η : ℂ → ℝ)
      · have hzD : z ∈ D_s := hη hts
        have hev : w =ᶠ[𝓝 z] diffExt :=
          Eventually.mono (hO_open.mem_nhds (hηO hts)) fun y hy => by simp [w, hχ_one (subset_closure hy)]
        have hΔ0 : Laplacian.laplacian w z = 0 := by
          rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds]
          exact (hHarm z hzD).2.self_of_nhds
        rw [hΔ0, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hts, zero_mul]
    have h_int_w : ∫ z, w z * Laplacian.laplacian (η : ℂ → ℝ) z = 0 := by
      rw [hlap_eq]; simp [hlap_w_zero]
    have hdt_eq : (fun z => diffExt z * dirTest η z) =
        fun z => (-(2 * π)⁻¹) * (w z * Laplacian.laplacian (η : ℂ → ℝ) z) := by
      funext z
      rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq (η.contDiff.of_le (by simp))]
      by_cases hts : z ∈ tsupport (η : ℂ → ℝ)
      · simp only [w, hχ_one (subset_closure (hηO hts)), Pi.one_apply, one_mul]; field_simp [Real.pi_ne_zero]
      · have hΔ0 : Laplacian.laplacian (η : ℂ → ℝ) z = 0 := by
          rw [(InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hts)).self_of_nhds]
          simp [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const]
        simp [hΔ0]
    rw [hdt_eq, integral_const_mul, h_int_w, mul_zero]
  -- Rewrite `∫ openingShift * dirTest η - ∫ u n * dirTest η = ∫ (Pφ - u n) * dirTest η` and apply `abs_integral_sub_dirTest_le`!
  have hsub_eq : (∫ z, openingShift o q b z * dirTest η z) - (∫ z, u n z * dirTest η z) =
      ∫ z, (Pφ z - u n z) * dirTest η z := by
    have hi1 : Integrable (fun z => openingShift o q b z * dirTest η z) :=
      N4_1.integrable_mul_test_locW (locallyIntegrableOn_openingShift hR hz q b) (dirTest η)
    have hi2 : Integrable (fun z => diffExt z * dirTest η z) := by
      have hcont : Continuous (fun z => diffExt z * dirTest η z) := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hzD : z ∈ D_s
        · exact (hHarm z hzD).1.continuousAt.mul (dirTest η).continuous.continuousAt
        · refine (continuousAt_const (y := (0 : ℝ))).congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm => hzD ?_) fun w hw => by
            have hw0 : (dirTest η : ℂ → ℝ) w = 0 := hw
            simp [hw0])
          have hdt_sub : tsupport (dirTest η : ℂ → ℝ) ⊆ tsupport (η : ℂ → ℝ) := by
            refine closure_minimal (fun w hw => ?_) isClosed_closure
            rw [Function.mem_support] at hw; by_contra hnot
            have hev := notMem_tsupport_iff_eventuallyEq.1 hnot
            exact hw (by rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq (η.contDiff.of_le (by simp)),
              (InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds]; simp [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const])
          exact hη (hdt_sub hm)
      exact hcont.integrable_of_hasCompactSupport ((dirTest η).hasCompactSupport.mul_left)
    have hi3 : Integrable (fun z => u n z * dirTest η z) :=
      ((u n).continuous.mul (dirTest η).continuous).integrable_of_hasCompactSupport
        ((dirTest η).hasCompactSupport.mul_left)
    have hi12 : Integrable (fun z => openingShift o q b z * dirTest η z + diffExt z * dirTest η z) := hi1.add hi2
    calc (∫ z, openingShift o q b z * dirTest η z) - (∫ z, u n z * dirTest η z)
        = ((∫ z, openingShift o q b z * dirTest η z) + (∫ z, diffExt z * dirTest η z)) -
            (∫ z, u n z * dirTest η z) := by rw [hdiff_zero, add_zero]
      _ = (∫ z, (openingShift o q b z * dirTest η z + diffExt z * dirTest η z)) -
            (∫ z, u n z * dirTest η z) := by rw [← integral_add hi1 hi2]
      _ = ∫ z, ((openingShift o q b z * dirTest η z + diffExt z * dirTest η z) - u n z * dirTest η z) :=
            (integral_sub hi12 hi3).symm
      _ = ∫ z, (Pφ z - u n z) * dirTest η z :=
            integral_congr_ae (ae_of_all _ fun z => by dsimp only [Pφ]; ring)
  rw [hsub_eq]
  have hcd_sub : ContDiffOn ℝ 2 (fun z => Pφ z - u n z) D_s :=
    (hPφ_cd.of_le (by simp)).sub ((u n).contDiff.of_le (by simp)).contDiffOn
  exact abs_integral_sub_dirTest_le hD_open diff_subset hcd_sub hη (hi_AB n).2.2.1

end IGBlueprint.Lib.N24_1

