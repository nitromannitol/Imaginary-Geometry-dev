import IGBlueprint.Lib.N76_5FarPushStmt
import IGBlueprint.Lib.N59_2RealCompositionBound
import IGBlueprint.Lib.N4_7Reg

/-!
# Lemma 76.5, far field: the norm of a test function pushed through a univalent exterior map

The pulled back function is `s² ‖G'‖² g (s G)`. Cauchy estimates for `G'` on discs of radius `R`
bound all the derivatives which occur, the distortion bound bounds the Jacobian from below, and
the composition estimate in `H³` then gives a bound which does not depend on `G`, `b` or `s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff ComplexConjugate FourierTransform

namespace IGBlueprint.N765

/-- The weight `(1 + ‖ξ‖²)^s ‖ĝ ξ‖²` of a test function is integrable for `s ≥ 0`. -/
private lemma farPush_integrable {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ)
    {s : ℝ} (hs0 : 0 ≤ s) :
    Integrable fun ξ : ℂ => (1 + ‖ξ‖ ^ 2) ^ s *
      ‖∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re * z.re + ξ.im * z.im))‖ ^ 2 := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have he : ∀ ξ : ℂ, ∫ z : ℂ, (φ z : ℂ) * cis (-(ξ.re * z.re + ξ.im * z.im)) =
      𝓕 (InteractingSLE.Sobolev.cplx φ) ((2 * π)⁻¹ • ξ) :=
    fun ξ => Lib.N4_7.inner_eq_fourier φ ξ
  simp only [he]
  have h := ((Lib.N4_7Reg.integrable_weight hφ hs hs0).comp_smul (inv_ne_zero hπ.ne')).const_mul
    ((4 * π ^ 2) ^ s)
  have hc : Continuous fun ξ : ℂ => 𝓕 (InteractingSLE.Sobolev.cplx φ) ((2 * π)⁻¹ • ξ) :=
    (InteractingSLE.Sobolev.continuous_fourier_cplx hφ hs).comp (continuous_const_smul _)
  refine h.mono' (((continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun _ => Or.inr hs0).mul (hc.norm.pow 2)).aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc,
    ← Real.mul_rpow (by positivity) (by positivity)]
  gcongr
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hπ.le), mul_pow]
  have h1 : (4 * π ^ 2) * ((2 * π)⁻¹ ^ 2 * ‖ξ‖ ^ 2) = ‖ξ‖ ^ 2 := by
    field_simp; ring
  have h2 : 1 ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [mul_add, h1, mul_one]
  linarith

private lemma farPush_sobolev_mono (φ : PlaneTest) :
    IGBlueprint.sobolevSq (1 / 8) φ ≤ IGBlueprint.sobolevSq 3 φ := by
  unfold IGBlueprint.sobolevSq
  refine integral_mono_of_nonneg (Eventually.of_forall fun ξ => by positivity)
    (farPush_integrable φ.contDiff φ.hasCompactSupport (by norm_num))
    (Eventually.of_forall fun ξ => ?_)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) (by norm_num)

/-- The real derivatives of a holomorphic function have the norms of the complex ones. -/
private lemma farPush_norm_real {f : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) {z : ℂ} (hz : z ∈ V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n f z‖ = ‖iteratedDeriv n f z‖ := by
  have h : ContDiffAt ℂ n f z := (hf.contDiffOn hV).contDiffAt (hV.mem_nhds hz)
  rw [← h.restrictScalars_iteratedFDeriv (𝕜 := ℝ), Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars,
    norm_iteratedFDeriv_eq_norm_iteratedDeriv]

/-- Derivatives of `h · conj h` for a holomorphic `h` bounded with its derivatives by `M`. -/
private lemma farPush_weight {h : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hh : DifferentiableOn ℂ h V) {z : ℂ} (hz : z ∈ V) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ i ≤ 3, ‖iteratedDeriv i h z‖ ≤ M) {n : ℕ} (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (fun x => h x * conj (h x)) z‖ ≤ 8 * M ^ 2 := by
  have h1 : ContDiffOn ℝ 3 h V := (hh.contDiffOn (n := 3) hV).restrict_scalars ℝ
  have h2 : ContDiffOn ℝ 3 (fun x => conj (h x)) V :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn h1
  have hn' : (n : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hn
  have key := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) h1 h2 hV.uniqueDiffOn hz hn'
  have e : ∀ (m : ℕ) (u : ℂ → ℂ), iteratedFDerivWithin ℝ m u V z = iteratedFDeriv ℝ m u z :=
    fun m u => iteratedFDerivWithin_of_isOpen m hV hz
  simp only [e] at key
  have ec : ∀ m : ℕ, ‖iteratedFDeriv ℝ m (fun x => conj (h x)) z‖ =
      ‖iteratedFDeriv ℝ m h z‖ := fun m =>
    Complex.conjLIE.norm_iteratedFDeriv_comp_left h z m
  refine key.trans ?_
  have hs : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i h z‖ *
        ‖iteratedFDeriv ℝ (n - i) (fun x => conj (h x)) z‖ ≤ (n.choose i : ℝ) * M ^ 2 := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [ec, farPush_norm_real hV hh hz, farPush_norm_real hV hh hz, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hb _ (hi'.trans hn)) (hb _ ((Nat.sub_le _ _).trans hn))
        (norm_nonneg _) hM) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hs).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have : 2 ^ n ≤ 2 ^ 3 := Nat.pow_le_pow_right two_pos hn
  exact_mod_cast this

/-- The Jacobian of a holomorphic map is the square of the modulus of its derivative. -/
private lemma farPush_det {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    (fderiv ℝ f z).det = Complex.normSq (deriv f z) := by
  have h : ((fderiv ℝ f z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ (deriv f z) := by
    refine LinearMap.ext fun x => ?_
    rw [hf.fderiv_restrictScalars ℝ]
    change fderiv ℂ f z x = deriv f z * x
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  rw [ContinuousLinearMap.det, h, ← Algebra.norm_complex_apply, Algebra.norm_apply]

theorem far_push : FarPushStmt := by
  intro K R l₁ l₂ hK hR hl₁ hl hsmall g hg
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hl₂ : 0 < l₂ := lt_of_lt_of_le hl₁ hl
  set r0 : ℝ := Real.exp (-1) / (K * l₂) with hr0
  set r1 : ℝ := K / l₁ with hr1
  set M : ℝ := l₂ * K * (6 * (1 + R⁻¹) ^ 3) with hMdef
  have hM : 0 ≤ M := by positivity
  set Dc : ℝ := 1 + M + 8 * M ^ 2 with hDc
  set δ : ℝ := (l₁ / K) ^ 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hDc1 : 1 ≤ Dc := by nlinarith [sq_nonneg M]
  refine ⟨((2 * π) ^ 8 * (81 * ((48 * Dc ^ 4) ^ 2 * 4 / δ) * (256 * (2 * π) ^ 6))) *
      IGBlueprint.sobolevSq 3 g, ?_⟩
  intro G b s hG hinj hb hs hlow hup hdist
  set V : Set ℂ := {w | R < ‖w‖} with hVdef
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  set U : Set ℂ := {w | 4 * R < ‖w‖} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hUV : U ⊆ V := fun w (hw : 4 * R < ‖w‖) => show R < ‖w‖ by linarith
  set A : Set ℂ := closedBall 0 r1 ∩ {w | r0 ≤ ‖w‖} with hAdef
  have hA : IsCompact A :=
    (isCompact_closedBall 0 r1).inter_right (isClosed_le continuous_const continuous_norm)
  have hAU : A ⊆ U := fun w hw => show 4 * R < ‖w‖ by
    have h1 : r0 ≤ ‖w‖ := hw.2
    linarith
  set f : ℂ → ℂ := fun z => (s : ℂ) * G z with hfdef
  set h : ℂ → ℂ := fun z => (s : ℂ) * deriv G z with hhdef
  have hG' : DifferentiableOn ℂ (deriv G) V := hG.deriv hV
  have hfd : DifferentiableOn ℂ f V := hG.const_mul _
  have hhd : DifferentiableOn ℂ h V := hG'.const_mul _
  set F : ℂ → ℝ := fun w => s ^ 2 * ‖deriv G w‖ ^ 2 * g ((s : ℂ) * G w) with hFdef
  set ψ : ℂ → ℝ := fun w => if 2 * R ≤ ‖w‖ then F w else 0 with hψdef
  have hns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  -- the support of the pulled back function
  have hsupp : ∀ w, ψ w ≠ 0 → w ∈ A := by
    intro w hw
    have h2R : 2 * R ≤ ‖w‖ := by
      by_contra hc
      exact hw (if_neg hc)
    have hF : F w ≠ 0 := by simpa only [hψdef, if_pos h2R] using hw
    have hgw : g ((s : ℂ) * G w) ≠ 0 := fun h0 => hF (by simp [hFdef, h0])
    have hmem := hg (subset_tsupport _ hgw)
    rw [mem_ofPred_eq, norm_mul, hns] at hmem
    obtain ⟨hlo, hhi, -, -⟩ := hdist w h2R
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hr1, le_div_iff₀ hl₁]
      have h1 : s * (b * ‖w‖ / K) ≤ 1 := (mul_le_mul_of_nonneg_left hlo hs.le).trans hmem.2
      have h2 : s * b * ‖w‖ ≤ K := by
        have e : s * (b * ‖w‖ / K) = s * b * ‖w‖ / K := by ring
        rwa [e, div_le_one hK0] at h1
      nlinarith [mul_le_mul_of_nonneg_right hlow (norm_nonneg w)]
    · rw [mem_ofPred_eq, hr0, div_le_iff₀ (mul_pos hK0 hl₂)]
      have h1 : Real.exp (-1) ≤ s * (K * (b * ‖w‖)) :=
        hmem.1.trans (mul_le_mul_of_nonneg_left hhi hs.le)
      have h2 : s * b * (K * ‖w‖) ≤ l₂ * (K * ‖w‖) :=
        mul_le_mul_of_nonneg_right hup (by positivity)
      nlinarith
  have hts : tsupport ψ ⊆ A :=
    closure_minimal (fun w hw => hsupp w hw) hA.isClosed
  have hψF : EqOn ψ F U := fun w (hw : 4 * R < ‖w‖) => if_pos (by linarith)
  -- smoothness
  have hfR : ContDiffOn ℝ ∞ f V := (hfd.contDiffOn hV).restrict_scalars ℝ
  have hhR : ContDiffOn ℝ ∞ h V := (hhd.contDiffOn hV).restrict_scalars ℝ
  have hF_cd : ContDiffOn ℝ ∞ F V := by
    have h1 : ContDiffOn ℝ ∞ (fun w => ‖h w‖ ^ 2) V := hhR.norm_sq ℝ
    have h2 : ContDiffOn ℝ ∞ (fun w => g (f w)) V := g.contDiff.comp_contDiffOn hfR
    refine (h1.mul h2).congr fun w _ => ?_
    simp only [hFdef, hhdef, hfdef, norm_mul, hns, mul_pow]
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    refine contDiff_iff_contDiffAt.2 fun w => ?_
    by_cases hw : w ∈ U
    · exact (hF_cd.contDiffAt (hV.mem_nhds (hUV hw))).congr_of_eventuallyEq
        (hψF.eventuallyEq_of_mem (hU.mem_nhds hw))
    · have h0 : ψ =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hc => hw (hAU (hts hc))
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hψ_cs : HasCompactSupport ψ := hA.of_isClosed_subset (isClosed_tsupport _) hts
  let Ψ : PlaneTest := ⟨ψ, hψ_cd, hψ_cs, fun _ _ => trivial⟩
  refine ⟨Ψ, ?_, fun w hw => if_pos hw, fun w hw => if_neg (not_le.2 hw), ?_⟩
  · intro w hw
    have h1 := hts hw
    exact ⟨h1.2, mem_closedBall_zero_iff.1 h1.1⟩
  -- uniform bounds on the derivatives
  have hbound : ∀ z ∈ A, ∀ i ≤ 3, ‖iteratedDeriv i h z‖ ≤ M := by
    intro z hz i hi
    have hz8 : 8 * R ≤ ‖z‖ := hsmall.trans hz.2
    have hball : closedBall z R ⊆ {w | 2 * R ≤ ‖w‖} := by
      intro w hw
      rw [mem_closedBall, dist_comm, dist_eq_norm] at hw
      have := norm_sub_norm_le z w
      show 2 * R ≤ ‖w‖
      linarith
    have hballV : closedBall z R ⊆ V := fun w hw => by
      have h1 : 2 * R ≤ ‖w‖ := hball hw
      show R < ‖w‖
      linarith
    have hdc : DiffContOnCl ℂ h (ball z R) := by
      refine (hhd.mono ?_).diffContOnCl
      exact (closure_ball_subset_closedBall).trans hballV
    have hC : ∀ w ∈ sphere z R, ‖h w‖ ≤ l₂ * K := by
      intro w hw
      obtain ⟨-, -, -, hd⟩ := hdist w (hball (sphere_subset_closedBall hw))
      have h1 : s * ‖deriv G w‖ ≤ s * (K * b) := mul_le_mul_of_nonneg_left hd hs.le
      have h2 : s * b * K ≤ l₂ * K := mul_le_mul_of_nonneg_right hup hK0.le
      rw [hhdef]
      simp only [norm_mul, hns]
      linarith [show s * (K * b) = s * b * K by ring]
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hR hdc hC
    refine h1.trans ?_
    have h2 : ((i.factorial : ℝ)) ≤ 6 := by
      have : i.factorial ≤ 6 := Nat.factorial_le hi
      exact_mod_cast this
    have h3 : (R ^ i)⁻¹ ≤ (1 + R⁻¹) ^ 3 := by
      rw [← inv_pow]
      have h4 : 0 ≤ R⁻¹ := inv_nonneg.2 hR.le
      exact (pow_le_pow_left₀ h4 (by linarith) i).trans (pow_le_pow_right₀ (by linarith) hi)
    calc (i.factorial : ℝ) * (l₂ * K) / R ^ i = (l₂ * K) * ((i.factorial : ℝ) * (R ^ i)⁻¹) := by
          ring
      _ ≤ (l₂ * K) * (6 * (1 + R⁻¹) ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul h2 h3 (inv_nonneg.2 (pow_nonneg hR.le _)) (by norm_num))
            (mul_nonneg hl₂.le hK0.le)
  have hderivf : ∀ z ∈ V, deriv f z = h z := fun z hz =>
    deriv_const_mul _ (hG.differentiableAt (hV.mem_nhds hz))
  have hfj : ∀ z ∈ A, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j f z‖ ≤ Dc := by
    intro z hz j hj1 hj3
    have hzV : z ∈ V := hUV (hAU hz)
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have he : deriv f =ᶠ[𝓝 z] h :=
      Filter.eventuallyEq_of_mem (hV.mem_nhds hzV) hderivf
    rw [farPush_norm_real hV hfd hzV, iteratedDeriv_succ', he.iteratedDeriv_eq i]
    exact (hbound z hz i (by omega)).trans (by nlinarith [sq_nonneg M])
  have hwj : ∀ z ∈ A, ∀ j : ℕ, j ≤ 3 →
      ‖iteratedFDeriv ℝ j (fun x => h x * conj (h x)) z‖ ≤ Dc := by
    intro z hz j hj
    exact (farPush_weight hV hhd (hUV (hAU hz)) hM (hbound z hz) hj).trans (by linarith)
  have hdet : ∀ z ∈ A, δ ≤ |(fderiv ℝ f z).det| := by
    intro z hz
    have hzV : z ∈ V := hUV (hAU hz)
    have hz2 : 2 * R ≤ ‖z‖ := by
      have h1 : 4 * R < ‖z‖ := hAU hz
      linarith
    rw [farPush_det (hfd.differentiableAt (hV.mem_nhds hzV)), hderivf z hzV,
      abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, hδdef]
    refine pow_le_pow_left₀ (div_nonneg hl₁.le hK0.le) ?_ 2
    obtain ⟨-, -, hd, -⟩ := hdist z hz2
    rw [hhdef]
    simp only [norm_mul, hns]
    calc l₁ / K ≤ s * b / K := div_le_div_of_nonneg_right hlow hK0.le
      _ = s * (b / K) := by ring
      _ ≤ s * ‖deriv G z‖ := mul_le_mul_of_nonneg_left hd hs.le
  have hinjA : InjOn f A := by
    intro x hx y hy hxy
    refine hinj (hUV (hAU hx)) (hUV (hAU hy)) ?_
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') hxy
  have he : ∀ z ∈ U, (Ψ z : ℂ) = h z * conj (h z) * (g (f z) : ℂ) := by
    intro z hz
    show (ψ z : ℂ) = _
    rw [hψF hz, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [hFdef, hhdef, hfdef, norm_mul, hns, mul_pow]
    push_cast
    ring
  have hf3 : ContDiffOn ℝ 3 f U := (hfR.mono hUV).of_le (by norm_cast)
  have hw3 : ContDiffOn ℝ 3 (fun x => h x * conj (h x)) U := by
    have h1 : ContDiffOn ℝ 3 h U := (hhR.mono hUV).of_le (by norm_cast)
    exact h1.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn h1)
  have h3 := Lib.N59_2.real_weighted_comp_H3 (g := g) (ψ := Ψ) (f := f)
    (w := fun x => h x * conj (h x)) hA hU hAU hts he hf3 hw3 hinjA hDc1 hδ hfj hwj hdet
  exact (farPush_sobolev_mono Ψ).trans h3

end IGBlueprint.N765
