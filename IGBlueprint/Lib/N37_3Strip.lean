import IGBlueprint.Lib.N37_3Away

/-!
# Node 37.3, the observation of the Cameron–Martin coordinate: the strip estimate

The Cameron–Martin coordinate `Y` of a cut-off shift `G` (smooth, compactly supported in `ℂ`,
zero on `ℝ`) is the `L²` limit of the pairings with `cmTest (cutH G n) = −Δ(G·lift_n)/2π`
(N37_3CM, `exists_density_shift`). These tests live near `ℝ` where `G ≠ 0`. Here they are
replaced by the tests `ψ_n = −lift_n ΔG / 2π`, which live where `ΔG ≠ 0` (away from the real
line inside the cap when `G` is harmonic there): the difference `s_n` has
`‖zbRiesz s_n‖ → 0`.

* `norm_zbRiesz_le_of_bound`: the dual-norm bound for `zbRiesz`;
* `le_two_sqrt_of_forall`: `x ≤ λA + B/λ` for all `λ > 0` gives `x ≤ 2√(AB)`;
* the strip integrand: `∫ f s_n = (2π)⁻¹ ∫ (G ∂f·∂lift − f ∂lift·∂G)`, supported on the strip
  `1/(n+1) ≤ Im z ≤ 2/(n+1)`;
* the boundary bound `|f(x+iy)| ≤ (λ/2)∫|∂_y f(x+it)|² dt + y/(2λ)` for `f` vanishing on `ℝ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Laplacian
open scoped ENNReal RealInnerProductSpace

namespace IGBlueprint.Lib.N37_3St

open IGBlueprint LQGMetric QuantumZipper QuantumZipper.K3

/-- **The dual-norm bound**: if `|∫ f φ| ≤ ε ‖∇f‖` on the zero space, then `‖zbRiesz φ‖ ≤ ε`. -/
theorem norm_zbRiesz_le_of_bound {U : TopologicalSpace.Opens ℂ} (hadm : ZBAdmissible U)
    (hpos : ∃ g ∈ zeroSpace (U : Set ℂ), 0 < dirichletEnergyOn (U : Set ℂ) g) (φ : TestOn U)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ f ∈ zeroSpace (U : Set ℂ), |∫ x, f x * φ x| ≤ ε * ‖gradFeat (U : Set ℂ) f‖) :
    ‖zbRiesz U φ‖ ≤ ε := by
  set z := zbRiesz U φ with hz
  have hV := isDNSpace_zeroSpace (U : Set ℂ)
  have hC : IsClosed {v : GradSpace (U : Set ℂ) | |⟪z, v⟫| ≤ ε * ‖v‖} :=
    isClosed_le (continuous_const.inner continuous_id).abs (continuous_const.mul continuous_norm)
  have hsub : (Submodule.span ℝ (gradFeat (U : Set ℂ) '' zeroSpace (U : Set ℂ)) : Set _) ⊆
      {v : GradSpace (U : Set ℂ) | |⟪z, v⟫| ≤ ε * ‖v‖} := by
    intro v hv
    obtain ⟨f, hf, rfl⟩ := mem_image_of_mem_span hV hv
    show |⟪z, gradFeat (U : Set ℂ) f⟫| ≤ ε * ‖gradFeat (U : Set ℂ) f‖
    rw [hz, inner_zbRiesz_gradFeat hadm hpos φ hf]
    have e : ∫ x, f x * φ x = ∫ x, f x * φ x := rfl
    exact h f hf
  have hzmem : z ∈ closure (Submodule.span ℝ (gradFeat (U : Set ℂ) '' zeroSpace (U : Set ℂ)) :
      Set (GradSpace (U : Set ℂ))) := by
    have := zbRiesz_mem (U := U) φ
    rw [gradClosure] at this
    rw [← Submodule.topologicalClosure_coe]
    exact this
  have hz2 : |⟪z, z⟫| ≤ ε * ‖z‖ := closure_minimal hsub hC hzmem
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hz2
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0]; exact hε
  · exact le_of_mul_le_mul_right (by linarith) h0

/-- `x ≤ λ A + B / λ` for every `λ > 0` gives `x ≤ 2 √(A B)`. -/
theorem le_two_sqrt_of_forall {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ l : ℝ, 0 < l → x ≤ l * A + B / l) : x ≤ 2 * Real.sqrt (A * B) := by
  rcases hA.eq_or_lt with hA0 | hApos
  · -- `A = 0`: let `λ → ∞`
    subst hA0
    rw [zero_mul, Real.sqrt_zero, mul_zero]
    by_contra hx
    push Not at hx
    have hl : 0 < (B + 1) / x := div_pos (by linarith) hx
    have h1 := h _ hl
    rw [mul_zero, zero_add, div_div_eq_mul_div, le_div_iff₀ (by linarith)] at h1
    nlinarith
  rcases hB.eq_or_lt with hB0 | hBpos
  · subst hB0
    rw [mul_zero, Real.sqrt_zero, mul_zero]
    by_contra hx
    push Not at hx
    have hl : 0 < x / (2 * A) := div_pos hx (by linarith)
    have h1 := h _ hl
    have e : x / (2 * A) * A = x / 2 := by field_simp
    rw [zero_div, add_zero, e] at h1
    linarith
  · set s := Real.sqrt (B / A) with hs
    have hspos : 0 < s := Real.sqrt_pos.2 (div_pos hBpos hApos)
    have hs2 : s * s = B / A := Real.mul_self_sqrt (div_pos hBpos hApos).le
    have h1 := h s hspos
    have e : s * A + B / s = 2 * Real.sqrt (A * B) := by
      have hAB : Real.sqrt (A * B) = A * s := by
        rw [hs, show A * B = A ^ 2 * (B / A) by field_simp, Real.sqrt_mul (sq_nonneg A),
          Real.sqrt_sq hApos.le]
      have hB' : B = A * (s * s) := by rw [hs2]; field_simp
      have hBs : B / s = A * s := by rw [hB']; field_simp
      rw [hAB, hBs]
      ring
    linarith

/-- `|a| ≤ (λ a² + 1/λ) / 2`. -/
theorem abs_le_amgm (a : ℝ) {l : ℝ} (hl : 0 < l) : |a| ≤ l / 2 * a ^ 2 + 1 / (2 * l) := by
  have h : 0 ≤ (l * |a| - 1) ^ 2 / (2 * l) := div_nonneg (sq_nonneg _) (by linarith)
  have e : (l * |a| - 1) ^ 2 / (2 * l) = l / 2 * a ^ 2 + 1 / (2 * l) - |a| := by
    field_simp
    rw [← sq_abs a]
    ring
  linarith

/-- The derivative of `f` along the vertical line through `x`. -/
def vd (f : ℂ → ℝ) (x t : ℝ) : ℝ := fderiv ℝ f ((x : ℂ) + t * Complex.I) Complex.I

theorem hasDerivAt_vert {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (x t : ℝ) :
    HasDerivAt (fun t : ℝ => f ((x : ℂ) + t * Complex.I)) (vd f x t) t := by
  have hp : HasDerivAt (fun t : ℝ => (x : ℂ) + t * Complex.I) Complex.I t := by
    have := ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
    simpa using this.const_add (x : ℂ)
  have hd := ((hf.differentiable one_ne_zero) ((x : ℂ) + t * Complex.I)).hasFDerivAt
  exact hd.comp_hasDerivAt t hp

theorem continuous_vd {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (x : ℝ) : Continuous (vd f x) :=
  ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const

/-- **The boundary bound on a vertical segment**: for `f` vanishing at the real point `x`,
`|f(x + iy)| ≤ (λ/2) ∫₀^y |∂_y f|² + y/(2λ)`. -/
theorem abs_le_vert {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {x y : ℝ} (hy : 0 ≤ y)
    (hx : f (x : ℂ) = 0) {l : ℝ} (hl : 0 < l) :
    |f ((x : ℂ) + y * Complex.I)| ≤ l / 2 * (∫ t in (0 : ℝ)..y, vd f x t ^ 2) + y / (2 * l) := by
  have hc := continuous_vd hf x
  have hftc : ∫ t in (0 : ℝ)..y, vd f x t = f ((x : ℂ) + y * Complex.I) - f ((x : ℂ) + (0 : ℝ) *
      Complex.I) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_vert hf x t)
      (hc.intervalIntegrable _ _)
  have h0 : f ((x : ℂ) + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by simpa using hx
  rw [h0, sub_zero] at hftc
  rw [← hftc]
  calc |∫ t in (0 : ℝ)..y, vd f x t| ≤ ∫ t in (0 : ℝ)..y, |vd f x t| :=
        intervalIntegral.abs_integral_le_integral_abs hy
    _ ≤ ∫ t in (0 : ℝ)..y, (l / 2 * vd f x t ^ 2 + 1 / (2 * l)) := by
        have hc2 : Continuous fun t => l / 2 * vd f x t ^ 2 + 1 / (2 * l) := by fun_prop
        exact intervalIntegral.integral_mono_on hy (hc.abs.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _) fun t _ => abs_le_amgm _ hl
    _ = l / 2 * (∫ t in (0 : ℝ)..y, vd f x t ^ 2) + y / (2 * l) := by
        have hc3 : Continuous fun t => l / 2 * vd f x t ^ 2 := by fun_prop
        rw [intervalIntegral.integral_add (hc3.intervalIntegrable _ _)
          intervalIntegrable_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        ring

/-! ### Fubini on `ℂ = ℝ × ℝ` -/

theorem mk_eq_add (x t : ℝ) : (⟨x, t⟩ : ℂ) = (x : ℂ) + t * Complex.I :=
  Complex.ext (by simp) (by simp)

theorem integral_re_im (A B : ℝ → ℝ) :
    ∫ z : ℂ, A z.re * B z.im = (∫ x, A x) * ∫ y, B y := by
  have h := Complex.volume_preserving_equiv_real_prod.integral_comp'
    (fun p : ℝ × ℝ => A p.1 * B p.2)
  simp only [Complex.measurableEquivRealProd_apply] at h
  rw [h, Measure.volume_eq_prod, integral_prod_mul]

theorem integrable_re_im {A B : ℝ → ℝ} (hA : Integrable A) (hB : Integrable B) :
    Integrable fun z : ℂ => A z.re * B z.im := by
  have h := Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding (g := fun p : ℝ × ℝ => A p.1 * B p.2)
  have h2 : Integrable (fun p : ℝ × ℝ => A p.1 * B p.2) := by
    rw [Measure.volume_eq_prod]
    exact hA.mul_prod hB
  exact h.2 h2

/-- The vertical derivative of a compactly supported `C¹` function has compact support on each
vertical line. -/
theorem hasCompactSupport_vd {f : ℂ → ℝ} (hfc : HasCompactSupport f) (x : ℝ) :
    HasCompactSupport (vd f x) := by
  obtain ⟨M, hM⟩ := (hfc.fderiv (𝕜 := ℝ)).isCompact.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (K := Icc (-M) M) isCompact_Icc fun t ht => ?_
  have hz : (x : ℂ) + t * Complex.I ∉ tsupport (fderiv ℝ f) := by
    intro hz
    have h1 := hM hz
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |t| ≤ ‖(x : ℂ) + t * Complex.I‖ := by
      have := Complex.abs_im_le_norm ((x : ℂ) + t * Complex.I)
      simpa using this
    exact ht (abs_le.1 (h2.trans h1))
  show fderiv ℝ f ((x : ℂ) + t * Complex.I) Complex.I = 0
  rw [image_eq_zero_of_notMem_tsupport hz, ContinuousLinearMap.zero_apply]

theorem integrable_vd_sq {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (x : ℝ) :
    Integrable fun t => vd f x t ^ 2 := by
  have hs : HasCompactSupport ((fun y : ℝ => y ^ 2) ∘ vd f x) :=
    (hasCompactSupport_vd hfc x).comp_left (by norm_num)
  have hc : Continuous ((fun y : ℝ => y ^ 2) ∘ vd f x) := (continuous_pow 2).comp (continuous_vd hf x)
  exact hc.integrable_of_hasCompactSupport hs

/-- The vertical energy, line by line. -/
theorem integral_vd_sq {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable (fun x => ∫ t, vd f x t ^ 2) ∧
      ∫ x, ∫ t, vd f x t ^ 2 = ∫ z, (fderiv ℝ f z Complex.I) ^ 2 := by
  set K : ℂ → ℝ := fun z => (fderiv ℝ f z Complex.I) ^ 2 with hK
  have hKc : Continuous K := (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2)
  have hKs : HasCompactSupport K :=
    (hfc.fderiv_apply (𝕜 := ℝ) Complex.I).comp_left (g := fun y : ℝ => y ^ 2) (by norm_num)
  have hKi : Integrable K := hKc.integrable_of_hasCompactSupport hKs
  have hps := Complex.volume_preserving_equiv_real_prod.symm
  have e1 : ∀ p : ℝ × ℝ, K (Complex.measurableEquivRealProd.symm p) = vd f p.1 p.2 ^ 2 := by
    intro p
    rw [Complex.measurableEquivRealProd_symm_apply, mk_eq_add]
    rfl
  have hi : Integrable (fun p : ℝ × ℝ => vd f p.1 p.2 ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have h := (hps.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding (g := K)).2 hKi
    refine h.congr (Eventually.of_forall fun p => ?_)
    exact e1 p
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [← integral_prod _ hi, ← Measure.volume_eq_prod, ← hps.integral_comp' K]
  exact integral_congr_ae (Eventually.of_forall fun p => (e1 p).symm)

/-! ### The boundary bound on a strip -/

theorem integral_ind_Icc {a b : ℝ} (hab : a ≤ b) :
    ∫ x, (Icc a b).indicator (fun _ => (1 : ℝ)) x = b - a := by
  rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hab, smul_eq_mul,
    mul_one]

theorem integrable_ind_Icc (a b : ℝ) : Integrable ((Icc a b).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const measure_Icc_lt_top.ne)

/-- The indicator of the strip `|Re z| ≤ R`, `a ≤ Im z ≤ 2a`. -/
def sI (R a : ℝ) (z : ℂ) : ℝ :=
  (Icc (-R) R).indicator (fun _ => (1 : ℝ)) z.re * (Icc a (2 * a)).indicator (fun _ => 1) z.im

theorem sI_nonneg (R a : ℝ) (z : ℂ) : 0 ≤ sI R a z :=
  mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem integral_sI {R a : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) : ∫ z, sI R a z = 2 * R * a := by
  unfold sI
  rw [integral_re_im, integral_ind_Icc (by linarith), integral_ind_Icc (by linarith)]
  ring

theorem integrable_sI (R a : ℝ) : Integrable (sI R a) :=
  integrable_re_im (integrable_ind_Icc _ _) (integrable_ind_Icc _ _)

/-- **The boundary bound on a strip**: for `f` vanishing on `ℝ`,
`∫_strip |f| ≤ (λa/2) ∫ |∂_y f|² + 2Ra²/λ`. -/
theorem integral_sI_abs_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x : ℝ, f x = 0) {R a l : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hl : 0 < l) :
    ∫ z, sI R a z * |f z| ≤
      l * a / 2 * (∫ z, (fderiv ℝ f z Complex.I) ^ 2) + 2 * R * a ^ 2 / l := by
  set Q : ℝ → ℝ := fun x => ∫ t, vd f x t ^ 2 with hQ
  obtain ⟨hQi, hQE⟩ := integral_vd_sq hf hfc
  have hQ0 : ∀ x, 0 ≤ Q x := fun x => integral_nonneg fun t => sq_nonneg _
  set A1 : ℝ → ℝ := (Icc (-R) R).indicator Q with hA1
  set B1 : ℝ → ℝ := (Icc a (2 * a)).indicator fun _ => 1 with hB1
  set A2 : ℝ → ℝ := (Icc (-R) R).indicator fun _ => 1 with hA2
  have hA1i : Integrable A1 := hQi.indicator measurableSet_Icc
  have hbound : ∀ z : ℂ, sI R a z * |f z| ≤
      l / 2 * (A1 z.re * B1 z.im) + a / l * (A2 z.re * B1 z.im) := by
    intro z
    by_cases hre : z.re ∈ Icc (-R) R
    · by_cases him : z.im ∈ Icc a (2 * a)
      · have e1 : sI R a z = 1 := by simp [sI, hre, him]
        rw [e1, one_mul, hA1, hB1, hA2, indicator_of_mem hre, indicator_of_mem him,
          indicator_of_mem hre, mul_one, mul_one, mul_one]
        have hy : 0 ≤ z.im := ha.le.trans him.1
        have h1 := abs_le_vert hf hy (hf0 z.re) hl
        rw [← mk_eq_add, Complex.eta] at h1
        have h2 : ∫ t in (0 : ℝ)..z.im, vd f z.re t ^ 2 ≤ Q z.re := by
          rw [intervalIntegral.integral_of_le hy]
          exact setIntegral_le_integral (integrable_vd_sq hf hfc _)
            (Eventually.of_forall fun t => sq_nonneg _)
        have h3 : z.im / (2 * l) ≤ a / l := by
          rw [div_le_div_iff₀ (by linarith) hl]
          nlinarith [him.2]
        calc |f z| ≤ l / 2 * (∫ t in (0 : ℝ)..z.im, vd f z.re t ^ 2) + z.im / (2 * l) := h1
          _ ≤ l / 2 * Q z.re + a / l := by gcongr
      · have e1 : sI R a z = 0 := by simp [sI, him]
        rw [e1, zero_mul, hB1, indicator_of_notMem him, mul_zero, mul_zero, mul_zero, mul_zero,
          add_zero]
    · have e1 : sI R a z = 0 := by simp [sI, hre]
      rw [e1, zero_mul, hA1, hA2, indicator_of_notMem hre, indicator_of_notMem hre]
      simp
  have hRi : Integrable fun z : ℂ => l / 2 * (A1 z.re * B1 z.im) + a / l * (A2 z.re * B1 z.im) :=
    ((integrable_re_im hA1i (integrable_ind_Icc _ _)).const_mul _).add
      ((integrable_re_im (integrable_ind_Icc _ _) (integrable_ind_Icc _ _)).const_mul _)
  have hmono := integral_mono_of_nonneg
    (Eventually.of_forall fun z => mul_nonneg (sI_nonneg R a z) (abs_nonneg (f z))) hRi
    (Eventually.of_forall hbound)
  refine hmono.trans ?_
  rw [integral_add ((integrable_re_im hA1i (integrable_ind_Icc _ _)).const_mul _)
      ((integrable_re_im (integrable_ind_Icc _ _) (integrable_ind_Icc _ _)).const_mul _),
    integral_const_mul, integral_const_mul, integral_re_im, integral_re_im,
    integral_ind_Icc (by linarith), integral_ind_Icc (by linarith), ← hQE]
  have hA1le : ∫ x, A1 x ≤ ∫ x, Q x := by
    rw [hA1, integral_indicator measurableSet_Icc]
    exact setIntegral_le_integral hQi (Eventually.of_forall hQ0)
  have e : 2 * a - a = a := by ring
  rw [e]
  have : l / 2 * ((∫ x, A1 x) * a) ≤ l / 2 * ((∫ x, Q x) * a) := by gcongr
  have e2 : a / l * ((R - -R) * a) = 2 * R * a ^ 2 / l := by field_simp; ring
  rw [e2]
  linarith

/-! ### The strip integrand -/

/-- The strip test: `cmTest (cutH G n) + lift_n ΔG / 2π`. -/
def sfun (G : ℂ → ℝ) (n : ℕ) (z : ℂ) : ℝ :=
  -(2 * Real.pi)⁻¹ * (Δ (N37_3.cutH G n) z - N37_3.lift n z * Δ G z)

theorem gradInner_cut_sub {f G : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hG : ContDiff ℝ 1 G) (n : ℕ)
    (z : ℂ) :
    gradInner f (N37_3.cutH G n) z - gradInner (fun y => f y * N37_3.lift n y) G z =
      G z * gradInner f (N37_3.lift n) z - f z * gradInner (N37_3.lift n) G z := by
  have hl : DifferentiableAt ℝ (N37_3.lift n) z :=
    (N37_3.contDiff_lift n).differentiable (by simp) z
  have hGd : DifferentiableAt ℝ G z := hG.differentiable one_ne_zero z
  have hfd : DifferentiableAt ℝ f z := hf.differentiable one_ne_zero z
  have e1 : fderiv ℝ (N37_3.cutH G n) z = G z • fderiv ℝ (N37_3.lift n) z +
      N37_3.lift n z • fderiv ℝ G z := by
    unfold N37_3.cutH
    exact fderiv_mul hGd hl
  have e2 : fderiv ℝ (fun y => f y * N37_3.lift n y) z = f z • fderiv ℝ (N37_3.lift n) z +
      N37_3.lift n z • fderiv ℝ f z := fderiv_mul hfd hl
  simp only [gradInner, e1, e2, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- **The strip integrand.** -/
theorem integral_mul_sfun {f G : ℂ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G) (n : ℕ) :
    ∫ z, f z * sfun G n z = (2 * Real.pi)⁻¹ *
      ∫ z, (G z * gradInner f (N37_3.lift n) z - f z * gradInner (N37_3.lift n) G z) := by
  have hl := N37_3.contDiff_lift n
  have hcut : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (N37_3.cutH G n) := hG.mul hl
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  have hfl : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => f y * N37_3.lift n y := hf.mul hl
  have hflc : HasCompactSupport fun y => f y * N37_3.lift n y := hfc.mul_right
  -- integration by parts twice, with the compact supports of `f` and `f·lift`
  have i1 : ∫ z, gradInner f (N37_3.cutH G n) z = -∫ z, N37_3.cutH G n z * Δ f z := by
    have := integral_gradInner_eq_neg_integral_mul_laplacian (u := N37_3.cutH G n) (φ := f)
      (hcut.of_le h1) (hf.of_le h2) hfc
    rw [← this]
    congr 1; funext z; simp only [gradInner]; ring
  have i1' : ∫ z, N37_3.cutH G n z * Δ f z = ∫ z, f z * Δ (N37_3.cutH G n) z :=
    LQGMetric.CONF.ZBM.integral_mul_laplacian_comm (hcut.of_le h2) (hf.of_le h2) hfc
  have i2 : ∫ z, gradInner (fun y => f y * N37_3.lift n y) G z =
      -∫ z, G z * Δ (fun y => f y * N37_3.lift n y) z := by
    have := integral_gradInner_eq_neg_integral_mul_laplacian (u := G)
      (φ := fun y => f y * N37_3.lift n y) (hG.of_le h1) (hfl.of_le h2) hflc
    rw [← this]
    congr 1; funext z; simp only [gradInner]; ring
  have i2' : ∫ z, G z * Δ (fun y => f y * N37_3.lift n y) z =
      ∫ z, (f z * N37_3.lift n z) * Δ G z :=
    LQGMetric.CONF.ZBM.integral_mul_laplacian_comm (hG.of_le h2) (hfl.of_le h2) hflc
  -- integrability
  have hc1 : Continuous fun z => f z * Δ (N37_3.cutH G n) z :=
    hf.continuous.mul (LQGMetric.CONF.ZBM.contDiff_laplacian_of_smooth hcut)
  have hc2 : Continuous fun z => (f z * N37_3.lift n z) * Δ G z :=
    hfl.continuous.mul (LQGMetric.CONF.ZBM.contDiff_laplacian_of_smooth hG)
  have hI1 : Integrable fun z => f z * Δ (N37_3.cutH G n) z :=
    hc1.integrable_of_hasCompactSupport hfc.mul_right
  have hI2 : Integrable fun z => (f z * N37_3.lift n z) * Δ G z :=
    hc2.integrable_of_hasCompactSupport hflc.mul_right
  have hgi : ∀ {u φ : ℂ → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 φ → HasCompactSupport u →
      Integrable (gradInner u φ) := by
    intro u φ hu hφ huc
    have hc : Continuous (gradInner u φ) := by
      unfold gradInner
      exact (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).add
        (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
    refine hc.integrable_of_hasCompactSupport ?_
    unfold gradInner
    exact ((huc.fderiv_apply (𝕜 := ℝ) 1).mul_right).add ((huc.fderiv_apply (𝕜 := ℝ) _).mul_right)
  have hg1 := hgi (hf.of_le h1) (hcut.of_le h1) hfc
  have hg2 := hgi (hfl.of_le h1) (hG.of_le h1) hflc
  have hdiff : ∫ z, (G z * gradInner f (N37_3.lift n) z - f z * gradInner (N37_3.lift n) G z) =
      (∫ z, gradInner f (N37_3.cutH G n) z) -
        ∫ z, gradInner (fun y => f y * N37_3.lift n y) G z := by
    rw [← integral_sub hg1 hg2]
    congr 1; funext z
    exact (gradInner_cut_sub (hf.of_le h1) (hG.of_le h1) n z).symm
  rw [hdiff, i1, i2, i1', i2']
  have e : ∀ z, f z * sfun G n z = -(2 * Real.pi)⁻¹ *
      (f z * Δ (N37_3.cutH G n) z - (f z * N37_3.lift n z) * Δ G z) := fun z => by
    simp only [sfun]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub hI1 hI2]
  ring

/-! ### Pointwise bounds on the strip -/

theorem abs_gradInner_le_strip (u φ : ℂ → ℝ) (z : ℂ) :
    |gradInner u φ z| ≤ 2 * (‖fderiv ℝ u z‖ * ‖fderiv ℝ φ z‖) := by
  have h1 : ∀ v : ℂ, ‖v‖ = 1 → |fderiv ℝ u z v * fderiv ℝ φ z v| ≤
      ‖fderiv ℝ u z‖ * ‖fderiv ℝ φ z‖ := by
    intro v hv
    rw [abs_mul]
    have a1 : |fderiv ℝ u z v| ≤ ‖fderiv ℝ u z‖ := by
      have := (fderiv ℝ u z).le_opNorm v
      rwa [hv, mul_one, Real.norm_eq_abs] at this
    have a2 : |fderiv ℝ φ z v| ≤ ‖fderiv ℝ φ z‖ := by
      have := (fderiv ℝ φ z).le_opNorm v
      rwa [hv, mul_one, Real.norm_eq_abs] at this
    exact mul_le_mul a1 a2 (abs_nonneg _) (norm_nonneg _)
  unfold gradInner
  refine (abs_add_le _ _).trans ?_
  have := h1 1 (by simp)
  have := h1 Complex.I (by simp)
  linarith

/-- The constants of the shift: a bound `M` of `∇G`, with `|G z| ≤ M |Im z|`, and a radius `R`
outside of which (in `|Re z|`) `G` and `∇G` vanish. -/
theorem exists_consts {G : ℂ → ℝ} (hG1 : ContDiff ℝ 1 G) (hGc : HasCompactSupport G)
    (hG0 : ∀ x : ℝ, G x = 0) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 ≤ R ∧ (∀ z, ‖fderiv ℝ G z‖ ≤ M) ∧ (∀ z, |G z| ≤ M * |z.im|) ∧
      ∀ z : ℂ, R < |z.re| → G z = 0 ∧ fderiv ℝ G z = 0 := by
  obtain ⟨M, hM⟩ := (hG1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hGc.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hLip : LipschitzWith M.toNNReal G :=
    lipschitzWith_of_nnnorm_fderiv_le (hG1.differentiable one_ne_zero) fun x => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hM x).trans (Real.le_coe_toNNReal M)
  have hGim : ∀ z : ℂ, |G z| ≤ M * |z.im| := by
    intro z
    have h := hLip.dist_le_mul z (z.re : ℂ)
    rw [hG0, Real.dist_eq, sub_zero, Complex.dist_of_re_eq (by simp), Complex.ofReal_im,
      Real.dist_eq, sub_zero, Real.coe_toNNReal _ hM0] at h
    exact h
  obtain ⟨R, hR⟩ := hGc.isCompact.isBounded.subset_closedBall 0
  refine ⟨M, max R 0, hM0, le_max_right _ _, hM, hGim, fun z hz => ?_⟩
  have hz : z ∉ tsupport G := by
    intro h
    have h1 := hR h
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have := Complex.abs_re_le_norm z
    linarith [le_max_left R 0]
  refine ⟨image_eq_zero_of_notMem_tsupport hz, ?_⟩
  by_contra h
  exact hz (support_fderiv_subset ℝ h)

theorem fderiv_lift_eq_zero (n : ℕ) {z : ℂ}
    (hz : z.im ∉ Icc (1 / ((n : ℝ) + 1)) (2 / ((n : ℝ) + 1))) : fderiv ℝ (N37_3.lift n) z = 0 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases not_and_or.1 hz with h | h
  · have h0 : ((n : ℝ) + 1) * z.im - 1 < 0 := by
      rw [div_le_iff₀ hpos] at h
      linarith
    have hev : N37_3.lift n =ᶠ[𝓝 z] fun _ => 0 := by
      have ho : IsOpen {w : ℂ | ((n : ℝ) + 1) * w.im - 1 < 0} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds h0] with w hw
      exact N37_3.lift_eq_zero (le_of_lt hw)
    rw [hev.fderiv_eq, fderiv_const_apply]
  · have h1 : 1 < ((n : ℝ) + 1) * z.im - 1 := by
      rw [le_div_iff₀ hpos] at h
      linarith
    have hev : N37_3.lift n =ᶠ[𝓝 z] fun _ => 1 := by
      have ho : IsOpen {w : ℂ | 1 < ((n : ℝ) + 1) * w.im - 1} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [ho.mem_nhds h1] with w hw
      exact N37_3.lift_eq_one (le_of_lt hw)
    rw [hev.fderiv_eq, fderiv_const_apply]

theorem norm_fderiv_lift_le (n : ℕ) {B : NNReal}
    (hB : ∀ x, ‖deriv Real.smoothTransition x‖₊ ≤ B) (z : ℂ) :
    ‖fderiv ℝ (N37_3.lift n) z‖ ≤ B * ((n : ℝ) + 1) := by
  have hf := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (N37_3.lipschitz_lift n hB)
  push_cast at hf
  exact hf

/-- The two strip integrands are bounded on the strip and vanish off it. -/
theorem strip_bounds {f G : ℂ → ℝ} {M R : ℝ} (hM0 : 0 ≤ M) (hMd : ∀ z, ‖fderiv ℝ G z‖ ≤ M)
    (hMG : ∀ z, |G z| ≤ M * |z.im|) (hR : ∀ z : ℂ, R < |z.re| → G z = 0 ∧ fderiv ℝ G z = 0)
    {B : NNReal} (hB : ∀ x, ‖deriv Real.smoothTransition x‖₊ ≤ B) (n : ℕ) (z : ℂ) :
    |G z * gradInner f (N37_3.lift n) z| ≤
        4 * M * B * (‖fderiv ℝ f z‖ * sI R (1 / ((n : ℝ) + 1)) z) ∧
      |f z * gradInner (N37_3.lift n) G z| ≤
        2 * M * B * ((n : ℝ) + 1) * (sI R (1 / ((n : ℝ) + 1)) z * |f z|) := by
  set a := 1 / ((n : ℝ) + 1) with ha
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hB0 : (0 : ℝ) ≤ B := B.2
  have h2a : 2 * a = 2 / ((n : ℝ) + 1) := by rw [ha]; ring
  have hgi0 : ∀ {u φ : ℂ → ℝ}, fderiv ℝ u z = 0 ∨ fderiv ℝ φ z = 0 → gradInner u φ z = 0 := by
    intro u φ h
    rcases h with h | h <;> simp [gradInner, h]
  by_cases hre : z.re ∈ Icc (-R) R
  · by_cases him : z.im ∈ Icc a (2 * a)
    · have e1 : sI R a z = 1 := by simp [sI, hre, him]
      rw [e1, mul_one, one_mul]
      have hl := norm_fderiv_lift_le n hB z
      have him0 : 0 ≤ z.im := (div_nonneg zero_le_one hpos.le).trans him.1
      have hG2 : |G z| ≤ M * (2 * a) := by
        refine (hMG z).trans ?_
        rw [abs_of_nonneg him0]
        exact mul_le_mul_of_nonneg_left him.2 hM0
      have hna : ((n : ℝ) + 1) * a = 1 := by rw [ha]; field_simp
      constructor
      · rw [abs_mul]
        calc |G z| * |gradInner f (N37_3.lift n) z|
            ≤ (M * (2 * a)) * (2 * (‖fderiv ℝ f z‖ * (B * ((n : ℝ) + 1)))) := by
              refine mul_le_mul hG2 ((abs_gradInner_le_strip _ _ z).trans ?_) (abs_nonneg _)
                (by positivity)
              gcongr
          _ = 4 * M * B * ‖fderiv ℝ f z‖ * (((n : ℝ) + 1) * a) := by ring
          _ = _ := by rw [hna]; ring
      · rw [abs_mul]
        calc |f z| * |gradInner (N37_3.lift n) G z|
            ≤ |f z| * (2 * ((B * ((n : ℝ) + 1)) * M)) := by
              refine mul_le_mul_of_nonneg_left ((abs_gradInner_le_strip _ _ z).trans ?_) (abs_nonneg _)
              gcongr
              exact hMd z
          _ = _ := by ring
    · have e1 : sI R a z = 0 := by simp [sI, him]
      have hz0 : fderiv ℝ (N37_3.lift n) z = 0 := fderiv_lift_eq_zero n (by rwa [← h2a])
      rw [e1, hgi0 (Or.inr hz0), hgi0 (Or.inl hz0)]
      simp
  · have e1 : sI R a z = 0 := by simp [sI, hre]
    have hRz : R < |z.re| := by
      by_contra h
      exact hre (abs_le.1 (not_lt.1 h))
    obtain ⟨hG, hDG⟩ := hR z hRz
    rw [e1, hG, hgi0 (Or.inr hDG)]
    simp

theorem measurable_sI (R a : ℝ) : Measurable (sI R a) :=
  ((measurable_const.indicator measurableSet_Icc).comp Complex.measurable_re).mul
    ((measurable_const.indicator measurableSet_Icc).comp Complex.measurable_im)

theorem sI_le_one (R a : ℝ) (z : ℂ) : sI R a z ≤ 1 := by
  unfold sI
  have h1 : (Icc (-R) R).indicator (fun _ => (1 : ℝ)) z.re ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (le_refl _)
  have h2 : (Icc a (2 * a)).indicator (fun _ => (1 : ℝ)) z.im ≤ 1 :=
    indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (le_refl _)
  have h0 : 0 ≤ (Icc a (2 * a)).indicator (fun _ => (1 : ℝ)) z.im :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  nlinarith [indicator_nonneg (fun _ _ => zero_le_one) (s := Icc (-R) R)
    (f := fun _ => (1 : ℝ)) z.re]

/-- **The strip estimate**: `|∫ f s_n| ≤ K √(1/(n+1)) √(∫ |∇f|²)` for every `f` smooth with
compact support vanishing on `ℝ`. -/
theorem abs_integral_sfun_le {G : ℂ → ℝ} (hG : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) (hG0 : ∀ x : ℝ, G x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) (f : ℂ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f →
      HasCompactSupport f → (∀ x : ℝ, f x = 0) →
      |∫ z, f z * sfun G n z| ≤
        K * Real.sqrt (1 / ((n : ℝ) + 1)) * Real.sqrt (∫ z, ‖fderiv ℝ f z‖ ^ 2) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 le_top
  obtain ⟨M, R, hM0, hR0, hMd, hMG, hR⟩ := exists_consts (hG.of_le h1) hGc hG0
  obtain ⟨B, hB⟩ := N37_3.exists_deriv_bound
  have hB0 : (0 : ℝ) ≤ B := B.2
  set c := (2 * Real.pi)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨2 * c * (M * B) * Real.sqrt (24 * R), by positivity, fun n f hf hfc hf0 => ?_⟩
  have hf1 : ContDiff ℝ 1 f := hf.of_le h1
  have hG1 : ContDiff ℝ 1 G := hG.of_le h1
  have hl1 : ContDiff ℝ 1 (N37_3.lift n) := (N37_3.contDiff_lift n).of_le h1
  set a := 1 / ((n : ℝ) + 1) with ha
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha0 : 0 < a := by positivity
  have hna : ((n : ℝ) + 1) * a = 1 := by rw [ha]; field_simp
  set E := ∫ z, ‖fderiv ℝ f z‖ ^ 2 with hE
  have hDc : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
  have hEi : Integrable fun z => ‖fderiv ℝ f z‖ ^ 2 := by
    have hs : HasCompactSupport ((fun y : ℝ => y ^ 2) ∘ fun z => ‖fderiv ℝ f z‖) :=
      (hfc.fderiv (𝕜 := ℝ)).norm.comp_left (by norm_num)
    have hcc : Continuous ((fun y : ℝ => y ^ 2) ∘ fun z => ‖fderiv ℝ f z‖) :=
      (continuous_pow 2).comp hDc.norm
    exact hcc.integrable_of_hasCompactSupport hs
  have hE0 : 0 ≤ E := integral_nonneg fun z => sq_nonneg _
  have hEy : ∫ z, (fderiv ℝ f z Complex.I) ^ 2 ≤ E := by
    refine integral_mono ?_ hEi fun z => ?_
    · have hs : HasCompactSupport ((fun y : ℝ => y ^ 2) ∘ fun z => fderiv ℝ f z Complex.I) :=
        (hfc.fderiv_apply (𝕜 := ℝ) Complex.I).comp_left (by norm_num)
      have hcc : Continuous ((fun y : ℝ => y ^ 2) ∘ fun z => fderiv ℝ f z Complex.I) :=
        (continuous_pow 2).comp (hDc.clm_apply continuous_const)
      exact hcc.integrable_of_hasCompactSupport hs
    · have := (fderiv ℝ f z).le_opNorm Complex.I
      rw [Complex.norm_I, mul_one] at this
      have h0 : |fderiv ℝ f z Complex.I| ≤ ‖fderiv ℝ f z‖ := by rwa [← Real.norm_eq_abs]
      have := sq_le_sq' (neg_le_of_abs_le h0) (le_of_abs_le h0)
      simpa using this
  -- the two integrands
  set T1 : ℂ → ℝ := fun z => G z * gradInner f (N37_3.lift n) z with hT1
  set T2 : ℂ → ℝ := fun z => f z * gradInner (N37_3.lift n) G z with hT2
  have hgc : ∀ {u φ : ℂ → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 φ → Continuous (gradInner u φ) := by
    intro u φ hu hφ
    unfold gradInner
    exact (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).add
      (((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hgs : HasCompactSupport (gradInner f (N37_3.lift n)) := by
    unfold gradInner
    exact ((hfc.fderiv_apply (𝕜 := ℝ) 1).mul_right).add ((hfc.fderiv_apply (𝕜 := ℝ) _).mul_right)
  have hT1i : Integrable T1 :=
    (hG.continuous.mul (hgc hf1 hl1)).integrable_of_hasCompactSupport hgs.mul_left
  have hT2i : Integrable T2 :=
    (hf.continuous.mul (hgc hl1 hG1)).integrable_of_hasCompactSupport hfc.mul_right
  have hbd := strip_bounds (f := f) hM0 hMd hMG hR hB n
  have hsIf : Integrable fun z => sI R a z * |f z| := by
    refine (hf.continuous.integrable_of_hasCompactSupport hfc).abs.mono'
      ((measurable_sI R a).aestronglyMeasurable.mul hf.continuous.abs.aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (sI_nonneg R a z)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sI_le_one R a z)
  have key : ∀ l : ℝ, 0 < l → |∫ z, f z * sfun G n z| ≤
      l * (c * (3 * M * B * E)) + c * (8 * M * B * R * a) / l := by
    intro l hl
    rw [integral_mul_sfun hf hfc hG n, abs_mul, abs_of_nonneg hc0]
    -- `∫ |T1|`
    have hA : ∫ z, |T1 z| ≤ 4 * M * B * (l / 2 * E + 2 * R * a / (2 * l)) := by
      have hb : ∀ z, |T1 z| ≤ 4 * M * B * (l / 2 * ‖fderiv ℝ f z‖ ^ 2 + sI R a z / (2 * l)) := by
        intro z
        refine (hbd z).1.trans ?_
        gcongr
        have h2 := abs_le_amgm ‖fderiv ℝ f z‖ hl
        rw [abs_of_nonneg (norm_nonneg _)] at h2
        have h3 := sI_nonneg R a z
        have h4 := sI_le_one R a z
        have h5 : 0 ≤ l / 2 * ‖fderiv ℝ f z‖ ^ 2 := by positivity
        calc ‖fderiv ℝ f z‖ * sI R a z ≤ (l / 2 * ‖fderiv ℝ f z‖ ^ 2 + 1 / (2 * l)) * sI R a z :=
              mul_le_mul_of_nonneg_right h2 h3
          _ ≤ l / 2 * ‖fderiv ℝ f z‖ ^ 2 + sI R a z / (2 * l) := by
              rw [add_mul, div_eq_mul_one_div (sI R a z), mul_comm (sI R a z) (1 / (2 * l))]
              have : l / 2 * ‖fderiv ℝ f z‖ ^ 2 * sI R a z ≤ l / 2 * ‖fderiv ℝ f z‖ ^ 2 :=
                mul_le_of_le_one_right h5 h4
              linarith
      have hi : Integrable fun z => 4 * M * B * (l / 2 * ‖fderiv ℝ f z‖ ^ 2 + sI R a z / (2 * l)) :=
        ((hEi.const_mul _).add ((integrable_sI R a).div_const _)).const_mul _
      refine (integral_mono hT1i.abs hi hb).trans (le_of_eq ?_)
      rw [integral_const_mul, integral_add (hEi.const_mul _) ((integrable_sI R a).div_const _),
        integral_const_mul, integral_div, integral_sI hR0 ha0.le]
    -- `∫ |T2|`
    have hB2 : ∫ z, |T2 z| ≤ 2 * M * B * ((n : ℝ) + 1) * (l * a / 2 * E + 2 * R * a ^ 2 / l) := by
      have h1' := integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg (T2 z))
        (hsIf.const_mul (2 * M * B * ((n : ℝ) + 1))) (Eventually.of_forall fun z => (hbd z).2)
      rw [integral_const_mul] at h1'
      refine h1'.trans ?_
      gcongr
      refine (integral_sI_abs_le hf1 hfc hf0 hR0 ha0 hl).trans ?_
      gcongr
    have hsplit : |∫ z, (T1 z - T2 z)| ≤ (∫ z, |T1 z|) + ∫ z, |T2 z| := by
      refine (abs_integral_le_integral_abs).trans ?_
      rw [← integral_add hT1i.abs hT2i.abs]
      exact integral_mono (hT1i.sub hT2i).abs (hT1i.abs.add hT2i.abs) fun z => abs_sub _ _
    have hfin : 4 * M * B * (l / 2 * E + 2 * R * a / (2 * l)) +
        2 * M * B * ((n : ℝ) + 1) * (l * a / 2 * E + 2 * R * a ^ 2 / l) =
        l * (3 * M * B * E) + 8 * M * B * R * a / l := by
      have e1 : 2 * M * B * ((n : ℝ) + 1) * (l * a / 2 * E + 2 * R * a ^ 2 / l) =
          M * B * l * E * (((n : ℝ) + 1) * a) + 4 * M * B * R * a * (((n : ℝ) + 1) * a) / l := by
        field_simp
        ring
      rw [e1, hna]
      field_simp
      ring
    calc c * |∫ z, (T1 z - T2 z)| ≤ c * ((∫ z, |T1 z|) + ∫ z, |T2 z|) :=
          mul_le_mul_of_nonneg_left hsplit hc0
      _ ≤ c * (l * (3 * M * B * E) + 8 * M * B * R * a / l) := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          rw [← hfin]
          exact add_le_add hA hB2
      _ = l * (c * (3 * M * B * E)) + c * (8 * M * B * R * a) / l := by ring
  have h2 := le_two_sqrt_of_forall (by positivity) (by positivity) key
  refine h2.trans (le_of_eq ?_)
  have e : c * (3 * M * B * E) * (c * (8 * M * B * R * a)) = (c * (M * B)) ^ 2 * (24 * R * (a * E)) := by
    ring
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul ha0.le]
  ring

end IGBlueprint.Lib.N37_3St
