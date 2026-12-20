import IGBlueprint.Lib.N26_6Base

/-!
# Node 26.6, second part: the odd case

For a smooth odd test `ψ` in `B(0, r)` and `G = Δψ · oddExt f` (an even integrand):

* `∫ G = 2 ∫_{Im > 0} G` (`integral_even`).
* With `Θ_c(z) = θ(c Im z)` (the profile of `N26_6`), `∫ Θ_c G → ∫_{Im > 0} G` as `c → ∞`.
* `ψ Θ_c` is supported in the half disk, where `oddExt f = f` is harmonic, so Green's identity
  gives `∫ Θ_c G = -∫ R_c` with `R_c = F (ψ ΔΘ_c + 2 ∇ψ · ∇Θ_c)` (`harm_step`).
* By `2 θ' + t θ'' = β`, `R_c` is the dyadic transverse test of `ψ₁ = ∂_y ψ(·, 0)` (`bank_eq`)
  up to a remainder bounded by `|F| (|t² θ''(t)| + |t θ'(t)|)` at `t = c Im z` (`E_bound`),
  which tends to `0` by dominated convergence. The weak boundary condition kills the main term.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Laplacian
open scoped Real ComplexConjugate

namespace IGBlueprint.Lib.N26_6

open IGBlueprint IGBlueprint.Lib.N26_2
open QuantumZipper.K3 (gradInner laplacian_eq_fderiv_fderiv contDiff_fderiv_apply_K3
  laplacian_eq_zero_of_notMem_tsupport)

/-! ### Definitions -/

/-- The fixed bump of §24. -/
def bb : ℝ → ℝ := bumpIn (Ioo (1 / 2) 1)

/-- The transverse derivative on the real axis. -/
def dI (ψ : ℂ → ℝ) (x : ℝ) : ℝ := fderiv ℝ ψ (x : ℂ) Complex.I

/-- The dyadic transverse test. -/
def gb (β ψ₁ : ℝ → ℝ) (d : ℝ) (z : ℂ) : ℝ := ψ₁ z.re * d * β (d * z.im)

/-- The main term. -/
def Mf (β ψ₁ : ℝ → ℝ) (F : ℂ → ℝ) (d : ℝ) (z : ℂ) : ℝ := F z * gb β ψ₁ d z

/-- The cutoff error. -/
def Rf (β : ℝ → ℝ) (ψ F : ℂ → ℝ) (c : ℝ) (z : ℂ) : ℝ :=
  F z * (ψ z * (c ^ 2 * Gd β (c * z.im)) + 2 * (fderiv ℝ ψ z Complex.I * (Gp β (c * z.im) * c)))

/-- The cutoff `Θ(z) = θ(c Im z)`. -/
def Th (β : ℝ → ℝ) (c : ℝ) (z : ℂ) : ℝ := th β (c * z.im)

theorem bb_spec : smoothReal bb ∧ (∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → bb t = 0) ∧ (∀ t, 0 ≤ bb t) ∧
    ∫ t, bb t = 1 := by
  obtain ⟨h1, -, h3, h4, h5⟩ := bumpIn_spec
  exact ⟨h1, fun t ht => image_eq_zero_of_notMem_tsupport fun h => ht (h3 h), h4, h5⟩

/-! ### Calculus of the cutoff -/

section Cutoff

variable {β : ℝ → ℝ}

theorem hasFDerivAt_cim (c : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => c * w.im) (c • Complex.imCLM) z :=
  Complex.imCLM.hasFDerivAt.const_mul c

theorem hasFDerivAt_Th (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (c : ℝ) (z : ℂ) : HasFDerivAt (Th β c) (Gp β (c * z.im) • c • Complex.imCLM) z :=
  (hasDerivAt_th hc hs (c * z.im)).comp_hasFDerivAt z (hasFDerivAt_cim c z)

theorem fderiv_Th (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (c : ℝ) (z v : ℂ) : fderiv ℝ (Th β c) z v = Gp β (c * z.im) * (c * v.im) := by
  rw [(hasFDerivAt_Th hc hs c z).fderiv]
  simp only [ContinuousLinearMap.smul_apply, Complex.imCLM_apply, smul_eq_mul]

theorem contDiff_Th (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) (c : ℝ) :
    ContDiff ℝ 2 (Th β c) :=
  (contDiff_th hc hs).comp (contDiff_const.mul Complex.imCLM.contDiff)

theorem laplacian_Th (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (c : ℝ) (z : ℂ) : Δ (Th β c) z = c ^ 2 * Gd β (c * z.im) := by
  have h1 : (fun w => fderiv ℝ (Th β c) w 1) = fun _ => (0 : ℝ) := funext fun w => by
    rw [fderiv_Th hc hs]; simp
  have h2 : (fun w => fderiv ℝ (Th β c) w Complex.I) = fun w => Gp β (c * w.im) * c :=
    funext fun w => by rw [fderiv_Th hc hs]; simp
  have hG := hasDerivAt_Gp hc hs (c * z.im)
  have h3' := hG.comp_hasFDerivAt z (hasFDerivAt_cim c z)
  have h3 : HasFDerivAt (fun w : ℂ => Gp β (c * w.im) * c)
      (c • Gd β (c * z.im) • c • Complex.imCLM) z := by
    have := h3'.mul_const c
    exact this
  rw [laplacian_eq_fderiv_fderiv (contDiff_Th hc hs c) z, h1, h2, h3.fderiv]
  simp only [fderiv_const_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply,
    Complex.imCLM_apply, Complex.I_im, smul_eq_mul]
  ring

end Cutoff

/-! ### An odd test is `y ∂_y ψ(x, 0) + O(y²)` -/

theorem odd_taylor {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (hodd : ∀ z, ψ (conj z) = -ψ z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ,
      |fderiv ℝ ψ z Complex.I - fderiv ℝ ψ (z.re : ℂ) Complex.I| ≤ M * |z.im| ∧
      |ψ z - z.im * fderiv ℝ ψ (z.re : ℂ) Complex.I| ≤ M * z.im ^ 2 := by
  have h2 : ContDiff ℝ 1 (fun w => fderiv ℝ ψ w Complex.I) := contDiff_fderiv_apply_K3 hψ Complex.I
  have h2c : HasCompactSupport (fun w => fderiv ℝ ψ w Complex.I) :=
    (hc.fderiv (𝕜 := ℝ)).mono' fun w hw => subset_tsupport _ fun h => hw (by
      show fderiv ℝ ψ w Complex.I = 0
      rw [h, ContinuousLinearMap.zero_apply])
  obtain ⟨M, hM⟩ := (h2.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (h2c.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hd2 : Differentiable ℝ (fun w => fderiv ℝ ψ w Complex.I) := h2.differentiable one_ne_zero
  have hlip : ∀ z w : ℂ, |fderiv ℝ ψ z Complex.I - fderiv ℝ ψ w Complex.I| ≤ M * ‖z - w‖ := by
    intro z w
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hd2 x) (fun x _ => hM x)
      convex_univ (mem_univ w) (mem_univ z)
    rwa [Real.norm_eq_abs] at this
  have hnI : ∀ x s : ℝ, ‖((x : ℂ) + (s : ℂ) * Complex.I) - (x : ℂ)‖ = |s| := fun x s => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  refine ⟨M, hM0, fun z => ⟨?_, ?_⟩⟩
  · have e : ‖z - (z.re : ℂ)‖ = |z.im| := by
      have := hnI z.re z.im
      rwa [Complex.re_add_im] at this
    have := hlip z z.re
    rwa [e] at this
  · have h0 : ψ (z.re : ℂ) = 0 := by
      have := hodd (z.re : ℂ)
      rw [Complex.conj_ofReal] at this
      linarith
    have hγ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (z.re : ℂ) + (s : ℂ) * Complex.I) Complex.I s :=
      fun s => by
        simpa using ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).const_add (z.re : ℂ)
    have hg : ∀ s : ℝ, HasDerivAt
        (fun s : ℝ => ψ ((z.re : ℂ) + (s : ℂ) * Complex.I) - s * fderiv ℝ ψ (z.re : ℂ) Complex.I)
        (fderiv ℝ ψ ((z.re : ℂ) + (s : ℂ) * Complex.I) Complex.I -
          fderiv ℝ ψ (z.re : ℂ) Complex.I) s := by
      intro s
      have h1 := ((hψ.differentiable two_ne_zero)
        ((z.re : ℂ) + (s : ℂ) * Complex.I)).hasFDerivAt.comp_hasDerivAt s (hγ s)
      have h2 := hasDerivAt_mul_const (x := s) (fderiv ℝ ψ (z.re : ℂ) Complex.I)
      exact h1.sub h2
    have hbd : ∀ s ∈ uIcc (0 : ℝ) z.im,
        ‖fderiv ℝ ψ ((z.re : ℂ) + (s : ℂ) * Complex.I) Complex.I -
          fderiv ℝ ψ (z.re : ℂ) Complex.I‖ ≤ M * |z.im| := by
      intro s hs
      rw [Real.norm_eq_abs]
      refine (hlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hM0)
      rw [hnI]
      simpa using abs_sub_left_of_mem_uIcc hs
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (hg s).hasDerivWithinAt) hbd (convex_uIcc 0 z.im) left_mem_uIcc right_mem_uIcc
    simp only [Complex.ofReal_zero, zero_mul, add_zero, h0, sub_zero, Complex.re_add_im,
      Real.norm_eq_abs] at hmv
    calc |ψ z - z.im * fderiv ℝ ψ (z.re : ℂ) Complex.I| ≤ M * |z.im| * |z.im| := hmv
      _ = M * z.im ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

/-! ### Symmetry -/

theorem integral_even {G : ℂ → ℝ} (hG : Integrable G) (heven : ∀ z, G (conj z) = G z) :
    ∫ z, G z = 2 * ∫ z, {w : ℂ | 0 < w.im}.indicator G z := by
  have hm1 : MeasurableSet {w : ℂ | 0 < w.im} :=
    measurableSet_lt measurable_const Complex.measurable_im
  have hm2 : MeasurableSet {w : ℂ | w.im < 0} :=
    measurableSet_lt Complex.measurable_im measurable_const
  have hae : G =ᵐ[volume] fun z => {w : ℂ | 0 < w.im}.indicator G z +
      {w : ℂ | w.im < 0}.indicator G z := by
    have h0 : ∀ᵐ z ∂(volume : Measure ℂ), z.im ≠ 0 := by
      rw [ae_iff]
      simpa using volume_im_eq_zero
    filter_upwards [h0] with z hz
    rcases lt_or_gt_of_ne hz with h | h
    · simp [indicator, h, not_lt.2 h.le]
    · simp [indicator, h, not_lt.2 h.le]
  have hconj : ∫ z, {w : ℂ | w.im < 0}.indicator G z = ∫ z, {w : ℂ | 0 < w.im}.indicator G z := by
    have h := (Complex.conjLIE.measurePreserving).integral_comp
      Complex.conjLIE.toHomeomorph.measurableEmbedding ({w : ℂ | w.im < 0}.indicator G)
    simp only [Complex.conjLIE_apply] at h
    rw [← h]
    congr 1
    funext z
    by_cases hz : 0 < z.im
    · have hz' : conj z ∈ {w : ℂ | w.im < 0} := by
        show (conj z).im < 0
        simp [hz]
      rw [indicator_of_mem hz', indicator_of_mem (show z ∈ {w : ℂ | 0 < w.im} from hz), heven]
    · have hz' : conj z ∉ {w : ℂ | w.im < 0} := by
        show ¬ (conj z).im < 0
        simpa using hz
      rw [indicator_of_notMem hz', indicator_of_notMem (show z ∉ {w : ℂ | 0 < w.im} from hz)]
  rw [integral_congr_ae hae, integral_add (hG.indicator hm1) (hG.indicator hm2), hconj]
  ring

/-! ### Green's identity on the half disk -/

theorem harm_step_of_locallyIntegrable {r : ℝ} {f : ℂ → ℝ} (hf : Harmonic (halfDisk r) f) (hF : LocallyIntegrableOn (oddExt f) (Metric.ball (0 : ℂ) r))
    {β : ℝ → ℝ} (hc : Continuous β) (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0)
    (hn : ∀ t, 0 ≤ β t) (hi : ∫ t, β t = 1) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Metric.ball (0 : ℂ) r) {c : ℝ}
    (hc0 : 0 < c) :
    Integrable (Rf β ψ (oddExt f) c) ∧
      ∫ z, Th β c z * (Δ ψ z * oddExt f z) = -∫ z, Rf β ψ (oddExt f) c z := by
  have hT := contDiff_Th hc hs c
  have hP : ContDiff ℝ 2 (fun z => ψ z * Th β c z) := hψ.mul hT
  have hPc : HasCompactSupport (fun z => ψ z * Th β c z) := hψc.mul_right
  have hPs : tsupport (fun z => ψ z * Th β c z) ⊆ halfDisk r := by
    have hcl : IsClosed (tsupport ψ ∩ {z : ℂ | 1 / (2 * c) ≤ z.im}) :=
      (isClosed_tsupport ψ).inter (isClosed_le continuous_const Complex.continuous_im)
    have hsub : Function.support (fun z => ψ z * Th β c z) ⊆
        tsupport ψ ∩ {z : ℂ | 1 / (2 * c) ≤ z.im} := by
      intro z hz
      refine ⟨subset_tsupport _ fun h => hz ?_, ?_⟩
      · show ψ z * Th β c z = 0
        rw [h, zero_mul]
      · by_contra hlt
        apply hz
        have h1 : z.im < 1 / (2 * c) := not_le.1 hlt
        rw [lt_div_iff₀ (by linarith)] at h1
        show ψ z * th β (c * z.im) = 0
        rw [th_zero hs (by nlinarith), mul_zero]
    refine (closure_minimal hsub hcl).trans ?_
    rintro z ⟨h1, h2⟩
    exact mem_halfDisk.2 ⟨lt_of_lt_of_le (div_pos one_pos (by linarith)) h2, hψs h1⟩
  have h0 : ∫ z, f z * Δ (fun z => ψ z * Th β c z) z = 0 :=
    LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic (isOpen_halfDisk r) hf hP hPc hPs
  have e1 : ∀ z, Δ (fun z => ψ z * Th β c z) z * oddExt f z =
      f z * Δ (fun z => ψ z * Th β c z) z := by
    intro z
    by_cases hz : z ∈ tsupport (fun z => ψ z * Th β c z)
    · rw [oddExt_of_pos (mem_halfDisk.1 (hPs hz)).1, mul_comm]
    · rw [laplacian_eq_zero_of_notMem_tsupport hz, zero_mul, mul_zero]
  have e2 : ∀ z, Rf β ψ (oddExt f) c z = Δ (fun z => ψ z * Th β c z) z * oddExt f z -
      Th β c z * (Δ ψ z * oddExt f z) := by
    intro z
    rw [laplacian_mul' hψ hT z, laplacian_Th hc hs c z]
    simp only [Rf, gradInner, fderiv_Th hc hs, Complex.one_im, Complex.I_im]
    ring
  have hI1 : Integrable (fun z => Δ (fun z => ψ z * Th β c z) z * oddExt f z) :=
    integrable_lap_mul hF hP hPc (hPs.trans (halfDisk_subset_ball r))
  have hI2 : Integrable (fun z => Th β c z * (Δ ψ z * oddExt f z)) :=
    (integrable_lap_mul hF hψ hψc hψs).bdd_mul (c := 1) hT.continuous.aestronglyMeasurable
      (Eventually.of_forall fun z => by
        have h0 : 0 ≤ Th β c z := th_nonneg hs hn (c * z.im)
        rw [Real.norm_eq_abs, abs_of_nonneg h0]
        exact th_le_one hc hs hn hi _)
  have hRe : Rf β ψ (oddExt f) c = fun z => Δ (fun z => ψ z * Th β c z) z * oddExt f z -
      Th β c z * (Δ ψ z * oddExt f z) := funext e2
  refine ⟨by rw [hRe]; exact hI1.sub hI2, ?_⟩
  rw [hRe, integral_sub hI1 hI2, integral_congr_ae (Eventually.of_forall e1), h0]
  ring

/-! ### The main term is the dyadic transverse test -/

theorem supp_bank {β : ℝ → ℝ} (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {ψ₁ : ℝ → ℝ}
    {ρ : ℝ} (h1s : ∀ x, ρ ≤ |x| → ψ₁ x = 0) {d : ℝ} (hd : 0 < d) {z : ℂ}
    (hz : ψ₁ z.re * d * β (d * z.im) ≠ 0) : ‖z‖ ≤ ρ + d⁻¹ ∧ 1 / (2 * d) ≤ z.im := by
  have hx : |z.re| < ρ := by
    by_contra h
    exact hz (by rw [h1s _ (not_lt.1 h), zero_mul, zero_mul])
  have ht : d * z.im ∈ Ioo (1 / 2 : ℝ) 1 := by
    by_contra h
    exact hz (by rw [hs _ h, mul_zero])
  have hy0 : 0 < z.im := by
    by_contra h
    have : d * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (not_lt.1 h)
    linarith [ht.1]
  have hy1 : z.im ≤ d⁻¹ := by
    rw [← one_div, le_div_iff₀ hd]
    linarith [ht.2]
  refine ⟨(Complex.norm_le_abs_re_add_abs_im z).trans ?_, ?_⟩
  · rw [abs_of_pos hy0]
    linarith
  · rw [div_le_iff₀ (by linarith)]
    linarith [ht.1]

theorem integrable_mul_test {r : ℝ} {F : ℂ → ℝ}
    (hF : LocallyIntegrableOn F (Metric.ball (0 : ℂ) r)) {g : ℂ → ℝ} (hg : Continuous g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ Metric.ball (0 : ℂ) r) :
    Integrable (fun z => F z * g z) := by
  have hK : IsCompact (tsupport g) := hc
  have h1 : IntegrableOn (fun z => g z * F z) (tsupport g) :=
    (hF.integrableOn_compact_subset hs hK).continuousOn_mul hg.continuousOn hK
  refine (h1.integrable_of_forall_notMem_eq_zero fun z hz => ?_).congr
    (Eventually.of_forall fun z => mul_comm _ _)
  rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem bank_eq_of_locallyIntegrable {r ρ : ℝ} {f : ℂ → ℝ} (hF : LocallyIntegrableOn (oddExt f) (Metric.ball (0 : ℂ) r))
    {ψ₁ : ℝ → ℝ} (h1 : smoothReal ψ₁) (h1s : ∀ x, ρ ≤ |x| → ψ₁ x = 0) {n : ℕ}
    (hn : ρ + ((2 : ℝ) ^ n)⁻¹ < r) :
    Integrable (Mf bb ψ₁ (oddExt f) (2 ^ n)) ∧
      against f (bankTest (hCap r) ψ₁ n) = ∫ z, Mf bb ψ₁ (oddExt f) (2 ^ n) z := by
  obtain ⟨hβs, hβ0, -, -⟩ := bb_spec
  have hd : (0 : ℝ) < 2 ^ n := by positivity
  have hcl : IsClosed (Metric.closedBall (0 : ℂ) (ρ + ((2 : ℝ) ^ n)⁻¹) ∩
      {z : ℂ | 1 / (2 * 2 ^ n) ≤ z.im}) :=
    Metric.isClosed_closedBall.inter (isClosed_le continuous_const Complex.continuous_im)
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (ρ + ((2 : ℝ) ^ n)⁻¹) ∩
      {z : ℂ | 1 / (2 * 2 ^ n) ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hgK : tsupport (gb bb ψ₁ (2 ^ n)) ⊆ Metric.closedBall (0 : ℂ) (ρ + ((2 : ℝ) ^ n)⁻¹) ∩
      {z : ℂ | 1 / (2 * 2 ^ n) ≤ z.im} :=
    closure_minimal (fun z hz => by
      obtain ⟨h1, h2⟩ := supp_bank hβ0 h1s hd hz
      exact ⟨mem_closedBall_zero_iff.2 h1, h2⟩) hcl
  have hKr : Metric.closedBall (0 : ℂ) (ρ + ((2 : ℝ) ^ n)⁻¹) ∩
      {z : ℂ | 1 / (2 * 2 ^ n) ≤ z.im} ⊆ halfDisk r := fun z hz =>
    mem_halfDisk.2 ⟨lt_of_lt_of_le (by positivity) hz.2,
      mem_ball_zero_iff.2 (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz.1) hn)⟩
  have hgs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gb bb ψ₁ (2 ^ n)) :=
    ((h1.comp Complex.reCLM.contDiff).mul contDiff_const).mul
      (hβs.comp (contDiff_const.mul Complex.imCLM.contDiff))
  have hgc : HasCompactSupport (gb bb ψ₁ (2 ^ n)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) hgK
  have hgU : tsupport (gb bb ψ₁ (2 ^ n)) ⊆ (hCap r : Set ℂ) := by
    show _ ⊆ interior (halfDisk r)
    rw [(isOpen_halfDisk r).interior_eq]
    exact hgK.trans hKr
  have hspec : ∀ z, (asTest (hCap r) (gb bb ψ₁ (2 ^ n)) : ℂ → ℝ) z = gb bb ψ₁ (2 ^ n) z :=
    Classical.epsilon_spec (p := fun φ : Test (hCap r) => ∀ z, φ z = gb bb ψ₁ (2 ^ n) z)
      ⟨⟨gb bb ψ₁ (2 ^ n), hgs, hgc, hgU⟩, fun z => rfl⟩
  refine ⟨integrable_mul_test hF hgs.continuous hgc
    ((hgK.trans hKr).trans (halfDisk_subset_ball r)), ?_⟩
  show ∫ z, f z * (asTest (hCap r) (gb bb ψ₁ (2 ^ n)) : ℂ → ℝ) z =
    ∫ z, oddExt f z * gb bb ψ₁ (2 ^ n) z
  congr 1
  funext z
  rw [hspec]
  by_cases hz : gb bb ψ₁ (2 ^ n) z = 0
  · rw [hz, mul_zero, mul_zero]
  · rw [oddExt_of_pos (lt_of_lt_of_le (by positivity) (supp_bank hβ0 h1s hd hz).2)]

/-! ### The remainder -/

theorem E_bound {β : ℝ → ℝ} (hs : ∀ t, t ∉ Ioo (1 / 2 : ℝ) 1 → β t = 0) {ψ : ℂ → ℝ} {M : ℝ}
    (hM : ∀ z : ℂ, |fderiv ℝ ψ z Complex.I - fderiv ℝ ψ (z.re : ℂ) Complex.I| ≤ M * |z.im| ∧
      |ψ z - z.im * fderiv ℝ ψ (z.re : ℂ) Complex.I| ≤ M * z.im ^ 2)
    (F : ℂ → ℝ) (c : ℝ) (z : ℂ) :
    |Rf β ψ F c z - Mf β (dI ψ) F c z| ≤
      |F z| * (M * |(c * z.im) ^ 2 * Gd β (c * z.im)| + 2 * (M * |c * z.im * Gp β (c * z.im)|)) := by
  obtain ⟨h1, h2⟩ := hM z
  have e : Rf β ψ F c z - Mf β (dI ψ) F c z =
      F z * ((ψ z - z.im * fderiv ℝ ψ (z.re : ℂ) Complex.I) * (c ^ 2 * Gd β (c * z.im)) +
        2 * ((fderiv ℝ ψ z Complex.I - fderiv ℝ ψ (z.re : ℂ) Complex.I) *
          (Gp β (c * z.im) * c))) := by
    simp only [Rf, Mf, gb, dI]
    rw [← two_Gp_add hs (c * z.im)]
    ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have k1 : |(ψ z - z.im * fderiv ℝ ψ (z.re : ℂ) Complex.I) * (c ^ 2 * Gd β (c * z.im))| ≤
      M * |(c * z.im) ^ 2 * Gd β (c * z.im)| := by
    rw [abs_mul, show (c * z.im) ^ 2 * Gd β (c * z.im) = z.im ^ 2 * (c ^ 2 * Gd β (c * z.im)) by
      ring, abs_mul (z.im ^ 2), abs_of_nonneg (sq_nonneg z.im), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have k2 : |(fderiv ℝ ψ z Complex.I - fderiv ℝ ψ (z.re : ℂ) Complex.I) * (Gp β (c * z.im) * c)| ≤
      M * |c * z.im * Gp β (c * z.im)| := by
    rw [abs_mul, show c * z.im * Gp β (c * z.im) = z.im * (Gp β (c * z.im) * c) by ring,
      abs_mul z.im, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (2 : ℝ), abs_two]
  linarith

/-! ### The odd case -/

/-- **The odd case of 26.6**: under the weak zero boundary condition, `oddExt f` is weakly
harmonic against smooth odd tests. -/
theorem odd_case_single_of_locallyIntegrable {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ}
    (hf : Harmonic (halfDisk r) f) (hF : LocallyIntegrableOn (oddExt f) (Metric.ball (0 : ℂ) r))
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Metric.ball (0 : ℂ) r) (hodd : ∀ z, ψ (conj z) = -ψ z)
    (hw : smoothReal (dI ψ) → HasCompactSupport (dI ψ) → tsupport (dI ψ) ⊆ Ioo (-r) r →
      Tendsto (fun n => against f (bankTest (hCap r) (dI ψ) n)) atTop (𝓝 0)) :
    ∫ z, Δ ψ z * oddExt f z = 0 := by
  obtain ⟨hβs, hβ0, hβn, hβi⟩ := bb_spec
  have hβc : Continuous bb := hβs.continuous
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hG : Integrable (fun z => Δ ψ z * oddExt f z) := integrable_lap_mul hF hψ2 hψc hψs
  have hGe : ∀ z, Δ ψ (conj z) * oddExt f (conj z) = Δ ψ z * oddExt f z := fun z => by
    have h1 := laplacian_comp_conj' hψ2 z
    have h2 : (fun y => ψ (conj y)) = -ψ := funext fun y => by simp [hodd]
    rw [h2, InnerProductSpace.laplacian_neg, Pi.neg_apply] at h1
    rw [oddExt_conj, ← h1]
    ring
  have hc_top : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  -- the cutoff tends to the indicator of the upper half plane
  have hA : Tendsto (fun n : ℕ => ∫ z, Th bb (2 ^ n) z * (Δ ψ z * oddExt f z)) atTop
      (𝓝 (∫ z, {w : ℂ | 0 < w.im}.indicator (fun z => Δ ψ z * oddExt f z) z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖Δ ψ z * oddExt f z‖)
      (fun n => ((contDiff_Th hβc hβ0 _).continuous.aestronglyMeasurable).mul
        hG.aestronglyMeasurable)
      hG.norm (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have h0 : 0 ≤ Th bb (2 ^ n) z := th_nonneg hβ0 hβn _
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact th_le_one hβc hβ0 hβn hβi _
    · by_cases hz : 0 < z.im
      · rw [indicator_of_mem (show z ∈ {w : ℂ | 0 < w.im} from hz)]
        have h := ((tendsto_th hβc hβ0 hβi).comp (hc_top.atTop_mul_const hz)).mul_const
          (Δ ψ z * oddExt f z)
        rw [one_mul] at h
        exact h
      · rw [indicator_of_notMem (show z ∉ {w : ℂ | 0 < w.im} from hz)]
        refine tendsto_const_nhds.congr fun n => ?_
        have h : (2 : ℝ) ^ n * z.im ≤ 1 / 2 := by
          have : (2 : ℝ) ^ n * z.im ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hz)
          linarith
        show 0 = th bb ((2 : ℝ) ^ n * z.im) * _
        rw [th_zero hβ0 h, zero_mul]
  -- Green's identity
  have hR : ∀ n : ℕ, Integrable (Rf bb ψ (oddExt f) (2 ^ n)) ∧
      ∫ z, Th bb (2 ^ n) z * (Δ ψ z * oddExt f z) = -∫ z, Rf bb ψ (oddExt f) (2 ^ n) z :=
    fun n => harm_step_of_locallyIntegrable hf hF hβc hβ0 hβn hβi hψ2 hψc hψs (by positivity)
  -- constants
  obtain ⟨M, hM0, hM⟩ := odd_taylor hψ2 hψc hodd
  obtain ⟨K, hK0, hK⟩ := exists_bound_mul hβc hβ0
  obtain ⟨ρ, hρr, hρ⟩ := exists_lt_subset_ball (isClosed_tsupport ψ) hψs
  obtain ⟨ρ', hρρ', hρ'r⟩ := exists_between hρr
  have hsmall : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ n)⁻¹ < ρ' - ρ := by
    have h := tendsto_inv_atTop_zero.comp hc_top
    exact h.eventually (gt_mem_nhds (by linarith))
  -- the transverse trace
  have h1 : smoothReal (dI ψ) :=
    ((contDiff_infty_iff_fderiv.1 hψ).2.comp Complex.ofRealCLM.contDiff).clm_apply contDiff_const
  have h1s : ∀ x : ℝ, ρ ≤ |x| → dI ψ x = 0 := fun x hx => by
    have hxt : (x : ℂ) ∉ tsupport ψ := fun h => by
      have := mem_ball_zero_iff.1 (hρ h)
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    show fderiv ℝ ψ (x : ℂ) Complex.I = 0
    rw [fderiv_of_notMem_tsupport ℝ hxt, ContinuousLinearMap.zero_apply]
  have h1t : tsupport (dI ψ) ⊆ Icc (-ρ) ρ := closure_minimal (fun x hx => by
      have : |x| < ρ := by
        by_contra h'
        exact hx (h1s x (not_lt.1 h'))
      exact ⟨by linarith [(abs_lt.1 this).1], by linarith [(abs_lt.1 this).2]⟩) isClosed_Icc
  have h1c : HasCompactSupport (dI ψ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) h1t
  have h1r : tsupport (dI ψ) ⊆ Ioo (-r) r :=
    h1t.trans fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the remainder tends to zero
  have hblim : ∀ z : ℂ, Tendsto (fun n : ℕ => |oddExt f z| *
      (M * |((2 : ℝ) ^ n * z.im) ^ 2 * Gd bb ((2 : ℝ) ^ n * z.im)| +
        2 * (M * |(2 : ℝ) ^ n * z.im * Gp bb ((2 : ℝ) ^ n * z.im)|))) atTop (𝓝 0) := by
    intro z
    rcases lt_or_ge 0 z.im with hy | hy
    · have hT := hc_top.atTop_mul_const hy
      have t1 := ((tendsto_sq_mul_Gd hβc hβ0).comp hT).abs
      have t2 := ((tendsto_mul_Gp hβc hβ0).comp hT).abs
      have h := ((t1.const_mul M).add ((t2.const_mul M).const_mul 2)).const_mul |oddExt f z|
      simp only [abs_zero, mul_zero, add_zero] at h
      exact h
    · refine tendsto_const_nhds.congr fun n => ?_
      have h : (2 : ℝ) ^ n * z.im ≤ 1 / 2 := by
        have : (2 : ℝ) ^ n * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hy
        linarith
      rw [Gd_zero hβ0 h, Gp_zero hβ0 h]
      simp
  have hmeas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable
      (fun z => Rf bb ψ (oddExt f) (2 ^ n) z - Mf bb (dI ψ) (oddExt f) (2 ^ n) z) := by
    filter_upwards [hsmall] with n hn
    exact ((hR n).1.sub (bank_eq_of_locallyIntegrable hF h1 h1s (n := n) (by linarith)).1).aestronglyMeasurable
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ z ∂(volume : Measure ℂ),
      ‖Rf bb ψ (oddExt f) (2 ^ n) z - Mf bb (dI ψ) (oddExt f) (2 ^ n) z‖ ≤
        (Metric.closedBall (0 : ℂ) ρ').indicator
          (fun z => (M * (K + 4 * Bm bb 1) + 2 * (M * (2 * Bm bb 1))) * |oddExt f z|) z := by
    filter_upwards [hsmall] with n hn
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) ρ'
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      refine (E_bound hβ0 hM (oddExt f) (2 ^ n) z).trans ?_
      have k1 := mul_le_mul_of_nonneg_left
        (abs_sq_mul_Gd_le hβc hβ0 hβn hK0 hK ((2 : ℝ) ^ n * z.im)) hM0
      have k2 := mul_le_mul_of_nonneg_left (abs_mul_Gp_le hβc hβ0 hβn ((2 : ℝ) ^ n * z.im)) hM0
      rw [mul_comm _ (|oddExt f z|)]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    · rw [indicator_of_notMem hz]
      have hz' : ρ' < ‖z‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        exact hz
      have hzt : z ∉ tsupport ψ := fun h => by
        have := mem_ball_zero_iff.1 (hρ h)
        linarith
      have hR0 : Rf bb ψ (oddExt f) (2 ^ n) z = 0 := by
        simp only [Rf, image_eq_zero_of_notMem_tsupport hzt, fderiv_of_notMem_tsupport ℝ hzt,
          ContinuousLinearMap.zero_apply]
        ring
      have hM0' : Mf bb (dI ψ) (oddExt f) (2 ^ n) z = 0 := by
        by_contra hne
        have hg : gb bb (dI ψ) (2 ^ n) z ≠ 0 := right_ne_zero_of_mul hne
        have := (supp_bank hβ0 h1s (by positivity) hg).1
        linarith
      simp [hR0, hM0']
  have hbint : Integrable ((Metric.closedBall (0 : ℂ) ρ').indicator
      (fun z => (M * (K + 4 * Bm bb 1) + 2 * (M * (2 * Bm bb 1))) * |oddExt f z|)) :=
    IntegrableOn.integrable_indicator
      ((Integrable.abs (hF.integrableOn_compact_subset (Metric.closedBall_subset_ball hρ'r)
        (isCompact_closedBall _ _))).const_mul _)
      Metric.isClosed_closedBall.measurableSet
  have hlim : ∀ᵐ z ∂(volume : Measure ℂ), Tendsto
      (fun n : ℕ => Rf bb ψ (oddExt f) (2 ^ n) z - Mf bb (dI ψ) (oddExt f) (2 ^ n) z) atTop
        (𝓝 0) := by
    refine Eventually.of_forall fun z => squeeze_zero_norm (fun n => ?_) (hblim z)
    rw [Real.norm_eq_abs]
    exact E_bound hβ0 hM (oddExt f) _ z
  have hE := tendsto_integral_filter_of_dominated_convergence _ hmeas hbound hbint hlim
  simp only [integral_zero] at hE
  -- the main term tends to zero by the weak boundary condition
  have hRlim : Tendsto (fun n : ℕ => ∫ z, Rf bb ψ (oddExt f) (2 ^ n) z) atTop (𝓝 0) := by
    have h := (hw h1 h1c h1r).add hE
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hsmall] with n hn
    have hb' := bank_eq_of_locallyIntegrable hF h1 h1s (n := n) (by linarith)
    rw [hb'.2, integral_sub (hR n).1 hb'.1]
    ring
  have hThG : Tendsto (fun n : ℕ => ∫ z, Th bb (2 ^ n) z * (Δ ψ z * oddExt f z)) atTop
      (𝓝 0) := by
    have h := hRlim.neg
    rw [neg_zero] at h
    exact h.congr fun n => ((hR n).2).symm
  have hL := tendsto_nhds_unique hA hThG
  rw [integral_even hG hGe, hL, mul_zero]

end IGBlueprint.Lib.N26_6
