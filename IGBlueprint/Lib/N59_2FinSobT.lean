import IGBlueprint.Lib.N59_2FinComp

/-!
# Node 59.2: the transported tests are bounded in `H³`

`transport_sobolev`: the `H³` norm of a flat transport is bounded by the `H³` norm of the test,
uniformly in the flattening `t ∈ (0, 1]`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real ContDiff

namespace IGBlueprint.Lib.N59_2Fin

open InteractingSLE.Sobolev (sobolevSq)

variable {Ψ : ℂ → ℂ} {p r : ℝ}

theorem sq_sq {t : ℝ} (ht : t ≠ 0) (z : ℂ) : sq t⁻¹ (sq t z) = z := by
  apply Complex.ext
  · simp
  · simp [ht]

theorem sq_sq' {t : ℝ} (ht : t ≠ 0) (z : ℂ) : sq t (sq t⁻¹ z) = z := by
  apply Complex.ext
  · simp
  · simp [ht]

theorem sq_injective {t : ℝ} (ht : t ≠ 0) : Function.Injective (sq t) :=
  Function.LeftInverse.injective (sq_sq ht)

theorem injOn_thS (hi : InjOn Ψ (ball (p : ℂ) r)) {t : ℝ} (ht : t ≠ 0) :
    InjOn (thS t Ψ) (flatDom t p r) := fun _ hz _ hw h =>
  sq_injective ht (hi hz hw (sq_injective (inv_ne_zero ht) h))

theorem det_two (a b c d : ℝ) :
    (Complex.ofRealCLM.comp (a • Complex.reCLM + b • Complex.imCLM) +
      (Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
        (c • Complex.reCLM + d • Complex.imCLM)).det = a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

theorem hasFDerivAt_thS (h : RH Ψ p r) {t : ℝ} (ht : t ≠ 0) {z : ℂ}
    (hw : sq t z ∈ ball (p : ℂ) r) : ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (thS t Ψ) L z ∧
      L.det = thJ t Ψ z := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 := ((h.contDiffAt_U hw).differentiableAt hn).hasFDerivAt
  have h2 := ((h.contDiffAt_V hw).differentiableAt hn).hasFDerivAt
  rw [h.fderiv_U ht hw] at h1
  rw [h.fderiv_V ht hw] at h2
  have h3 : HasFDerivAt (thS t Ψ) (Complex.ofRealCLM.comp (thU t (deriv Ψ) z • Complex.reCLM +
      (-(t ^ 2) * thV t (deriv Ψ) z) • Complex.imCLM) +
      (Complex.I • Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp
        (thV t (deriv Ψ) z • Complex.reCLM + thU t (deriv Ψ) z • Complex.imCLM)) z := by
    rw [thS_eq]
    exact (Complex.ofRealCLM.hasFDerivAt.comp z h1).add
      ((ContinuousLinearMap.hasFDerivAt _).comp z h2)
  refine ⟨_, h3, ?_⟩
  rw [det_two, thJ_eq ht]
  ring

theorem D3_congr {F G : ℂ → ℝ} {z : ℂ} (h : F =ᶠ[𝓝 z] G) : D3 F z = D3 G z :=
  Finset.sum_congr rfl fun i _ => by rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]

theorem D3_eq_zero {F : ℂ → ℝ} {z : ℂ} (h : z ∉ tsupport F) : D3 F z = 0 := by
  have h1 : F =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 h
  rw [D3_congr h1]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : iteratedFDeriv ℝ i (fun _ : ℂ => (0 : ℝ)) = 0 := iteratedFDeriv_zero_fun
  rw [this]
  simp

/-- **`H³` bound of the flat transport.** -/
theorem transport_sobolev (h : RH Ψ p r) (hi : InjOn Ψ (ball (p : ℂ) r)) {r' : ℝ} (hr' : r' < r)
    (R : ℝ) : ∃ C : NNReal, ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ →
      HasCompactSupport φ → ∀ F : ℂ → ℝ, ContDiff ℝ ∞ F → ∀ K : Set ℂ, IsCompact K →
      (∀ z ∈ K, |z.im| ≤ R ∧ sq t z ∈ closedBall (p : ℂ) r') → tsupport F ⊆ K →
      EqOn F (thT t Ψ φ) (flatDom t p r) → sobolevSq 3 F ≤ C * sobolevSq 3 φ := by
  obtain ⟨C, hC0, hC⟩ := transport_pointwise h hr' R
  obtain ⟨B, hB⟩ := lintegral_le
  have hsub : closedBall (p : ℂ) r' ⊆ ball (p : ℂ) r := closedBall_subset_ball hr'
  obtain ⟨c, hc0, hc⟩ := (isCompact_closedBall (p : ℂ) r').exists_forall_le'
    (f := fun w => ‖deriv Ψ w‖ ^ 2) (((h.deriv.diff.continuousOn.mono hsub).norm).pow 2) (a := 0)
    fun w hw => by
      have := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball h.diff hi (hsub hw)
      positivity
  refine ⟨27 * ((C ^ 2 / c).toNNReal * B), fun t h0 h1 φ hφ hφc F hF K hK hKs hFK hFT => ?_⟩
  have hKO : K ⊆ flatDom t p r := fun z hz => hsub (hKs z hz).2
  have hFc : HasCompactSupport F := hK.of_isClosed_subset (isClosed_tsupport F) hFK
  have hpt : ∀ z ∈ K, ENNReal.ofReal (D3 F z ^ 2) ≤ ENNReal.ofReal (C ^ 2 / c) *
      (ENNReal.ofReal |thJ t Ψ z| * ENNReal.ofReal (D3 φ (thS t Ψ z) ^ 2)) := by
    intro z hz
    have e1 : D3 F z = D3 (thT t Ψ φ) z :=
      D3_congr (hFT.eventuallyEq_of_mem ((isOpen_flatDom t p r).mem_nhds (hKO hz)))
    have e2 := hC t h0 h1 φ hφ z (hKs z hz).1 (hKs z hz).2
    have e3 : c ≤ thJ t Ψ z := hc _ (hKs z hz).2
    have e4 : 0 ≤ thJ t Ψ z := hc0.le.trans e3
    rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity), e1,
      abs_of_nonneg e4]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (D3_nonneg _ _) e2 2).trans ?_)
    rw [mul_pow]
    have e5 : (C ^ 2 / c) * (thJ t Ψ z * D3 φ (thS t Ψ z) ^ 2) =
        C ^ 2 * D3 φ (thS t Ψ z) ^ 2 * (thJ t Ψ z / c) := by field_simp
    rw [e5]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hc0).2 e3)
  choose! L hL hLd using fun z (hz : z ∈ K) => hasFDerivAt_thS h h0.ne' (hKO hz)
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK.measurableSet
    (fun z hz => (hL z hz).hasFDerivWithinAt) ((injOn_thS hi h0.ne').mono hKO)
    fun w => ENNReal.ofReal (D3 φ w ^ 2)
  have hint : ∫⁻ z, ENNReal.ofReal (D3 F z ^ 2) ≤
      ENNReal.ofReal (C ^ 2 / c) * ∫⁻ w, ENNReal.ofReal (D3 φ w ^ 2) := by
    calc ∫⁻ z, ENNReal.ofReal (D3 F z ^ 2) = ∫⁻ z in K, ENNReal.ofReal (D3 F z ^ 2) := by
          rw [setLIntegral_eq_of_support_subset]
          intro z hz
          by_contra hzK
          exact hz (by simp [D3_eq_zero fun hh => hzK (hFK hh)])
      _ ≤ ∫⁻ z in K, ENNReal.ofReal (C ^ 2 / c) *
          (ENNReal.ofReal |thJ t Ψ z| * ENNReal.ofReal (D3 φ (thS t Ψ z) ^ 2)) :=
          setLIntegral_mono' hK.measurableSet hpt
      _ = ENNReal.ofReal (C ^ 2 / c) * ∫⁻ z in K,
          ENNReal.ofReal |thJ t Ψ z| * ENNReal.ofReal (D3 φ (thS t Ψ z) ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (C ^ 2 / c) * ∫⁻ w in thS t Ψ '' K, ENNReal.ofReal (D3 φ w ^ 2) := by
          rw [hcov]
          congr 1
          exact setLIntegral_congr_fun hK.measurableSet fun z hz => by simp only [hLd z hz]
      _ ≤ _ := by gcongr; exact Measure.restrict_le_self
  calc sobolevSq 3 F ≤ 27 * ∫⁻ x, ENNReal.ofReal (D3 F x ^ 2) := sobolevSq_le hF hFc
    _ ≤ 27 * (ENNReal.ofReal (C ^ 2 / c) * (B * sobolevSq 3 φ)) := by
        gcongr
        exact hint.trans (by gcongr; exact hB φ hφ hφc)
    _ = _ := by
        rw [ENNReal.ofReal]
        push_cast
        ring

end IGBlueprint.Lib.N59_2Fin
