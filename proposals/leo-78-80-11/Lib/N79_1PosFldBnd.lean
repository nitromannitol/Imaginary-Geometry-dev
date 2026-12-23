import IGBlueprint.Lib.N79_1PosFldCut

/-!
# `FieldStep`: comparison in one band

`exists_cut`: the cutoff of a harmonic function of finite cost. `band_shift`: the zero boundary field of the wide band, read in the window,
against the same field plus a harmonic function of cost at most `q`: a square bound with a constant which depends on `q`, the slope and the width.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1Pos.Fld

open IGBlueprint IGBlueprint.Lib.N79_1Pos QuantumZipper

/-- The middle line, measured in units of the modulus. -/
def off (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (z : ℂ) : ℝ := (z.im - (mark I j + m j * z.re)) / I.modulus

theorem off_deriv (I : AnnularCut) (m : Bool → ℝ) (j : Bool) (z : ℂ) :
    HasFDerivAt (off I m j) (I.modulus⁻¹ • (Complex.imCLM - m j • Complex.reCLM)) z := by
  have h1 : HasFDerivAt (fun z : ℂ => z.im - (mark I j + m j * z.re)) (Complex.imCLM - m j • Complex.reCLM) z :=
    Complex.imCLM.hasFDerivAt.sub ((Complex.reCLM.hasFDerivAt.const_mul (m j)).const_add _)
  have h2 := h1.const_mul I.modulus⁻¹
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  show _ / _ = _ * _
  rw [div_eq_inv_mul]

theorem off_smooth (I : AnnularCut) (m : Bool → ℝ) (j : Bool) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (off I m j) :=
  (Complex.imCLM.contDiff.sub (contDiff_const.add (contDiff_const.mul Complex.reCLM.contDiff))).div_const _

theorem off_norm (I : AnnularCut) (hs : 0 < I.modulus) (m : Bool → ℝ) (j : Bool) (z : ℂ) :
    ‖fderiv ℝ (off I m j) z‖ * I.modulus ≤ 1 + |m j| := by
  rw [(off_deriv I m j z).fderiv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, mul_comm, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  refine (norm_sub_le _ _).trans (add_le_add norm_imCLM_le ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) norm_reCLM_le

/-- **The cutoff.** -/
theorem exists_cut (m : Bool → ℝ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : AnnularCut), 0 < I.modulus → ∀ (j : Bool) (k : ℂ → ℝ),
    Harmonic (band I m j (7 / 4 * η)) k → ∀ q : ℝ, 0 ≤ q → cost I m η j k ≤ ENNReal.ofReal q → ∀ N : ℝ, 0 < N →
      ∃ f ∈ zeroSpace (band I m j (7 / 4 * η)),
        (∀ z ∈ band I m j (3 / 2 * η), I.modulus ≤ N * z.re → I.modulus ≤ N * (I.modulus - z.re) → f z = k z) ∧
        (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 ≤ C * q := by
  obtain ⟨Cs, hCs0, hCs⟩ := N31_1Fin.exists_step_bound
  set A := |m false| + |m true| with hA
  have hmA : ∀ j, |m j| ≤ A := fun j => by
    cases j
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  have hA0 : 0 ≤ A := by positivity
  set w₂ := 13 / 8 * η with hw₂
  set D := w₂ ^ 2 - (3 / 2 * η) ^ 2 with hD
  have hD0 : 0 < D := by rw [hD, hw₂]; nlinarith [pow_pos hη 2]
  set B := Cs * 2 + Cs * 2 + Cs * (2 * w₂ * (1 + A) / D) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨(2 * π)⁻¹ * B ^ 2, by positivity, ?_⟩
  intro I hs j k hk q hq hQ N hN
  set s := I.modulus with hsdef
  set a : ℂ → ℝ := fun z => 2 * N / s * z.re - 1 with ha
  set b : ℂ → ℝ := fun z => 2 * N / s * (s - z.re) - 1 with hb
  set c : ℂ → ℝ := fun z => (w₂ ^ 2 - off I m j z ^ 2) / D with hc
  have hr : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.re := Complex.reCLM.contDiff
  have as : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) a := (contDiff_const.mul hr).sub contDiff_const
  have bs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b := (contDiff_const.mul (contDiff_const.sub hr)).sub contDiff_const
  have cs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c := (contDiff_const.sub ((off_smooth I m j).pow 2)).div_const _
  set S := Real.smoothTransition with hS
  have Ss : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) S := Real.smoothTransition.contDiff
  have S1 : ∀ t, |S t| ≤ 1 := fun t => by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  set χ : ℂ → ℝ := fun z => S (a z) * S (b z) * S (c z) with hχ
  have χs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := ((Ss.comp as).mul (Ss.comp bs)).mul (Ss.comp cs)
  have hoff : ∀ z, |off I m j z| = |z.im - (mark I j + m j * z.re)| / s := fun z => by
    rw [off, abs_div, abs_of_pos hs]
  -- the support
  set K : Set ℂ := {z | s / (2 * N) ≤ z.re} ∩ {z | s / (2 * N) ≤ s - z.re} ∩ {z | |off I m j z| ≤ w₂} with hK
  have hKc : IsClosed K := ((isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le continuous_const (continuous_const.sub Complex.continuous_re))).inter
    (isClosed_le (off_smooth I m j).continuous.abs continuous_const)
  have hw₂0 : 0 < w₂ := by positivity
  have hχK : tsupport χ ⊆ K := by
    refine closure_minimal (fun z hz => ?_) hKc
    have hz' : S (a z) * S (b z) * S (c z) ≠ 0 := hz
    have h1 : 0 < a z := by
      by_contra h; exact hz' (by rw [hS, Real.smoothTransition.zero_of_nonpos (not_lt.1 h), zero_mul, zero_mul])
    have h2 : 0 < b z := by
      by_contra h; exact hz' (by rw [hS, Real.smoothTransition.zero_of_nonpos (not_lt.1 h), mul_zero, zero_mul])
    have h3 : 0 < c z := by
      by_contra h; exact hz' (by rw [hS, Real.smoothTransition.zero_of_nonpos (not_lt.1 h), mul_zero])
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show s / (2 * N) ≤ z.re
      rw [div_le_iff₀ (by positivity)]
      have h1' : 0 < 2 * N / s * z.re - 1 := h1
      have := mul_pos h1' hs
      have e : (2 * N / s * z.re - 1) * s = 2 * N * z.re - s := by field_simp
      rw [e] at this; nlinarith
    · show s / (2 * N) ≤ s - z.re
      rw [div_le_iff₀ (by positivity)]
      have h2' : 0 < 2 * N / s * (s - z.re) - 1 := h2
      have := mul_pos h2' hs
      have e : (2 * N / s * (s - z.re) - 1) * s = 2 * N * (s - z.re) - s := by field_simp
      rw [e] at this; nlinarith
    · have h3' : 0 < w₂ ^ 2 - off I m j z ^ 2 := by
        have := mul_pos h3 hD0
        rwa [hc, div_mul_cancel₀ _ hD0.ne'] at this
      exact abs_le_of_sq_le_sq (by linarith) hw₂0.le
  have hKb : K ⊆ band I m j (7 / 4 * η) := by
    rintro z ⟨⟨h1, h2⟩, h3⟩
    have h0 : 0 < s / (2 * N) := by positivity
    refine ⟨⟨h0.trans_le h1, by have : s / (2 * N) ≤ s - z.re := h2; show z.re < s; linarith⟩, ?_⟩
    have h3' : |off I m j z| ≤ w₂ := h3
    rw [hoff, div_le_iff₀ hs] at h3'
    show |z.im - (mark I j + m j * z.re)| < 7 / 4 * η * s
    refine h3'.trans_lt ?_
    rw [hw₂]
    have : 0 < η * s := by positivity
    linarith
  have χz : χ ∈ zeroSpace (band I m j (7 / 4 * η)) :=
    ⟨χs, HasCompactSupport.of_support_subset_isCompact ((Metric.isCompact_of_isClosed_isBounded hKc (band_bounded.subset hKb)))
      (subset_closure.trans hχK), hχK.trans hKb⟩
  obtain ⟨hf, hfi, hfe⟩ := N31_1Fin.energy_mul (isOpen_band I m j _) hk χz
  refine ⟨_, hf, fun z hz h1 h2 => ?_, ?_⟩
  · have e1 : S (a z) = 1 := Real.smoothTransition.one_of_one_le (by
      show 1 ≤ 2 * N / s * z.re - 1
      have : 1 ≤ N / s * z.re := by rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
      have e : 2 * N / s * z.re = 2 * (N / s * z.re) := by ring
      linarith)
    have e2 : S (b z) = 1 := Real.smoothTransition.one_of_one_le (by
      show 1 ≤ 2 * N / s * (s - z.re) - 1
      have : 1 ≤ N / s * (s - z.re) := by rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
      have e : 2 * N / s * (s - z.re) = 2 * (N / s * (s - z.re)) := by ring
      linarith)
    have e3 : S (c z) = 1 := Real.smoothTransition.one_of_one_le (by
      show 1 ≤ (w₂ ^ 2 - off I m j z ^ 2) / D
      have h3 : |off I m j z| ≤ 3 / 2 * η := by rw [hoff, div_le_iff₀ hs]; exact (show _ < _ from hz.2).le
      have h4 : off I m j z ^ 2 ≤ (3 / 2 * η) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [le_div_iff₀ hD0, hD]; linarith)
    show S (a z) * S (b z) * S (c z) * k z = k z
    rw [e1, e2, e3]; ring
  · rw [hfe, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hgrad : ∀ z ∈ band I m j (7 / 4 * η), ‖fderiv ℝ χ z‖ ≤ B / edge s z := by
      intro z hz
      have hy : 0 < edge s z := edge_pos hz
      have hys : edge s z ≤ s := edge_le hz
      rw [le_div_iff₀ hy]
      have da := as.differentiable (by simp) z
      have db := bs.differentiable (by simp) z
      have dc := cs.differentiable (by simp) z
      have dS : ∀ {g : ℂ → ℝ}, DifferentiableAt ℝ g z → DifferentiableAt ℝ (fun w => S (g w)) z := fun h =>
        (Ss.differentiable (by simp) _).comp z h
      have hN2 : (0 : ℝ) < 2 * N / s := by positivity
      have na : ‖fderiv ℝ a z‖ ≤ 2 * N / s := by
        have : HasFDerivAt a ((2 * N / s) • Complex.reCLM) z := (Complex.reCLM.hasFDerivAt.const_mul _).sub_const _
        rw [this.fderiv, norm_smul, Real.norm_of_nonneg hN2.le]
        exact mul_le_of_le_one_right hN2.le norm_reCLM_le
      have nb : ‖fderiv ℝ b z‖ ≤ 2 * N / s := by
        have : HasFDerivAt b ((2 * N / s) • (-Complex.reCLM)) z := ((Complex.reCLM.hasFDerivAt.const_sub s).const_mul _).sub_const _
        rw [this.fderiv, norm_smul, Real.norm_of_nonneg hN2.le, norm_neg]
        exact mul_le_of_le_one_right hN2.le norm_reCLM_le
      have n1 := step_bound (B := 2) hCs da hy.le zero_le_two fun _ h => by
        have h' : 2 * N / s * z.re - 1 ≤ 1 := h
        calc ‖fderiv ℝ a z‖ * edge s z ≤ 2 * N / s * z.re := mul_le_mul na (min_le_left _ _) hy.le hN2.le
          _ ≤ 2 := by linarith
      have n2 := step_bound (B := 2) hCs db hy.le zero_le_two fun _ h => by
        have h' : 2 * N / s * (s - z.re) - 1 ≤ 1 := h
        calc ‖fderiv ℝ b z‖ * edge s z ≤ 2 * N / s * (s - z.re) := mul_le_mul nb (min_le_right _ _) hy.le hN2.le
          _ ≤ 2 := by linarith
      have n3 := step_bound (B := 2 * w₂ * (1 + A) / D) hCs dc hy.le (by positivity) fun h _ => by
        have hu : |off I m j z| ≤ w₂ := by
          have h3' : 0 ≤ w₂ ^ 2 - off I m j z ^ 2 := by
            have := mul_nonneg h hD0.le
            rwa [hc, div_mul_cancel₀ _ hD0.ne'] at this
          exact abs_le_of_sq_le_sq (by linarith) hw₂0.le
        have hd : HasFDerivAt c (D⁻¹ • (-((2 * off I m j z) • fderiv ℝ (off I m j) z))) z := by
          have h1 : HasFDerivAt (off I m j) (fderiv ℝ (off I m j) z) z := (off_deriv I m j z).differentiableAt.hasFDerivAt
          have h2 := ((h1.pow 2).const_sub (w₂ ^ 2)).const_mul D⁻¹
          refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)).congr_fderiv ?_
          · show _ / D = D⁻¹ * _
            rw [div_eq_inv_mul]
          · simp
        rw [hd.fderiv, norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_mul, abs_two]
        have h5 : ‖fderiv ℝ (off I m j) z‖ * edge s z ≤ 1 + A :=
          (mul_le_mul_of_nonneg_left hys (norm_nonneg _)).trans ((off_norm I hs m j z).trans (by linarith [hmA j]))
        calc D⁻¹ * (2 * |off I m j z| * ‖fderiv ℝ (off I m j) z‖) * edge s z
            = D⁻¹ * (2 * |off I m j z|) * (‖fderiv ℝ (off I m j) z‖ * edge s z) := by ring
          _ ≤ D⁻¹ * (2 * w₂) * (1 + A) := by gcongr
          _ = 2 * w₂ * (1 + A) / D := by ring
      have h := norm_fderiv_three (dS da) (dS db) (dS dc) (S1 _) (S1 _) (S1 _)
      calc ‖fderiv ℝ χ z‖ * edge s z ≤ _ * edge s z := mul_le_mul_of_nonneg_right h hy.le
        _ ≤ B := by rw [add_mul, add_mul]; exact add_le_add (add_le_add n1 n2) n3
    have hp : ∀ z, 0 ≤ k z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 := fun z => by positivity
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) hfi.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ z, ENNReal.ofReal (k z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2)
        = ∫⁻ z in band I m j (7 / 4 * η), ENNReal.ofReal (k z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2) := by
          rw [setLIntegral_eq_of_support_subset]
          intro z hz
          by_contra h
          refine hz ?_
          have : fderiv ℝ χ z = 0 := image_eq_zero_of_notMem_tsupport
            fun h' => h (hKb (hχK (tsupport_fderiv_subset ℝ h')))
          simp [this]
      _ ≤ ∫⁻ z in band I m j (7 / 4 * η), ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (k z ^ 2 / edge s z ^ 2) := by
          refine setLIntegral_mono' (isOpen_band I m j _).measurableSet fun z hz => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc k z ^ 2 * ‖fderiv ℝ χ z‖ ^ 2 ≤ k z ^ 2 * (B / edge s z) ^ 2 := by gcongr; exact hgrad z hz
            _ = B ^ 2 * (k z ^ 2 / edge s z ^ 2) := by rw [div_pow]; ring
      _ = ENNReal.ofReal (B ^ 2) * cost I m η j k := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal q := by gcongr
      _ = ENNReal.ofReal (B ^ 2 * q) := (ENNReal.ofReal_mul (by positivity)).symm

end IGBlueprint.Lib.N79_1Pos.Fld
