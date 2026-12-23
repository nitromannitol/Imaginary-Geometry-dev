import IGBlueprint.DiskWindow
import LQGMetric.Field.HarmLocA
import QuantumZipper.Proofs.GFF.K3.GreenLower4Trunc

/-!
# Node 31.1, piece N2: the energy of a cut-off harmonic function near a bank

`Qe k` is the integral of `k² / (Im v)²` over the half disc of radius `4`. A harmonic `k` with finite `Qe k` can be cut
off near the real line and at radius `3`; by the identity `∫ |∇(η k)|² = ∫ k² |∇η|²` the energies of the cut-off
functions are at most a constant times `Qe k`, whatever the height of the cut (`exists_cut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Laplacian InnerProductSpace
open scoped ENNReal Real

namespace IGBlueprint.Lib.N31_1Fin

open IGBlueprint QuantumZipper QuantumZipper.K3

/-- The weighted square integral on the half disc of radius `4`. -/
def Qe (k : ℂ → ℝ) : ℝ≥0∞ := ∫⁻ z in halfDisk 4, ENNReal.ofReal (k z ^ 2 / z.im ^ 2)

theorem isOpen_hd (r : ℝ) : IsOpen (halfDisk r) := QuantumZipper.isOpen_H.inter isOpen_ball

theorem mem_hd {r : ℝ} {z : ℂ} : z ∈ halfDisk r ↔ 0 < z.im ∧ ‖z‖ < r := by
  unfold halfDisk
  rw [mem_inter_iff, mem_ball_zero_iff]
  rfl

/-- The energy of `η k` for harmonic `k`. -/
theorem energy_mul {U : Set ℂ} (hU : IsOpen U) {k η : ℂ → ℝ} (hk : Harmonic U k)
    (hη : η ∈ zeroSpace U) :
    (fun z => η z * k z) ∈ zeroSpace U ∧
      Integrable (fun z => k z ^ 2 * ‖fderiv ℝ η z‖ ^ 2) ∧
      ∫ z, ‖fderiv ℝ (fun z => η z * k z) z‖ ^ 2 = ∫ z, k z ^ 2 * ‖fderiv ℝ η z‖ ^ 2 := by
  obtain ⟨hηs, hηc, hηU⟩ := hη
  obtain ⟨χ, hχd, -, hχc, hχU, hχ1⟩ := FrozenMart.exists_cutoff_of_isCompact hηc hU hηU
  set u : ℂ → ℝ := fun x => χ x * k x with hu_def
  have hkc : ∀ x ∈ U, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) k x := fun x hx =>
    (HarmonicAt.analyticAt (hk x hx)).contDiffAt
  have hu : ContDiff ℝ 2 u := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact (hχd.contDiffAt.of_le (by norm_num)).mul (hk x hx).1
    · have hx' : x ∉ tsupport χ := fun h' => hx (hχU h')
      have h0 : u =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
        simp [hu_def, hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have huk : ∀ x ∈ tsupport η, u x = k x := fun x hx => by
    have h1 : χ x = 1 := (hχ1 x hx).eq_of_nhds
    rw [hu_def]; simp only [h1, one_mul]
  have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => η z * k z := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x ∈ U
    · exact hηs.contDiffAt.mul (hkc x hx)
    · have hx' : x ∉ tsupport η := fun h' => hx (hηU h')
      have h0 : (fun z => η z * k z) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx'] with y hy
        simp [hy]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have e1 : (fun z => η z * k z) = fun z => η z * u z := by
    funext z
    by_cases hz : z ∈ tsupport η
    · rw [huk z hz]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
  have e2 : (fun z => k z ^ 2 * ‖fderiv ℝ η z‖ ^ 2) = fun z => u z ^ 2 * ‖fderiv ℝ η z‖ ^ 2 := by
    funext z
    by_cases hz : z ∈ tsupport η
    · rw [huk z hz]
    · have : fderiv ℝ η z = 0 := image_eq_zero_of_notMem_tsupport
        fun h => hz (tsupport_fderiv_subset ℝ h)
      rw [this]; simp
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hη1 : ContDiff ℝ 1 η := hηs.of_le (by simp)
  have hud := hu1.differentiable one_ne_zero
  have hηd := hη1.differentiable one_ne_zero
  set ψ : ℂ → ℝ := fun z => η z * (η z * u z) with hψ
  have hη2 : ContDiff ℝ 2 η := hηs.of_le (by simp)
  have hψs : ContDiff ℝ 2 ψ := hη2.mul (hη2.mul hu)
  have hψc : HasCompactSupport ψ := hηc.mul_right
  have hψη : tsupport ψ ⊆ tsupport η := closure_mono (Function.support_mul_subset_left _ _)
  have i1 : Integrable (gradInner u ψ) := integrable_gradInner_K3 hu1 (hψs.of_le (by norm_num)) hψc
  have z1 : ∫ z, gradInner u ψ z = 0 := by
    rw [integral_gradInner_eq_neg_integral_mul_laplacian hu1 hψs hψc, neg_eq_zero]
    refine Eq.trans ?_ (LQGMetric.HarmLoc.integral_mul_laplacian_of_harmonic hU hk
      hψs hψc (hψη.trans hηU))
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport ψ
    · show u z * _ = k z * _
      rw [huk z (hψη hz)]
    · simp only [laplacian_eq_zero_of_notMem_tsupport hz, mul_zero]
  have i2 : Integrable fun z => u z ^ 2 * ‖fderiv ℝ η z‖ ^ 2 := by
    have hc : Continuous fun z => u z ^ 2 * ‖fderiv ℝ η z‖ ^ 2 :=
      (hu.continuous.pow 2).mul ((hη1.continuous_fderiv one_ne_zero).norm.pow 2)
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hηc fun z hz => ?_)
    have : fderiv ℝ η z = 0 := image_eq_zero_of_notMem_tsupport
      fun h => hz (tsupport_fderiv_subset ℝ h)
    rw [this, norm_zero]; ring
  refine ⟨?_, by rw [e2]; exact i2, ?_⟩
  · refine ⟨hF, hηc.mul_right, (closure_mono (Function.support_mul_subset_left _ _)).trans hηU⟩
  · rw [e1, e2, ← add_zero (∫ z, u z ^ 2 * ‖fderiv ℝ η z‖ ^ 2), ← z1, ← integral_add i2 i1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have d1 : fderiv ℝ (fun z => η z * u z) z = η z • fderiv ℝ u z + u z • fderiv ℝ η z :=
      fderiv_fun_mul (hηd z) (hud z)
    have d2 : fderiv ℝ ψ z = η z • (η z • fderiv ℝ u z + u z • fderiv ℝ η z) +
        (η z * u z) • fderiv ℝ η z := by
      rw [hψ, fderiv_fun_mul (hηd z) ((hηd z).fun_mul (hud z)), d1]
    have h1 := norm_fderiv_sq_eq_gradInner (fun z => η z * u z) z
    have h2 := norm_fderiv_sq_eq_gradInner η z
    simp only [gradInner, d1, d2, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2]
    ring

/-! ### The cut-off functions -/

/-- A bound for the derivative of the smooth step. -/
theorem exists_step_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖deriv Real.smoothTransition t‖ ≤ C ∧
    (t < 0 ∨ 1 < t → deriv Real.smoothTransition t = 0) := by
  have hz : ∀ t : ℝ, t < 0 ∨ 1 < t → deriv Real.smoothTransition t = 0 := by
    rintro t (h | h)
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [this.deriv_eq]; simp
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [this.deriv_eq]; simp
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, (norm_nonneg _).trans (hC 0 (by simp)), fun t => ⟨?_, hz t⟩⟩
  by_cases h : t ∈ Icc (0 : ℝ) 1
  · exact hC t h
  · rw [hz t (by
      rw [mem_Icc, not_and_or, not_le, not_le] at h; exact h), norm_zero]
    exact (norm_nonneg _).trans (hC 0 (by simp))

/-- **Cut-off near a bank.** -/
theorem exists_cut : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℂ → ℝ, Harmonic (halfDisk 4) k → ∀ q : ℝ, 0 ≤ q →
    Qe k ≤ ENNReal.ofReal q → ∀ n : ℕ, 0 < n → ∃ f ∈ zeroSpace (halfDisk 4),
      (∀ z ∈ halfDisk 2, 1 / (n : ℝ) ≤ z.im → f z = k z) ∧
      (2 * π)⁻¹ * ∫ z, ‖fderiv ℝ f z‖ ^ 2 ≤ C * q := by
  obtain ⟨Cs, hCs0, hCs⟩ := exists_step_bound
  let χ : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ : ℂ → ℝ) := χ.contDiff
  obtain ⟨Cχ, hCχ⟩ := (hχs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  refine ⟨(2 * π)⁻¹ * (4 * Cχ + 2 * Cs) ^ 2, by positivity, ?_⟩
  intro k hk q hq hQ n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s : ℂ → ℝ := fun z => 2 * n * z.im - 1 with hs
  set θ : ℂ → ℝ := fun z => Real.smoothTransition (s z) with hθ
  have hsd : ∀ z, HasFDerivAt s ((2 * n : ℝ) • Complex.imCLM) z := fun z =>
    (Complex.imCLM.hasFDerivAt.const_mul (2 * n : ℝ)).sub_const 1
  have hss : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s :=
    (contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const
  have hθs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ := Real.smoothTransition.contDiff.comp hss
  have hθd : ∀ z, HasFDerivAt θ (deriv Real.smoothTransition (s z) • ((2 * n : ℝ) • Complex.imCLM)) z :=
    fun z => (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (s z)).hasDerivAt).comp_hasFDerivAt z (hsd z)
  set η : ℂ → ℝ := fun z => χ z * θ z with hη
  have hη0 : tsupport η ⊆ closedBall 0 3 ∩ {z : ℂ | 1 / (2 * n : ℝ) ≤ z.im} := by
    refine closure_minimal ?_ (isClosed_closedBall.inter
      (isClosed_le continuous_const Complex.continuous_im))
    intro z hz
    constructor
    · by_contra h
      rw [mem_closedBall, not_le] at h
      exact hz (by simp [hη, χ.zero_of_le_dist h.le])
    · by_contra h
      have h1 : z.im < 1 / (2 * n : ℝ) := not_le.1 h
      rw [lt_div_iff₀ (by positivity)] at h1
      refine hz ?_
      show χ z * Real.smoothTransition (2 * n * z.im - 1) = 0
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hηU : tsupport η ⊆ halfDisk 4 := fun z hz => by
    obtain ⟨h1, h2⟩ := hη0 hz
    rw [mem_closedBall_zero_iff] at h1
    exact mem_hd.2 ⟨lt_of_lt_of_le (by positivity) h2, by linarith⟩
  have hηz : η ∈ zeroSpace (halfDisk 4) := ⟨hχs.mul hθs, χ.hasCompactSupport.mul_right, hηU⟩
  obtain ⟨hf, hfi, hfe⟩ := energy_mul (isOpen_hd 4) hk hηz
  refine ⟨_, hf, fun z hz hzn => ?_, ?_⟩
  · have h1 : χ z = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; exact (mem_hd.1 hz).2.le)
    have h2 : θ z = 1 := Real.smoothTransition.one_of_one_le (by
      rw [div_le_iff₀ hn'] at hzn
      show 1 ≤ 2 * n * z.im - 1
      nlinarith)
    simp [hη, h1, h2]
  · rw [hfe, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set B := 4 * Cχ + 2 * Cs with hB
    have hB0 : 0 ≤ B := by positivity
    have hgrad : ∀ z ∈ halfDisk 4, ‖fderiv ℝ η z‖ ≤ B / z.im := by
      intro z hz
      obtain ⟨hy, hzn⟩ := mem_hd.1 hz
      have hy4 : z.im ≤ 4 := (Complex.im_le_norm z).trans hzn.le
      rw [le_div_iff₀ hy]
      have d1 : fderiv ℝ η z = χ z • fderiv ℝ θ z + θ z • fderiv ℝ (χ : ℂ → ℝ) z :=
        fderiv_fun_mul (hχs.differentiable (by simp) z) (hθs.differentiable (by simp) z)
      have n1 : ‖fderiv ℝ θ z‖ * z.im ≤ 2 * Cs := by
        rw [(hθd z).fderiv]
        by_cases h : s z < 0 ∨ 1 < s z
        · rw [(hCs _).2 h, zero_smul, norm_zero, zero_mul]; positivity
        · rw [not_or, not_lt, not_lt] at h
          have h2 : 2 * n * z.im - 1 ≤ 1 := h.2
          have h3 : ‖Complex.imCLM‖ ≤ 1 :=
            ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
              rw [one_mul]; exact Complex.abs_im_le_norm w
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)]
          calc ‖deriv Real.smoothTransition (s z)‖ * (2 * n * ‖Complex.imCLM‖) * z.im
              ≤ Cs * (2 * n * 1) * z.im := by gcongr; exact (hCs _).1
            _ = Cs * (2 * n * z.im) := by ring
            _ ≤ Cs * 2 := by gcongr; linarith
            _ = 2 * Cs := by ring
      have n2 : |χ z| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
      have n3 : |θ z| ≤ 1 := by
        rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
      rw [d1]
      calc ‖χ z • fderiv ℝ θ z + θ z • fderiv ℝ (χ : ℂ → ℝ) z‖ * z.im
          ≤ (1 * ‖fderiv ℝ θ z‖ + 1 * Cχ) * z.im := by
            gcongr
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            gcongr
            exact hCχ z
        _ = ‖fderiv ℝ θ z‖ * z.im + Cχ * z.im := by ring
        _ ≤ 2 * Cs + Cχ * 4 := by gcongr
        _ = B := by rw [hB]; ring
    have hp : ∀ z, 0 ≤ k z ^ 2 * ‖fderiv ℝ η z‖ ^ 2 := fun z => by positivity
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) hfi.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    calc ∫⁻ z, ENNReal.ofReal (k z ^ 2 * ‖fderiv ℝ η z‖ ^ 2)
        = ∫⁻ z in halfDisk 4, ENNReal.ofReal (k z ^ 2 * ‖fderiv ℝ η z‖ ^ 2) := by
          rw [setLIntegral_eq_of_support_subset]
          intro z hz
          by_contra h
          refine hz ?_
          have : fderiv ℝ η z = 0 := image_eq_zero_of_notMem_tsupport
            fun h' => h (hηU (tsupport_fderiv_subset ℝ h'))
          simp [this]
      _ ≤ ∫⁻ z in halfDisk 4, ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (k z ^ 2 / z.im ^ 2) := by
          refine setLIntegral_mono' (isOpen_hd 4).measurableSet fun z hz => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc k z ^ 2 * ‖fderiv ℝ η z‖ ^ 2 ≤ k z ^ 2 * (B / z.im) ^ 2 := by
                gcongr; exact hgrad z hz
            _ = B ^ 2 * (k z ^ 2 / z.im ^ 2) := by rw [div_pow]; ring
      _ = ENNReal.ofReal (B ^ 2) * Qe k := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (B ^ 2) * ENNReal.ofReal q := by gcongr
      _ = ENNReal.ofReal (B ^ 2 * q) := (ENNReal.ofReal_mul (by positivity)).symm

end IGBlueprint.Lib.N31_1Fin
