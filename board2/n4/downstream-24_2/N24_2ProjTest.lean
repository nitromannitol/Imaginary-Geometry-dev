import IGBlueprint.Lib.N24_1DiskSurvival
import IGBlueprint.Lib.N2_2PTest3
import IGBlueprint.Lib.N21_1DiskRestartChart
import IGBlueprint.Lib.N21_1DiskRestartTestApprox
import IGBlueprint.Lib.N21_1DiskTestCont
import IGBlueprint.Lib.N21_1DiskFlowRead
import IGBlueprint.Lib.N21_1DiskCoordRead
import IGBlueprint.Lib.N21_1DiskCovariance
import IGBlueprint.Lib.N20_1Z
import IGBlueprint.Lib.N25_2

/-! # Node 24.2 (Board-only draft): Projection-test transport, Gram-Schmidt on `𝓓^{⊤}_{K}`, and rechart invariance

100% self-contained helper module for `N24_2RestartInvariance` (strictly below `N24_2RestartInvariance`
and strictly excluding `S24Window`, zero `sorry`s):
1. Cayley transport of `dirPair`, `dirTest`, harmonic annihilation `regular dWin m (dirTest v) = 0`,
   and disk `setIntegral_cis_eq_disk` + `projectionTest_of_setIntegral_cis`.
2. Continuous linear `dirTestBoxCLM` and continuity/bilinearity of `dirPair D` on `𝓓^{⊤}_{K}(ℂ, ℝ)`.
3. Structural-induction Gram-Schmidt orthonormalization `gramSchmidtBox` on `𝓓^{⊤}_{K}(ℂ, ℝ)`,
   preserving support in `K` and converging to any orthonormal limit `v`.
4. Exact conformal rechart invariance of `coefficients` and `remainder` under `r.rechart`:
   - `rechart_coefficients_eq`: `coefficients v m' (r.rechart ... h) i = coefficients (rechartPullTest ... ∘ v) m h i`
   - `rechart_remainder_eq`: `remainder v m' (r.rechart ... h) = r.rechart ... (remainder (rechartPullTest ... ∘ v) m h)`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped Distributions NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N24_2

open IGBlueprint IGBlueprint.Lib.N24_1 IGBlueprint.Lib.N21_1Pair
open LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-! ### Cayley bijection, `dirPair` integration by parts, and harmonic annihilation on `dWin` -/

theorem isConformalBijection_cayley : IsConformalBijection QuantumZipper.CA.cayley hWin dWin := by
  have h1 : points hWin = QuantumZipper.H := rfl
  have h2 : points dWin = D := isOpen_ball.interior_eq
  rw [h1, h2]
  exact ⟨QuantumZipper.CA.differentiableOn_cayley_Hbar.mono fun z h => (show 0 < z.im from h).le,
    QuantumZipper.CA.bijOn_cayley_H⟩

theorem dirPair_disk_eq_integral_mul_dirTest (f g : DiskTest) :
    dirPair (points dWin) f g = ∫ z, f z * dirTest g z := by
  let hφ := isConformalBijection_cayley
  rw [← dirPair_confCompTest hφ f g,
    ← N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
      (confCompTest hφ f).tsupport_subset (confCompTest hφ g).tsupport_subset,
    N2_2Integrand.inner_covVec_dirTest_left QuantumZipper.isOpen_H subset_rfl
      (confCompTest hφ f).tsupport_subset (dirTest (confCompTest hφ g)),
    ← confPushTest_dirTest hφ g, integral_mul_confPushTest hφ (dirTest (confCompTest hφ g)) f]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ (hWin : Set ℂ)
  · rw [confCompTest_apply_of_mem hφ f hz, mul_comm]
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hz ((dirTest (confCompTest hφ g)).tsupport_subset h)),
      mul_zero, mul_zero]

theorem dirPair_disk_symm (f g : DiskTest) :
    dirPair (points dWin) f g = dirPair (points dWin) g f := by
  unfold dirPair; rw [add_comm (f : ℂ → ℝ) (g : ℂ → ℝ)]; ring

theorem dirPair_disk_self_nonneg (f : DiskTest) :
    0 ≤ dirPair (points dWin) f f := by
  let hφ := isConformalBijection_cayley
  rw [← dirPair_confCompTest hφ f f,
    ← N2_2Integrand.inner_covVec_dirTest QuantumZipper.isOpen_H subset_rfl
      (confCompTest hφ f).tsupport_subset (confCompTest hφ f).tsupport_subset]
  exact real_inner_self_nonneg

theorem dirPair_disk_zero_left (g : DiskTest) :
    dirPair (points dWin) (0 : DiskTest) g = 0 := by
  rw [dirPair_disk_eq_integral_mul_dirTest]
  simp

theorem dirPair_disk_zero_right (f : DiskTest) :
    dirPair (points dWin) f (0 : DiskTest) = 0 := by
  rw [dirPair_disk_symm, dirPair_disk_zero_left]

theorem dirPair_disk_add_left (f₁ f₂ g : DiskTest) :
    dirPair (points dWin) (f₁ + f₂) g = dirPair (points dWin) f₁ g + dirPair (points dWin) f₂ g := by
  rw [dirPair_disk_eq_integral_mul_dirTest, dirPair_disk_eq_integral_mul_dirTest,
    dirPair_disk_eq_integral_mul_dirTest]
  have hi1 : Integrable (fun z => f₁ z * dirTest g z) :=
    (f₁.continuous.mul (dirTest g).continuous).integrable_of_hasCompactSupport f₁.hasCompactSupport.mul_right
  have hi2 : Integrable (fun z => f₂ z * dirTest g z) :=
    (f₂.continuous.mul (dirTest g).continuous).integrable_of_hasCompactSupport f₂.hasCompactSupport.mul_right
  rw [← integral_add hi1 hi2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (f₁ z + f₂ z) * dirTest g z = _
  ring

theorem dirPair_disk_add_right (f g₁ g₂ : DiskTest) :
    dirPair (points dWin) f (g₁ + g₂) = dirPair (points dWin) f g₁ + dirPair (points dWin) f g₂ := by
  rw [dirPair_disk_symm, dirPair_disk_add_left, dirPair_disk_symm g₁, dirPair_disk_symm g₂]

theorem dirPair_disk_smul_left (c : ℝ) (f g : DiskTest) :
    dirPair (points dWin) (c • f) g = c * dirPair (points dWin) f g := by
  rw [dirPair_disk_eq_integral_mul_dirTest, dirPair_disk_eq_integral_mul_dirTest, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (c * f z) * dirTest g z = c * (f z * dirTest g z)
  ring

theorem dirPair_disk_smul_right (c : ℝ) (f g : DiskTest) :
    dirPair (points dWin) f (c • g) = c * dirPair (points dWin) f g := by
  rw [dirPair_disk_symm, dirPair_disk_smul_left, dirPair_disk_symm]

theorem dirPair_disk_neg_left (f g : DiskTest) :
    dirPair (points dWin) (-f) g = -dirPair (points dWin) f g := by
  have h := dirPair_disk_smul_left (-1 : ℝ) f g
  simpa using h

theorem dirPair_disk_sub_left (f₁ f₂ g : DiskTest) :
    dirPair (points dWin) (f₁ - f₂) g = dirPair (points dWin) f₁ g - dirPair (points dWin) f₂ g := by
  rw [sub_eq_add_neg, dirPair_disk_add_left, dirPair_disk_neg_left, ← sub_eq_add_neg]

theorem dirPair_disk_sub_right (f g₁ g₂ : DiskTest) :
    dirPair (points dWin) f (g₁ - g₂) = dirPair (points dWin) f g₁ - dirPair (points dWin) f g₂ := by
  rw [dirPair_disk_symm, dirPair_disk_sub_left, dirPair_disk_symm g₁, dirPair_disk_symm g₂]

theorem dirPair_disk_sum_left {ι : Type*} (s : Finset ι) (f : ι → DiskTest) (g : DiskTest) :
    dirPair (points dWin) (∑ i ∈ s, f i) g = ∑ i ∈ s, dirPair (points dWin) (f i) g := by
  induction s using Finset.cons_induction with
  | empty => simp [dirPair_disk_zero_left]
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, dirPair_disk_add_left, ih]

theorem dirPair_disk_sum_right {ι : Type*} (s : Finset ι) (f : DiskTest) (g : ι → DiskTest) :
    dirPair (points dWin) f (∑ i ∈ s, g i) = ∑ i ∈ s, dirPair (points dWin) f (g i) := by
  rw [dirPair_disk_symm, dirPair_disk_sum_left]
  exact Finset.sum_congr rfl fun _ _ => dirPair_disk_symm _ _

/-- Any harmonic function on `dWin` annihilates `dirTest v` for every `v : DiskTest`. -/
theorem against_dirTest_eq_zero_of_harmonic {m : ℂ → ℝ} (hm : Harmonic (points dWin) m)
    (v : DiskTest) : against m (dirTest v) = 0 := by
  let hφ := isConformalBijection_cayley
  have hmφ_harm : Harmonic (points hWin) (m ∘ QuantumZipper.CA.cayley) :=
    LQGMetric.harmonicOnNhd_comp_holo dWin.isOpen hWin.isOpen hm hφ.1 hφ.2.mapsTo
  have hmφ_loc : LocallyIntegrableOn (m ∘ QuantumZipper.CA.cayley) (points hWin) :=
    hmφ_harm.continuousOn.locallyIntegrableOn hWin.isOpen.measurableSet
  have hmh : InteractingSLE.IsHarmonicDistOn (regular hWin (m ∘ QuantumZipper.CA.cayley)) QuantumZipper.H :=
    ⟨m ∘ QuantumZipper.CA.cayley, hmφ_harm, fun ψ _ => N25_2.regular_apply hmφ_loc ψ⟩
  have h0 := N2_2Integrand.dirTest_eq_zero_of_harmonic QuantumZipper.isOpen_H subset_rfl hmh
    (confCompTest hφ v).tsupport_subset
  rw [N25_2.regular_apply hmφ_loc] at h0
  rw [← confPushTest_dirTest hφ v]
  unfold against
  rw [integral_mul_confPushTest hφ (dirTest (confCompTest hφ v)) m]
  exact h0

theorem regular_disk_dirTest_eq_zero_of_harmonic {m : ℂ → ℝ} (hm : Harmonic (points dWin) m)
    (v : DiskTest) : regular dWin m (dirTest v) = 0 := by
  have hm_loc : LocallyIntegrableOn m (points dWin) :=
    hm.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet
  rw [N25_2.regular_apply hm_loc]
  exact against_dirTest_eq_zero_of_harmonic hm v

theorem coefficients_disk_eq {m : ℂ → ℝ} (hm : Harmonic (points dWin) m)
    {n : ℕ} (v : Fin n → DiskTest) (h : DiskField) (i : Fin n) :
    coefficients v m h i = h (dirTest (v i)) := by
  rw [coefficients, ContinuousLinearMap.sub_apply,
    regular_disk_dirTest_eq_zero_of_harmonic hm (v i), sub_zero]

theorem harmonic_diskRechartShift {r : Radial} (hc : Continuous r.W) (a : CircleWord)
    (q b : ℝ) (s : ℝ≥0) : Harmonic (points dWin) (diskRechartShift r a q b s) := by
  have hWs := contW hc s
  obtain ⟨hl, -, -⟩ := logRatio_radialInv hWs
  obtain ⟨hd, -, -⟩ := radialInv_logDeriv_spec hWs
  intro z hz
  have hzD : z ∈ D := by rwa [points_diskWin] at hz
  have hla : AnalyticAt ℂ (logRatio D (r.inv s) (-(s : ℝ))) z :=
    hl.analyticAt (RadGen.isOpen_D.mem_nhds hzD)
  have hda : AnalyticAt ℂ (logDeriv D (r.inv s) (-(s : ℝ))) z :=
    hd.analyticAt (RadGen.isOpen_D.mem_nhds hzD)
  exact ((hla.harmonicAt_im.const_smul (c := a.strength q)).sub
    (hda.harmonicAt_im.const_smul (c := chi q))).add
    (hla.harmonicAt_re.const_smul (c := b))

/-! ### Continuous linear `dirTestBoxCLM` and continuity of `dirPair`, `coefficients`, `remainder` on `𝓓^{⊤}_{K}` -/

/-- `-(2π)⁻¹ Δ` as a continuous linear operator on `𝓓^{⊤}_{K}(ℂ, ℝ)`. -/
def negLapBoxCLM (K : TopologicalSpace.Compacts ℂ) : 𝓓^{⊤}_{K}(ℂ, ℝ) →L[ℝ] 𝓓^{⊤}_{K}(ℂ, ℝ) :=
  let D1 : 𝓓^{⊤}_{K}(ℂ, ℝ) →L[ℝ] 𝓓^{⊤}_{K}(ℂ, ℝ) :=
    (ContDiffMapSupportedIn.postcompCLM (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ))).comp
      (ContDiffMapSupportedIn.fderivCLM ℝ (⊤ : ℕ∞) (⊤ : ℕ∞))
  let DI : 𝓓^{⊤}_{K}(ℂ, ℝ) →L[ℝ] 𝓓^{⊤}_{K}(ℂ, ℝ) :=
    (ContDiffMapSupportedIn.postcompCLM (ContinuousLinearMap.apply ℝ ℝ Complex.I)).comp
      (ContDiffMapSupportedIn.fderivCLM ℝ (⊤ : ℕ∞) (⊤ : ℕ∞))
  (-(2 * Real.pi)⁻¹ : ℝ) • (D1.comp D1 + DI.comp DI)

theorem negLapBoxCLM_apply (K : TopologicalSpace.Compacts ℂ) (f : 𝓓^{⊤}_{K}(ℂ, ℝ)) (z : ℂ) :
    negLapBoxCLM K f z = negLap f z := by
  let D1 : 𝓓^{⊤}_{K}(ℂ, ℝ) →L[ℝ] 𝓓^{⊤}_{K}(ℂ, ℝ) :=
    (ContDiffMapSupportedIn.postcompCLM (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ))).comp
      (ContDiffMapSupportedIn.fderivCLM ℝ (⊤ : ℕ∞) (⊤ : ℕ∞))
  let DI : 𝓓^{⊤}_{K}(ℂ, ℝ) →L[ℝ] 𝓓^{⊤}_{K}(ℂ, ℝ) :=
    (ContDiffMapSupportedIn.postcompCLM (ContinuousLinearMap.apply ℝ ℝ Complex.I)).comp
      (ContDiffMapSupportedIn.fderivCLM ℝ (⊤ : ℕ∞) (⊤ : ℕ∞))
  have hD1 (g : 𝓓^{⊤}_{K}(ℂ, ℝ)) : (D1 g : ℂ → ℝ) = fun w => fderiv ℝ (g : ℂ → ℝ) w (1 : ℂ) := by
    funext w
    change (ContDiffMapSupportedIn.postcompCLM (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ))
      (ContDiffMapSupportedIn.fderivCLM ℝ (⊤ : ℕ∞) (⊤ : ℕ∞) g) : ℂ → ℝ) w = _
    rw [ContDiffMapSupportedIn.postcompCLM_apply, Function.comp_apply,
      ContDiffMapSupportedIn.fderivCLM_apply_of_le g (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤)]
    rfl
  have hDI (g : 𝓓^{⊤}_{K}(ℂ, ℝ)) : (DI g : ℂ → ℝ) = fun w => fderiv ℝ (g : ℂ → ℝ) w Complex.I := by
    funext w
    change (ContDiffMapSupportedIn.postcompCLM (ContinuousLinearMap.apply ℝ ℝ Complex.I)
      (ContDiffMapSupportedIn.fderivCLM ℝ (⊤ : ℕ∞) (⊤ : ℕ∞) g) : ℂ → ℝ) w = _
    rw [ContDiffMapSupportedIn.postcompCLM_apply, Function.comp_apply,
      ContDiffMapSupportedIn.fderivCLM_apply_of_le g (le_top : (⊤ : ℕ∞) + 1 ≤ ⊤)]
    rfl
  change -(2 * Real.pi)⁻¹ * ((D1 (D1 f) : ℂ → ℝ) z + (DI (DI f) : ℂ → ℝ) z) = negLap f z
  rw [hD1, hD1, hDI, hDI]
  unfold negLap d2
  ring

/-- `dirTest` restricted to `𝓓^{⊤}_{K}(ℂ, ℝ)` as a continuous linear map into `DiskTest`. -/
def dirTestBoxCLM {K : TopologicalSpace.Compacts ℂ} (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ)) :
    𝓓^{⊤}_{K}(ℂ, ℝ) →L[ℝ] DiskTest :=
  (TestFunction.ofSupportedInCLM ℝ hK).comp (negLapBoxCLM K)

theorem dirTestBoxCLM_eq {K : TopologicalSpace.Compacts ℂ} (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ))
    (f : 𝓓^{⊤}_{K}(ℂ, ℝ)) :
    dirTestBoxCLM hK f = dirTest (TestFunction.ofSupportedInCLM ℝ hK f) := by
  ext z
  rw [dirTest_apply]
  exact negLapBoxCLM_apply K f z

/-- Continuity of `dirPair D` on `𝓓^{⊤}_{K}(ℂ, ℝ) × 𝓓^{⊤}_{K}(ℂ, ℝ)`. -/
theorem continuous_dirPair_box {K : TopologicalSpace.Compacts ℂ} (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ)) :
    Continuous fun p : 𝓓^{⊤}_{K}(ℂ, ℝ) × 𝓓^{⊤}_{K}(ℂ, ℝ) =>
      dirPair (points dWin) (TestFunction.ofSupportedInCLM ℝ hK p.1)
        (TestFunction.ofSupportedInCLM ℝ hK p.2) := by
  let bF : 𝓓^{⊤}_{K}(ℂ, ℝ) →L[ℝ] (ℂ →ᵇ ℝ) := ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
  let bL : 𝓓^{⊤}_{K}(ℂ, ℝ) →L[ℝ] (ℂ →ᵇ ℝ) := bF.comp (negLapBoxCLM K)
  have hvol : (volume (K : Set ℂ)).toReal ≥ 0 := ENNReal.toReal_nonneg
  have hfin : volume (K : Set ℂ) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  -- Express `dirPair D (ofBox f) (ofBox g) = ∫ z in K, (bF f z) * (bL g z)` and use uniform convergence on `K`!
  have hrew (f g : 𝓓^{⊤}_{K}(ℂ, ℝ)) :
      dirPair (points dWin) (TestFunction.ofSupportedInCLM ℝ hK f) (TestFunction.ofSupportedInCLM ℝ hK g) =
        ∫ z in (K : Set ℂ), bF f z * bL g z := by
    rw [dirPair_disk_eq_integral_mul_dirTest, ← dirTestBoxCLM_eq hK g]
    have hzero : ∀ z ∉ (K : Set ℂ), (TestFunction.ofSupportedInCLM ℝ hK f) z * dirTestBoxCLM hK g z = 0 :=
      fun z hz => by
        change f z * (negLapBoxCLM K g) z = 0
        rw [f.zero_on_compl hz, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    rfl
  rw [continuous_iff_continuousAt]
  intro ⟨f₀, g₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := max (‖bF f₀‖ + 1) (‖bL g₀‖ + 1)
  have hM : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C : ℝ := (volume (K : Set ℂ)).toReal
  let δ : ℝ := min 1 (ε / (2 * M * (C + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hU1 : {f : 𝓓^{⊤}_{K}(ℂ, ℝ) | ‖bF f - bF f₀‖ < δ} ∈ 𝓝 f₀ := by
    have ho : IsOpen {f : 𝓓^{⊤}_{K}(ℂ, ℝ) | ‖bF f - bF f₀‖ < δ} :=
      isOpen_lt (continuous_norm.comp (bF.continuous.sub continuous_const)) continuous_const
    exact ho.mem_nhds (by simpa using hδ)
  have hU2 : {g : 𝓓^{⊤}_{K}(ℂ, ℝ) | ‖bL g - bL g₀‖ < δ} ∈ 𝓝 g₀ := by
    have ho : IsOpen {g : 𝓓^{⊤}_{K}(ℂ, ℝ) | ‖bL g - bL g₀‖ < δ} :=
      isOpen_lt (continuous_norm.comp (bL.continuous.sub continuous_const)) continuous_const
    exact ho.mem_nhds (by simpa using hδ)
  refine Filter.mem_of_superset (Filter.prod_mem_nhds hU1 hU2) ?_
  rintro ⟨f, g⟩ ⟨hf, hg⟩
  rw [Real.dist_eq, hrew f g, hrew f₀ g₀]
  have hi1 : IntegrableOn (fun z => bF f z * bL g z) (K : Set ℂ) :=
    ((bF f).continuous.mul (bL g).continuous).continuousOn.integrableOn_compact K.isCompact
  have hi2 : IntegrableOn (fun z => bF f₀ z * bL g₀ z) (K : Set ℂ) :=
    ((bF f₀).continuous.mul (bL g₀).continuous).continuousOn.integrableOn_compact K.isCompact
  rw [← integral_sub hi1 hi2]
  have hbf_le : ‖bF f‖ ≤ M := by
    have h1 : ‖bF f‖ ≤ ‖bF f₀‖ + ‖bF f - bF f₀‖ := by
      simpa using norm_add_le (bF f₀) (bF f - bF f₀)
    have h2 : ‖bF f - bF f₀‖ ≤ 1 := (le_of_lt hf).trans (min_le_left _ _)
    exact (h1.trans (by linarith)).trans (le_max_left _ _)
  have hbg0_le : ‖bL g₀‖ ≤ M := (by linarith : ‖bL g₀‖ ≤ ‖bL g₀‖ + 1).trans (le_max_right _ _)
  have hpt : ∀ z ∈ (K : Set ℂ), ‖bF f z * bL g z - bF f₀ z * bL g₀ z‖ ≤ 2 * M * δ := fun z _ => by
    have hsplit : bF f z * bL g z - bF f₀ z * bL g₀ z =
        bF f z * (bL g z - bL g₀ z) + (bF f z - bF f₀ z) * bL g₀ z := by ring
    rw [hsplit]
    have h1 : ‖bF f z‖ ≤ M := ((bF f).norm_coe_le_norm z).trans hbf_le
    have h2 : ‖bL g z - bL g₀ z‖ ≤ δ := by
      have := (bL g - bL g₀).norm_coe_le_norm z
      exact this.trans (le_of_lt hg)
    have h3 : ‖bF f z - bF f₀ z‖ ≤ δ := by
      have := (bF f - bF f₀).norm_coe_le_norm z
      exact this.trans (le_of_lt hf)
    have h4 : ‖bL g₀ z‖ ≤ M := ((bL g₀).norm_coe_le_norm z).trans hbg0_le
    calc ‖bF f z * (bL g z - bL g₀ z) + (bF f z - bF f₀ z) * bL g₀ z‖
        ≤ ‖bF f z‖ * ‖bL g z - bL g₀ z‖ + ‖bF f z - bF f₀ z‖ * ‖bL g₀ z‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ M * δ + δ * M := add_le_add (mul_le_mul h1 h2 (norm_nonneg _) hM.le)
          (mul_le_mul h3 h4 (norm_nonneg _) hδ.le)
      _ = 2 * M * δ := by ring
  have hnorm_le := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := (K : Set ℂ))
    K.isCompact.measure_lt_top hpt
  rw [Real.norm_eq_abs] at hnorm_le
  have hδ2 : δ ≤ ε / (2 * M * (C + 1)) := min_le_right _ _
  have hC_lt : C < C + 1 := lt_add_one C
  calc |∫ z in (K : Set ℂ), (bF f z * bL g z - bF f₀ z * bL g₀ z)|
      ≤ 2 * M * δ * C := by
        simpa [Measure.real, C, mul_comm, mul_left_comm, mul_assoc] using hnorm_le
    _ ≤ 2 * M * (ε / (2 * M * (C + 1))) * C := by
        gcongr
    _ = ε * (C / (C + 1)) := by field_simp
    _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one (by positivity)]
        exact hC_lt
    _ = ε := mul_one ε

/-- Continuity of `f ↦ regular dWin (ofBox f) φ` on `𝓓^{⊤}_{K}(ℂ, ℝ)` for fixed `φ : DiskTest`. -/
theorem continuous_regular_box {K : TopologicalSpace.Compacts ℂ} (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ))
    (φ : DiskTest) :
    Continuous fun f : 𝓓^{⊤}_{K}(ℂ, ℝ) =>
      regular dWin (TestFunction.ofSupportedInCLM ℝ hK f : ℂ → ℝ) φ := by
  let bF : 𝓓^{⊤}_{K}(ℂ, ℝ) →L[ℝ] (ℂ →ᵇ ℝ) := ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
  have hrew (f : 𝓓^{⊤}_{K}(ℂ, ℝ)) :
      regular dWin (TestFunction.ofSupportedInCLM ℝ hK f : ℂ → ℝ) φ = ∫ z in (K : Set ℂ), bF f z * φ z := by
    have hloc : LocallyIntegrableOn (TestFunction.ofSupportedInCLM ℝ hK f : ℂ → ℝ) (points dWin) :=
      (TestFunction.ofSupportedInCLM ℝ hK f).continuous.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet
    rw [N25_2.regular_apply hloc]
    have hzero : ∀ z ∉ (K : Set ℂ), (TestFunction.ofSupportedInCLM ℝ hK f) z * φ z = 0 :=
      fun z hz => by change f z * φ z = 0; rw [f.zero_on_compl hz, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    rfl
  obtain ⟨Mφ, hMφ⟩ := K.isCompact.exists_bound_of_continuousOn φ.continuous.continuousOn
  let M : ℝ := max Mφ 0 + 1
  have hM : 0 < M := by positivity
  let C : ℝ := (volume (K : Set ℂ)).toReal
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (M * (C + 1))
  have hδ : 0 < δ := by positivity
  have hU : {f : 𝓓^{⊤}_{K}(ℂ, ℝ) | ‖bF f - bF f₀‖ < δ} ∈ 𝓝 f₀ :=
    (isOpen_lt (continuous_norm.comp (bF.continuous.sub continuous_const)) continuous_const).mem_nhds
      (by simpa using hδ)
  refine Filter.mem_of_superset hU fun f hf => ?_
  rw [Real.dist_eq, hrew f, hrew f₀]
  have hi1 : IntegrableOn (fun z => bF f z * φ z) (K : Set ℂ) :=
    ((bF f).continuous.mul φ.continuous).continuousOn.integrableOn_compact K.isCompact
  have hi2 : IntegrableOn (fun z => bF f₀ z * φ z) (K : Set ℂ) :=
    ((bF f₀).continuous.mul φ.continuous).continuousOn.integrableOn_compact K.isCompact
  rw [← integral_sub hi1 hi2]
  have hpt : ∀ z ∈ (K : Set ℂ), ‖bF f z * φ z - bF f₀ z * φ z‖ ≤ M * δ := fun z hz => by
    rw [← sub_mul, norm_mul]
    have h1 : ‖bF f z - bF f₀ z‖ ≤ δ := ((bF f - bF f₀).norm_coe_le_norm z).trans (le_of_lt hf)
    have h2 : ‖φ z‖ ≤ M := ((hMφ z hz).trans (le_max_left _ _)).trans (by linarith)
    exact (mul_le_mul h1 h2 (norm_nonneg _) hδ.le).trans (by rw [mul_comm])
  have hnorm_le := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := (K : Set ℂ))
    K.isCompact.measure_lt_top hpt
  rw [Real.norm_eq_abs] at hnorm_le
  calc |∫ z in (K : Set ℂ), (bF f z * φ z - bF f₀ z * φ z)|
      ≤ M * δ * C := by simpa [Measure.real, C, mul_comm, mul_left_comm, mul_assoc] using hnorm_le
    _ = ε * (C / (C + 1)) := by dsimp only [δ]; field_simp
    _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (lt_add_one C)) hε
    _ = ε := mul_one ε

theorem tendsto_coefficients_of_tendsto_box {K : TopologicalSpace.Compacts ℂ}
    (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ)) {m : ℂ → ℝ} (hm : Harmonic (points dWin) m)
    {n : ℕ} {vk : ℕ → Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)} {v : Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)}
    (hlim : ∀ i, Tendsto (fun k => vk k i) atTop (𝓝 (v i))) (h : DiskField) (i : Fin n) :
    Tendsto (fun k => coefficients (fun j => TestFunction.ofSupportedInCLM ℝ hK (vk k j)) m h i)
      atTop (𝓝 (coefficients (fun j => TestFunction.ofSupportedInCLM ℝ hK (v j)) m h i)) := by
  simp_rw [coefficients_disk_eq hm, ← dirTestBoxCLM_eq hK]
  exact ((h.comp (dirTestBoxCLM hK)).continuous.tendsto (v i)).comp (hlim i)

theorem tendsto_remainder_apply_of_tendsto_box {K : TopologicalSpace.Compacts ℂ}
    (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ)) {m : ℂ → ℝ} (hm : Harmonic (points dWin) m)
    {n : ℕ} {vk : ℕ → Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)} {v : Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)}
    (hlim : ∀ i, Tendsto (fun k => vk k i) atTop (𝓝 (v i))) (h : DiskField) (φ : DiskTest) :
    Tendsto (fun k => remainder (fun j => TestFunction.ofSupportedInCLM ℝ hK (vk k j)) m h φ)
      atTop (𝓝 (remainder (fun j => TestFunction.ofSupportedInCLM ℝ hK (v j)) m h φ)) := by
  have heq (w : Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)) :
      remainder (fun j => TestFunction.ofSupportedInCLM ℝ hK (w j)) m h φ =
        h φ - ∑ i : Fin n,
          coefficients (fun j => TestFunction.ofSupportedInCLM ℝ hK (w j)) m h i *
            regular dWin (TestFunction.ofSupportedInCLM ℝ hK (w i) : ℂ → ℝ) φ := by
    simp only [remainder, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum',
      Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp_rw [heq]
  refine tendsto_const_nhds.sub (tendsto_finset_sum _ fun i _ => ?_)
  exact (tendsto_coefficients_of_tendsto_box hK hm hlim h i).mul
    (((continuous_regular_box hK φ).tendsto (v i)).comp (hlim i))

/-! ### Structural-induction Gram-Schmidt orthonormalization on `𝓓^{⊤}_{K}(ℂ, ℝ)` -/

/-- Inductive Gram-Schmidt orthonormalization on `𝓓^{⊤}_{K}(ℂ, ℝ)` with respect to `dirPair D`,
preserving compact support inside `K`. -/
def gramSchmidtBox {K : TopologicalSpace.Compacts ℂ} (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ)) :
    ∀ {n : ℕ}, (Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)) → (Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ))
  | 0, _ => Fin.elim0
  | n + 1, f =>
    let ePrev := gramSchmidtBox hK (Fin.init f)
    let last := f (Fin.last n)
    let p : 𝓓^{⊤}_{K}(ℂ, ℝ) := last - ∑ j : Fin n,
      dirPair (points dWin) (TestFunction.ofSupportedInCLM ℝ hK last)
        (TestFunction.ofSupportedInCLM ℝ hK (ePrev j)) • ePrev j
    let d : ℝ := dirPair (points dWin) (TestFunction.ofSupportedInCLM ℝ hK p)
      (TestFunction.ofSupportedInCLM ℝ hK p)
    let eLast : 𝓓^{⊤}_{K}(ℂ, ℝ) := if 0 < d then (Real.sqrt d)⁻¹ • p else 0
    Fin.snoc ePrev eLast

/-- Nondegeneracy predicate: every orthogonal projection in `gramSchmidtBox` has strictly positive
Dirichlet energy. -/
def GramSchmidtGood {K : TopologicalSpace.Compacts ℂ} (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ)) :
    ∀ {n : ℕ}, (Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)) → Prop
  | 0, _ => True
  | n + 1, f =>
    let ePrev := gramSchmidtBox hK (Fin.init f)
    let last := f (Fin.last n)
    let p : 𝓓^{⊤}_{K}(ℂ, ℝ) := last - ∑ j : Fin n,
      dirPair (points dWin) (TestFunction.ofSupportedInCLM ℝ hK last)
        (TestFunction.ofSupportedInCLM ℝ hK (ePrev j)) • ePrev j
    GramSchmidtGood hK (Fin.init f) ∧
      0 < dirPair (points dWin) (TestFunction.ofSupportedInCLM ℝ hK p)
        (TestFunction.ofSupportedInCLM ℝ hK p)

theorem orthonormalTests_gramSchmidtBox {K : TopologicalSpace.Compacts ℂ}
    (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ)) :
    ∀ {n : ℕ} (f : Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)), GramSchmidtGood hK f →
      OrthonormalTests (fun i => TestFunction.ofSupportedInCLM ℝ hK (gramSchmidtBox hK f i))
  | 0, _, _ => fun i => Fin.elim0 i
  | n + 1, f, hgood => by
    let ι := TestFunction.ofSupportedInCLM ℝ hK
    let ePrev := gramSchmidtBox hK (Fin.init f)
    let last := f (Fin.last n)
    let p : 𝓓^{⊤}_{K}(ℂ, ℝ) := last - ∑ j : Fin n,
      dirPair (points dWin) (ι last) (ι (ePrev j)) • ePrev j
    let d : ℝ := dirPair (points dWin) (ι p) (ι p)
    have hprev_good : GramSchmidtGood hK (Fin.init f) := hgood.1
    have hd_pos : 0 < d := hgood.2
    have hprev_on : OrthonormalTests (fun j => ι (ePrev j)) :=
      orthonormalTests_gramSchmidtBox hK (Fin.init f) hprev_good
    have hp_orth : ∀ j : Fin n, dirPair (points dWin) (ι p) (ι (ePrev j)) = 0 := fun j => by
      have hp_map : ι p = ι last - ∑ k : Fin n,
          dirPair (points dWin) (ι last) (ι (ePrev k)) • ι (ePrev k) := by
        simp [p, map_sub, map_sum, map_smul]
      rw [hp_map, dirPair_disk_sub_left, dirPair_disk_sum_left]
      simp_rw [dirPair_disk_smul_left, hprev_on _ j, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    have hnorm_eLast : dirPair (points dWin) (ι ((Real.sqrt d)⁻¹ • p)) (ι ((Real.sqrt d)⁻¹ • p)) = 1 := by
      rw [map_smul, dirPair_disk_smul_left, dirPair_disk_smul_right]
      have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
      have hne : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 hd_pos).ne'
      have hd_ne : d ≠ 0 := hd_pos.ne'
      change (Real.sqrt d)⁻¹ * ((Real.sqrt d)⁻¹ * d) = 1
      rw [← mul_assoc, ← mul_inv, hsq, inv_mul_cancel₀ hd_ne]
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [gramSchmidtBox, Fin.snoc_last, if_true, hd_pos, hnorm_eLast]
      · simp only [gramSchmidtBox, Fin.snoc_last, Fin.snoc_castSucc, if_pos hd_pos,
          (Fin.castSucc_lt_last j').ne', if_false, map_smul, dirPair_disk_smul_left, hp_orth j', mul_zero]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [gramSchmidtBox, Fin.snoc_last, Fin.snoc_castSucc, if_pos hd_pos,
          (Fin.castSucc_lt_last i').ne, if_false, map_smul, dirPair_disk_smul_right,
          dirPair_disk_symm (ι (ePrev i')), hp_orth i', mul_zero]
      · simp only [gramSchmidtBox, Fin.snoc_castSucc, Fin.castSucc_inj]
        exact hprev_on i' j'

theorem gramSchmidtBox_of_orthonormal {K : TopologicalSpace.Compacts ℂ}
    (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ)) :
    ∀ {n : ℕ} (v : Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)),
      OrthonormalTests (fun i => TestFunction.ofSupportedInCLM ℝ hK (v i)) →
      GramSchmidtGood hK v ∧ gramSchmidtBox hK v = v
  | 0, v, _ => ⟨trivial, funext fun i => Fin.elim0 i⟩
  | n + 1, v, hv => by
    let ι := TestFunction.ofSupportedInCLM ℝ hK
    have hv_init : OrthonormalTests (fun j : Fin n => ι (Fin.init v j)) := fun i j => by
      simpa [Fin.init, Fin.castSucc_inj] using hv i.castSucc j.castSucc
    obtain ⟨hgood_init, heq_init⟩ := gramSchmidtBox_of_orthonormal hK (Fin.init v) hv_init
    have hsum0 : ∑ j : Fin n,
        dirPair (points dWin) (ι (v (Fin.last n))) (ι (gramSchmidtBox hK (Fin.init v) j)) •
          gramSchmidtBox hK (Fin.init v) j = 0 := by
      rw [heq_init]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : dirPair (points dWin) (ι (v (Fin.last n))) (ι (v j.castSucc)) = 0 := by
        simpa [(Fin.castSucc_lt_last j).ne'] using hv (Fin.last n) j.castSucc
      simp [Fin.init, h0]
    have hp_eq : v (Fin.last n) - ∑ j : Fin n,
        dirPair (points dWin) (ι (v (Fin.last n))) (ι (gramSchmidtBox hK (Fin.init v) j)) •
          gramSchmidtBox hK (Fin.init v) j = v (Fin.last n) := by
      rw [hsum0, sub_zero]
    have hd_eq : dirPair (points dWin) (ι (v (Fin.last n))) (ι (v (Fin.last n))) = 1 := by
      simpa using hv (Fin.last n) (Fin.last n)
    refine ⟨⟨hgood_init, by rw [hp_eq, hd_eq]; norm_num⟩, ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp [gramSchmidtBox, hp_eq, hd_eq]
    · simp only [gramSchmidtBox, Fin.snoc_castSucc, heq_init, Fin.init]

theorem tendsto_gramSchmidtBox {K : TopologicalSpace.Compacts ℂ}
    (hK : (K : Set ℂ) ⊆ (dWin : Set ℂ)) :
    ∀ {n : ℕ} {vk : ℕ → Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)} {v : Fin n → 𝓓^{⊤}_{K}(ℂ, ℝ)},
      OrthonormalTests (fun i => TestFunction.ofSupportedInCLM ℝ hK (v i)) →
      (∀ i, Tendsto (fun k => vk k i) atTop (𝓝 (v i))) →
      (∀ᶠ k in atTop, GramSchmidtGood hK (vk k)) ∧
        (∀ i, Tendsto (fun k => gramSchmidtBox hK (vk k) i) atTop (𝓝 (v i)))
  | 0, _, _, _, _ => ⟨Eventually.of_forall fun _ => trivial, fun i => Fin.elim0 i⟩
  | n + 1, vk, v, hv, hlim => by
    let ι := TestFunction.ofSupportedInCLM ℝ hK
    have hv_init : OrthonormalTests (fun j : Fin n => ι (Fin.init v j)) := fun i j => by
      simpa [Fin.init, Fin.castSucc_inj] using hv i.castSucc j.castSucc
    obtain ⟨hev_init, hlim_init⟩ := tendsto_gramSchmidtBox hK (vk := fun k => Fin.init (vk k))
      hv_init (fun j => hlim j.castSucc)
    let p (k : ℕ) : 𝓓^{⊤}_{K}(ℂ, ℝ) := vk k (Fin.last n) - ∑ j : Fin n,
      dirPair (points dWin) (ι (vk k (Fin.last n))) (ι (gramSchmidtBox hK (Fin.init (vk k)) j)) •
        gramSchmidtBox hK (Fin.init (vk k)) j
    have hp_lim : Tendsto p atTop (𝓝 (v (Fin.last n))) := by
      have hterm (j : Fin n) : Tendsto (fun k =>
          dirPair (points dWin) (ι (vk k (Fin.last n))) (ι (gramSchmidtBox hK (Fin.init (vk k)) j)) •
            gramSchmidtBox hK (Fin.init (vk k)) j) atTop (𝓝 0) := by
        have hpair : Tendsto (fun k =>
            dirPair (points dWin) (ι (vk k (Fin.last n))) (ι (gramSchmidtBox hK (Fin.init (vk k)) j)))
            atTop (𝓝 (dirPair (points dWin) (ι (v (Fin.last n))) (ι (v j.castSucc)))) :=
          ((continuous_dirPair_box hK).tendsto _).comp ((hlim (Fin.last n)).prodMk_nhds (hlim_init j))
        have h0 : dirPair (points dWin) (ι (v (Fin.last n))) (ι (v j.castSucc)) = 0 := by
          simpa [(Fin.castSucc_lt_last j).ne'] using hv (Fin.last n) j.castSucc
        rw [h0] at hpair
        simpa using hpair.smul (hlim_init j)
      have hsum : Tendsto (fun k => ∑ j : Fin n,
          dirPair (points dWin) (ι (vk k (Fin.last n))) (ι (gramSchmidtBox hK (Fin.init (vk k)) j)) •
            gramSchmidtBox hK (Fin.init (vk k)) j) atTop (𝓝 0) := by
        simpa using tendsto_finset_sum (Finset.univ : Finset (Fin n)) fun j _ => hterm j
      simpa using (hlim (Fin.last n)).sub hsum
    let d (k : ℕ) : ℝ := dirPair (points dWin) (ι (p k)) (ι (p k))
    have hd_lim : Tendsto d atTop (𝓝 1) := by
      have h1 := ((continuous_dirPair_box hK).tendsto _).comp (hp_lim.prodMk_nhds hp_lim)
      have hval : dirPair (points dWin) (ι (v (Fin.last n))) (ι (v (Fin.last n))) = 1 := by
        simpa using hv (Fin.last n) (Fin.last n)
      rwa [hval] at h1
    have hd_pos : ∀ᶠ k in atTop, 0 < d k := hd_lim.eventually (Ioi_mem_nhds zero_lt_one)
    refine ⟨hev_init.and hd_pos, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · have hsc : Tendsto (fun k => (Real.sqrt (d k))⁻¹ • p k) atTop (𝓝 (v (Fin.last n))) := by
        have hinv : Tendsto (fun k => (Real.sqrt (d k))⁻¹) atTop (𝓝 1) := by
          simpa using ((Real.continuous_sqrt.tendsto 1).comp hd_lim).inv₀ (by norm_num)
        simpa using hinv.smul hp_lim
      refine hsc.congr' (hd_pos.mono fun k hk => ?_)
      simp [gramSchmidtBox, p, d, hk]
    · simpa [gramSchmidtBox] using hlim_init i'

/-! ### Rechart invariance of `coefficients` and `remainder` under `r.rechart` -/

/-- Pull a disk test `v` back along `r.g s : r.dom s → D` (extended by `0` outside `r.dom s`),
producing a `DiskTest` with `tsupport ⊆ r.dom s ⊆ D`. -/
def rechartPullTest {r : Radial} (hc : Continuous r.W) (s : ℝ≥0) (v : DiskTest) : DiskTest :=
  let U : Window := ⟨r.dom s, RadGen.isOpen_radialDomain (contW hc s)⟩
  have hU : U ≤ dWin := by
    change r.dom s ⊆ (dWin : Set ℂ)
    rw [points_diskWin]
    exact fun _ hz => RadSew.radialDomain_subset_D hz
  have hbij : IsConformalBijection (r.g s) U dWin := by
    have hWs := contW hc s
    refine ⟨(radialMap_conformal hWs).1, ?_⟩
    rw [points_diskWin]
    exact (radialMap_conformal hWs).2
  asTest dWin (confCompTest hbij v)

theorem rechartPullTest_apply {r : Radial} (hc : Continuous r.W) (s : ℝ≥0) (v : DiskTest) (z : ℂ) :
    rechartPullTest hc s v z = if z ∈ r.dom s then v (r.g s z) else 0 := by
  let U : Window := ⟨r.dom s, RadGen.isOpen_radialDomain (contW hc s)⟩
  have hU : U ≤ dWin := by
    change r.dom s ⊆ (dWin : Set ℂ); rw [points_diskWin]
    exact fun _ hz => RadSew.radialDomain_subset_D hz
  have hbij : IsConformalBijection (r.g s) U dWin := by
    have hWs := contW hc s
    refine ⟨(radialMap_conformal hWs).1, ?_⟩
    rw [points_diskWin]; exact (radialMap_conformal hWs).2
  have h1 := IGBlueprint.Lib.N4_7.asTest_apply hU (confCompTest hbij v) z
  simpa [rechartPullTest] using h1

theorem rechartPullTest_tsupport {r : Radial} (hc : Continuous r.W) (s : ℝ≥0) (v : DiskTest) :
    tsupport (rechartPullTest hc s v : ℂ → ℝ) = r.inv s '' tsupport (v : ℂ → ℝ) := by
  have hWs := contW hc s
  have hbij := RadGen.bijOn_radialInv hWs
  have hinv := RadGen.invOn_radial hWs
  have hopen := RadGen.isOpen_radialDomain hWs
  have hts_dom : tsupport (rechartPullTest hc s v : ℂ → ℝ) ⊆ r.dom s := by
    let U : Window := ⟨r.dom s, hopen⟩
    have hU : U ≤ dWin := by
      change r.dom s ⊆ (dWin : Set ℂ); rw [points_diskWin]
      exact fun _ hz => RadSew.radialDomain_subset_D hz
    have hbijg : IsConformalBijection (r.g s) U dWin := by
      refine ⟨(radialMap_conformal hWs).1, ?_⟩
      rw [points_diskWin]; exact (radialMap_conformal hWs).2
    have heq : (rechartPullTest hc s v : ℂ → ℝ) = (confCompTest hbijg v : ℂ → ℝ) :=
      funext (IGBlueprint.Lib.N4_7.asTest_apply hU (confCompTest hbijg v))
    rw [heq]; exact (confCompTest hbijg v).tsupport_subset
  ext z; constructor
  · intro hz
    have hzd : z ∈ r.dom s := hts_dom hz
    have hgz : r.g s z ∈ tsupport (v : ℂ → ℝ) := by
      by_contra hnot
      have hev := notMem_tsupport_iff_eventuallyEq.1 hnot
      have hcont_g : ContinuousAt (r.g s) z := (radialMap_conformal hWs).1.continuousAt (hopen.mem_nhds hzd)
      have hev_z : (rechartPullTest hc s v : ℂ → ℝ) =ᶠ[𝓝 z] 0 := by
        filter_upwards [hopen.mem_nhds hzd, hcont_g.eventually hev] with w hw1 hw2
        rw [rechartPullTest_apply, if_pos hw1, hw2]; rfl
      exact notMem_tsupport_iff_eventuallyEq.2 hev_z hz
    exact ⟨r.g s z, hgz, hinv.2 hzd⟩
  · rintro ⟨w, hw, rfl⟩
    have hwD : w ∈ D := by simpa [points_diskWin] using v.tsupport_subset hw
    rw [mem_closure_iff_nhds] at hw ⊢
    intro W hW
    have hcont_i : ContinuousAt (r.inv s) w :=
      (radialInv_differentiableOn hWs).continuousOn.continuousAt (RadGen.isOpen_D.mem_nhds hwD)
    obtain ⟨u, hu1, hu2⟩ := hw (r.inv s ⁻¹' W ∩ D) ((hcont_i.preimage_mem_nhds hW).inter (RadGen.isOpen_D.mem_nhds hwD))
    refine ⟨r.inv s u, hu1.1, ?_⟩
    intro h0
    rw [rechartPullTest_apply, if_pos (hbij.mapsTo hu1.2), hinv.1 hu1.2] at h0
    exact hu2 h0

theorem rechartPullTest_tsupport_subset_add_iff {r : Radial} (hc : Continuous r.W) (s t : ℝ≥0)
    (v : DiskTest) :
    tsupport (rechartPullTest hc s v : ℂ → ℝ) ⊆ r.dom (s + t) ↔
      tsupport (v : ℂ → ℝ) ⊆ (r.rest s).dom t := by
  have hWs := contW hc s
  rw [rechartPullTest_tsupport]
  constructor
  · intro hsub w hw
    have hwD : w ∈ D := by simpa [points_diskWin] using v.tsupport_subset hw
    have hmem := mem_radialDomain_add_iff.1 (hsub ⟨w, hw, rfl⟩)
    rwa [(RadGen.invOn_radial hWs).1 hwD] at hmem
  · rintro hsub _ ⟨w, hw, rfl⟩
    have hwD : w ∈ D := by simpa [points_diskWin] using v.tsupport_subset hw
    exact mem_radialDomain_add_iff.2 ⟨(RadGen.bijOn_radialInv hWs).mapsTo hwD,
      ((RadGen.invOn_radial hWs).1 hwD).symm ▸ hsub hw⟩

theorem dirPair_rechartPullTest {r : Radial} (hc : Continuous r.W) (s : ℝ≥0) (v₁ v₂ : DiskTest) :
    dirPair (points dWin) (rechartPullTest hc s v₁) (rechartPullTest hc s v₂) =
      dirPair (points dWin) v₁ v₂ := by
  have hWs := contW hc s
  let U : Window := ⟨r.dom s, RadGen.isOpen_radialDomain hWs⟩
  have hU : U ≤ dWin := by
    change r.dom s ⊆ (dWin : Set ℂ); rw [points_diskWin]
    exact fun _ hz => RadSew.radialDomain_subset_D hz
  have hbij : IsConformalBijection (r.g s) U dWin := by
    refine ⟨(radialMap_conformal hWs).1, ?_⟩
    rw [points_diskWin]; exact (radialMap_conformal hWs).2
  have heq (v : DiskTest) : (rechartPullTest hc s v : ℂ → ℝ) = (confCompTest hbij v : ℂ → ℝ) :=
    funext (IGBlueprint.Lib.N4_7.asTest_apply hU (confCompTest hbij v))
  have hen (f : ℂ → ℝ) (hf : tsupport f ⊆ r.dom s) :
      energy (points dWin) f = energy (points U) f := by
    rw [QuantumZipper.K3.energy_eq_of_tsupport_subset (hf.trans hU),
      QuantumZipper.K3.energy_eq_of_tsupport_subset hf]
  have hts1 : tsupport (rechartPullTest hc s v₁ : ℂ → ℝ) ⊆ r.dom s := by
    rw [heq v₁]; exact (confCompTest hbij v₁).tsupport_subset
  have hts2 : tsupport (rechartPullTest hc s v₂ : ℂ → ℝ) ⊆ r.dom s := by
    rw [heq v₂]; exact (confCompTest hbij v₂).tsupport_subset
  have hts12 : tsupport ((rechartPullTest hc s v₁ : ℂ → ℝ) + (rechartPullTest hc s v₂ : ℂ → ℝ)) ⊆ r.dom s :=
    (tsupport_add _ _).trans (union_subset hts1 hts2)
  have hdp : dirPair (points dWin) (rechartPullTest hc s v₁) (rechartPullTest hc s v₂) =
      dirPair (points U) (confCompTest hbij v₁) (confCompTest hbij v₂) := by
    unfold dirPair
    rw [hen _ hts12, hen _ hts1, hen _ hts2, heq v₁, heq v₂]
  rw [hdp, dirPair_confCompTest hbij v₁ v₂]

theorem orthonormalTests_rechartPullTest {r : Radial} (hc : Continuous r.W) (s : ℝ≥0)
    {n : ℕ} {v : Fin n → DiskTest} (hv : OrthonormalTests v) :
    OrthonormalTests (fun i => rechartPullTest hc s (v i)) :=
  fun i j => (dirPair_rechartPullTest hc s (v i) (v j)).trans (hv i j)

/-- Exact pushforward identity for `dirTest`:
`r.rechart ... h (dirTest v) = h (dirTest (rechartPullTest hc s v))`. -/
theorem rechart_dirTest_eq {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b C : ℝ)
    (s : ℝ≥0) (h : DiskField) (v : DiskTest) :
    r.rechart (a.strength q) (chi q) b s h (dirTest v) = h (dirTest (rechartPullTest hc s v)) := by
  obtain ⟨ψ, -, hψ_rech, -, -, -, hψ_read⟩ := exists_diskRechartTest_read hc a q b C s (dirTest v)
  rw [hψ_rech h, against_dirTest_eq_zero_of_harmonic (harmonic_diskRechartShift hc a q b s) v, add_zero]
  congr 1
  -- Show `ψ = dirTest (rechartPullTest hc s v)` pointwise via `confPushTest_dirTest`!
  have hWs := contW hc s
  let U : Window := ⟨r.dom s, RadGen.isOpen_radialDomain hWs⟩
  have hU : U ≤ dWin := by
    change r.dom s ⊆ (dWin : Set ℂ); rw [points_diskWin]
    exact fun _ hz => RadSew.radialDomain_subset_D hz
  have hbij_g : IsConformalBijection (r.g s) U dWin := by
    refine ⟨(radialMap_conformal hWs).1, ?_⟩
    rw [points_diskWin]; exact (radialMap_conformal hWs).2
  have hbij_i : IsConformalBijection (r.inv s) dWin U := by
    refine ⟨?_, ?_⟩
    · rw [points_diskWin]; exact radialInv_differentiableOn hWs
    · rw [points_diskWin]; exact RadGen.bijOn_radialInv hWs
  have hinv_eq : ∀ z ∈ (U : Set ℂ), Function.invFunOn (r.inv s) (dWin : Set ℂ) z = r.g s z := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hbij_i.2.surjOn hz
    have h1 := hbij_i.2.injOn.leftInvOn_invFunOn hx
    exact h1.trans ((RadGen.invOn_radial hWs).1 (points_diskWin ▸ hx)).symm
  have hpush_dir : ∀ z, ψ z = (confPushTest hbij_i (dirTest v)) z := fun z => by
    rw [hψ_read z]
    by_cases hz : z ∈ (U : Set ℂ)
    · rw [if_pos hz]
      change _ = SmallGammaGeodesics.CC.confPullFun (Function.invFunOn (r.inv s) (dWin : Set ℂ)) U (dirTest v) z
      rw [SmallGammaGeodesics.CC.confPullFun_of_mem hz]
      have hev : Function.invFunOn (r.inv s) (dWin : Set ℂ) =ᶠ[𝓝 z] r.g s :=
        Filter.mem_of_superset (U.isOpen.mem_nhds hz) hinv_eq
      rw [hev.deriv_eq, hinv_eq z hz]
    · rw [if_neg hz]
      exact (image_eq_zero_of_notMem_tsupport fun hm => hz ((confPushTest hbij_i (dirTest v)).tsupport_subset hm)).symm
  have hcomp_eq : confCompTest hbij_i (confCompTest hbij_g v) = v := by
    ext w
    by_cases hw : w ∈ (dWin : Set ℂ)
    · rw [confCompTest_apply_of_mem hbij_i _ hw,
        confCompTest_apply_of_mem hbij_g v (hbij_i.2.mapsTo hw),
        (RadGen.invOn_radial hWs).1 (points_diskWin ▸ hw)]
    · rw [image_eq_zero_of_notMem_tsupport (fun hm => hw ((confCompTest hbij_i _).tsupport_subset hm)),
        image_eq_zero_of_notMem_tsupport (fun hm => hw (v.tsupport_subset hm))]
  have hdir_push := confPushTest_dirTest hbij_i (confCompTest hbij_g v)
  rw [hcomp_eq] at hdir_push
  -- `dirTest (confCompTest hbij_g v) = dirTest (rechartPullTest hc s v)` pointwise!
  ext z
  rw [hpush_dir z, hdir_push, dirTest_apply, dirTest_apply]
  have heq_f : (confCompTest hbij_g v : ℂ → ℝ) = (rechartPullTest hc s v : ℂ → ℝ) :=
    (funext (IGBlueprint.Lib.N4_7.asTest_apply hU (confCompTest hbij_g v))).symm
  rw [heq_f]

/-- **Exact rechart invariance of `coefficients`**. -/
theorem rechart_coefficients_eq {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b C : ℝ)
    (s : ℝ≥0) {n : ℕ} (v : Fin n → DiskTest) (h : DiskField) (i : Fin n) :
    coefficients v ((r.atCut a s).harmonic q C) (r.rechart (a.strength q) (chi q) b s h) i =
      coefficients (fun j => rechartPullTest hc s (v j)) (a.harmonic q C) h i := by
  have hm1 : Harmonic (points dWin) ((r.atCut a s).harmonic q C) := by
    rw [points_diskWin]; exact N21_1.harmonic_harmonic (r.atCut a s) q C
  have hm2 : Harmonic (points dWin) (a.harmonic q C) := by
    rw [points_diskWin]; exact N21_1.harmonic_harmonic a q C
  rw [coefficients_disk_eq hm1, coefficients_disk_eq hm2]
  exact rechart_dirTest_eq hc a q b C s h (v i)

/-- **Exact rechart invariance of `remainder`**:
`remainder v ((r.atCut a s).harmonic q C) (r.rechart ... h) = r.rechart ... (remainder (rechartPullTest ∘ v) (a.harmonic q C) h)`. -/
theorem rechart_remainder_eq {r : Radial} (hc : Continuous r.W) (a : CircleWord) (q b C : ℝ)
    (s : ℝ≥0) {n : ℕ} (v : Fin n → DiskTest) (h : DiskField) :
    remainder v ((r.atCut a s).harmonic q C) (r.rechart (a.strength q) (chi q) b s h) =
      r.rechart (a.strength q) (chi q) b s
        (remainder (fun j => rechartPullTest hc s (v j)) (a.harmonic q C) h) := by
  ext φ
  obtain ⟨ψ, -, hψ_rech, -, -, -, hψ_read⟩ := exists_diskRechartTest_read hc a q b C s φ
  simp only [remainder, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hψ_rech h, hψ_rech (h - ∑ i, coefficients (fun j => rechartPullTest hc s (v j)) (a.harmonic q C) h i •
    regular dWin (rechartPullTest hc s (v i) : ℂ → ℝ))]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, rechart_coefficients_eq hc a q b C s v h]
  have hreg_eq (i : Fin n) :
      regular dWin (v i : ℂ → ℝ) φ = regular dWin (rechartPullTest hc s (v i) : ℂ → ℝ) ψ := by
    have hloc1 : LocallyIntegrableOn (v i : ℂ → ℝ) (points dWin) :=
      (v i).continuous.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet
    have hloc2 : LocallyIntegrableOn (rechartPullTest hc s (v i) : ℂ → ℝ) (points dWin) :=
      (rechartPullTest hc s (v i)).continuous.continuousOn.locallyIntegrableOn dWin.isOpen.measurableSet
    rw [N25_2.regular_apply hloc1, N25_2.regular_apply hloc2]
    have hWs := contW hc s
    let U : Window := ⟨r.dom s, RadGen.isOpen_radialDomain hWs⟩
    have hbij_i : IsConformalBijection (r.inv s) dWin U := by
      refine ⟨?_, ?_⟩
      · rw [points_diskWin]; exact radialInv_differentiableOn hWs
      · rw [points_diskWin]; exact RadGen.bijOn_radialInv hWs
    have hpush_eq : ∀ z, ψ z = confPushTest hbij_i φ z := fun z => by
      rw [hψ_read z]
      by_cases hz : z ∈ (U : Set ℂ)
      · rw [if_pos hz]
        change _ = SmallGammaGeodesics.CC.confPullFun (Function.invFunOn (r.inv s) (dWin : Set ℂ)) U φ z
        rw [SmallGammaGeodesics.CC.confPullFun_of_mem hz]
        have hinv_eq : ∀ u ∈ (U : Set ℂ), Function.invFunOn (r.inv s) (dWin : Set ℂ) u = r.g s u := fun u hu => by
          obtain ⟨x, hx, rfl⟩ := hbij_i.2.surjOn hu
          exact (hbij_i.2.injOn.leftInvOn_invFunOn hx).trans ((RadGen.invOn_radial hWs).1 (points_diskWin ▸ hx)).symm
        have hev : Function.invFunOn (r.inv s) (dWin : Set ℂ) =ᶠ[𝓝 z] r.g s :=
          Filter.mem_of_superset (U.isOpen.mem_nhds hz) hinv_eq
        rw [hev.deriv_eq, hinv_eq z hz]
      · rw [if_neg hz]
        exact (image_eq_zero_of_notMem_tsupport fun hm => hz ((confPushTest hbij_i φ).tsupport_subset hm)).symm
    have hchg := integral_mul_confPushTest hbij_i φ (rechartPullTest hc s (v i) : ℂ → ℝ)
    calc ∫ z, v i z * φ z
        = ∫ z, rechartPullTest hc s (v i) (r.inv s z) * φ z := by
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          by_cases hz : z ∈ D
          · rw [rechartPullTest_apply, if_pos ((RadGen.bijOn_radialInv hWs).mapsTo hz),
              (RadGen.invOn_radial hWs).1 hz]
          · have h0 : φ z = 0 := φ.zero_on_compl (by rwa [points_diskWin])
            simp [h0]
      _ = ∫ z, rechartPullTest hc s (v i) z * confPushTest hbij_i φ z := hchg.symm
      _ = ∫ z, rechartPullTest hc s (v i) z * ψ z :=
          integral_congr_ae (ae_of_all _ fun z => by rw [hpush_eq z])
  simp_rw [hreg_eq]
  ring

/-! ### Disk `setIntegral_cis_eq_disk` and reusable Dynkin π-λ wrapper `projectionTest_of_setIntegral_cis` -/

/-- Countable generating rational test family on `dWin` (Cayley pushforward of `N2_2Integrand.ratTest`). -/
def diskRatTest (p : N2_2Integrand.RatIdx) : DiskTest :=
  confPushTest isConformalBijection_cayley (N2_2Integrand.ratTest p)

/-- Disk version of `N2_2Integrand.setIntegral_cis_eq` via Cayley `distPullback`. -/
theorem setIntegral_cis_eq_disk {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {R : Ω → DiskField} (hR : Measurable R) {θ : Ω → ℝ} (hθ : Measurable θ) {c : ℝ} (hc : 0 ≤ c)
    (hp : ∀ p : N2_2Integrand.RatIdx,
      ∫ ω, cis (θ ω) * cis (R ω (diskRatTest p)) ∂μ = (c : ℂ) * ∫ ω, cis (R ω (diskRatTest p)) ∂μ)
    (hm : ∀ p : N2_2Integrand.RatIdx,
      ∫ ω, cis (-θ ω) * cis (R ω (diskRatTest p)) ∂μ = (c : ℂ) * ∫ ω, cis (R ω (diskRatTest p)) ∂μ)
    {C : Set DiskField} (hC : MeasurableSet C) :
    ∫ ω in R ⁻¹' C, cis (θ ω) ∂μ = (c : ℂ) * μ.real (R ⁻¹' C) := by
  let hφ := isConformalBijection_cayley
  let ψinv : ℂ → ℂ := Function.invFunOn QuantumZipper.CA.cayley (hWin : Set ℂ)
  have hφinv : IsConformalBijection ψinv dWin hWin :=
    SupercriticalConformalCovariance.Reversal.inverse_conformal hφ
  have hleft_inv : ∀ T : DiskField, distPullback hφinv (distPullback hφ T) = T := fun T => by
    ext ξ
    rw [distPullback_apply, distPullback_apply]
    congr 1; ext y
    by_cases hy : y ∈ (dWin : Set ℂ)
    · obtain ⟨z, hz, rfl⟩ := hφ.2.surjOn hy
      have hz1 : ψinv (QuantumZipper.CA.cayley z) = z := hφ.2.injOn.leftInvOn_invFunOn hz
      have hφ1 : Function.invFunOn ψinv (dWin : Set ℂ) z = QuantumZipper.CA.cayley z := by
        have := hφinv.2.injOn.leftInvOn_invFunOn hy; rwa [hz1] at this
      have hmul2 : ‖deriv (Function.invFunOn ψinv (dWin : Set ℂ)) z‖ ^ 2 * ‖deriv ψinv (QuantumZipper.CA.cayley z)‖ ^ 2 = 1 := by
        have hm := congrArg norm (SupercriticalConformalCovariance.Reversal.inverse_deriv_mul hφinv hy)
        rw [hz1, norm_mul, norm_one] at hm; rw [← mul_pow, hm, one_pow]
      change SmallGammaGeodesics.CC.confPullFun ψinv dWin (confPushTest hφinv ξ) (QuantumZipper.CA.cayley z) = ξ (QuantumZipper.CA.cayley z)
      rw [SmallGammaGeodesics.CC.confPullFun_of_mem hy, hz1]
      change ‖deriv ψinv (QuantumZipper.CA.cayley z)‖ ^ 2 *
        SmallGammaGeodesics.CC.confPullFun (Function.invFunOn ψinv (dWin : Set ℂ)) hWin ξ z = ξ (QuantumZipper.CA.cayley z)
      rw [SmallGammaGeodesics.CC.confPullFun_of_mem hz, hφ1, ← mul_assoc, mul_comm (‖deriv ψinv _‖ ^ 2), hmul2, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy ((confPushTest hφ _).tsupport_subset h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (ξ.tsupport_subset h))]
  let R' : Ω → HField := fun ω => distPullback hφ (R ω)
  have hR' : Measurable R' := (measurable_distPullback hφ).comp hR
  let C' : Set HField := distPullback hφinv ⁻¹' C
  have hC' : MeasurableSet C' := (measurable_distPullback hφinv) hC
  have hpre : R' ⁻¹' C' = R ⁻¹' C := by
    ext ω; simp only [mem_preimage, C', R', hleft_inv]
  have hcis (t : ℝ) : cis t = cexp ((t : ℂ) * I) := rfl
  have hcis' (t : ℝ) : cis t = cexp (I * (t : ℂ)) := by unfold cis; rw [mul_comm]
  have hkey := N2_2Integrand.setIntegral_cis_eq (μ := μ) hR' hθ hc
    (fun p => by
      have hp' := hp p
      simpa only [R', distPullback_apply, diskRatTest, hcis, hcis'] using hp')
    (fun p => by
      have hm' := hm p
      simpa only [R', distPullback_apply, diskRatTest, hcis, hcis'] using hm')
    hC'
  rwa [hpre] at hkey

/-- Reusable Dynkin π-λ wrapper: if on a `G`-measurable event `E`, the joint characteristic integrals
of `±∑ uᵢ coeffᵢ` with `remainder v m ∘ h` tested at every `diskRatTest p` factorize over every
`B ∈ G`, then `condExp (G ⊔ observed (remainder v m ∘ h)) P (cis (∑ uᵢ coeffᵢ)) = charGaussian 0 (∑ uᵢ²)`
holds `P`-a.e. on `E`. -/
theorem condExp_projection_of_setIntegral_cis {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ)
    {h : Ω → DiskField} (hh : Measurable h) {m : ℂ → ℝ} (hm : Harmonic (points dWin) m)
    {n : ℕ} (v : Fin n → DiskTest) (u : Fin n → ℝ) {E : Set Ω} (hE : MeasurableSet[G] E)
    (hInt : ∀ B, MeasurableSet[G] B → ∀ (sgn : Bool) (p : N2_2Integrand.RatIdx),
      ∫ ω in B ∩ E,
        cis ((if sgn then (1 : ℝ) else -1) * (∑ i, u i * coefficients v m (h ω) i)) *
          cis (remainder v m (h ω) (diskRatTest p)) ∂P =
      charGaussian 0 (∑ i, u i ^ 2) *
        ∫ ω in B ∩ E, cis (remainder v m (h ω) (diskRatTest p)) ∂P) :
    ∀ᵐ ω ∂P, ω ∈ E →
      condExp (G ⊔ observed (remainder v m ∘ h)) P
        (fun ω => cis (∑ i, u i * coefficients v m (h ω) i)) ω =
      charGaussian 0 (∑ i, u i ^ 2) := by
  let R : Ω → DiskField := remainder v m ∘ h
  let θ : Ω → ℝ := fun ω => ∑ i, u i * coefficients v m (h ω) i
  let c : ℝ := Real.exp (-(∑ i, u i ^ 2) / 2)
  have hc_eq : (c : ℂ) = charGaussian 0 (∑ i, u i ^ 2) := by
    unfold charGaussian; simp only [c, Complex.ofReal_exp]; congr 1; push_cast; ring
  have hc0 : 0 ≤ c := Real.exp_nonneg _
  have hcm (i : Fin n) : Measurable fun ω => coefficients v m (h ω) i := by
    simp_rw [coefficients_disk_eq hm]
    exact (N25_2.measurable_eval (dirTest (v i))).comp hh
  have hθm : Measurable θ := Finset.measurable_sum _ fun i _ => (hcm i).const_mul _
  have hRm : Measurable R := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    have heq : (fun ω => R ω φ) = fun ω => h ω φ - ∑ i, coefficients v m (h ω) i * regular dWin (v i : ℂ → ℝ) φ := by
      funext ω; simp [R, remainder, ContinuousLinearMap.coe_sum', Finset.sum_apply]
    rw [heq]
    exact ((N25_2.measurable_eval φ).comp hh).sub
      (Finset.measurable_sum _ fun i _ => (hcm i).mul_const _)
  have hJ : G ⊔ observed R ≤ mΩ := sup_le hG hRm.comap_le
  have hbasic : ∀ B C, MeasurableSet[G] B → MeasurableSet C →
      ∫ ω in (B ∩ R ⁻¹' C) ∩ E, (cis (θ ω) - (c : ℂ)) ∂P = 0 := by
    intro B C hB hC
    have hBE : MeasurableSet[G] (B ∩ E) := hB.inter hE
    have hkey := setIntegral_cis_eq_disk (μ := P.restrict (B ∩ E)) hRm hθm hc0
      (fun p => by
        have h1 := hInt B hB true p
        simpa only [θ, R, Function.comp_apply, ite_true, one_mul, ← hc_eq] using h1)
      (fun p => by
        have h1 := hInt B hB false p
        simpa only [θ, R, Function.comp_apply, Bool.false_eq_true, ite_false, neg_one_mul, ← hc_eq] using h1)
      hC
    have hset : (B ∩ R ⁻¹' C) ∩ E = R ⁻¹' C ∩ (B ∩ E) := by ext ω; simp only [mem_inter_iff]; tauto
    rw [hset, ← Measure.restrict_restrict (hRm hC), integral_sub, hkey, setIntegral_const]
    · rw [Complex.real_smul]; ring
    · exact (N2_2Integrand.integrable_cexp_I hθm).restrict
    · exact integrable_const _
  have hint : Integrable (fun ω => cis (θ ω) - (c : ℂ)) P :=
    (N2_2Integrand.integrable_cexp_I hθm).sub (integrable_const _)
  have hclaim : ∀ A, MeasurableSet[G ⊔ observed R] A →
      ∫ ω in A ∩ E, (cis (θ ω) - (c : ℂ)) ∂P = 0 := by
    have hgen : G ⊔ observed R = MeasurableSpace.generateFrom
        {A | ∃ B C, MeasurableSet[G] B ∧ MeasurableSet C ∧ A = B ∩ R ⁻¹' C} := by
      refine le_antisymm (sup_le (fun B hB => ?_) (fun A hA => ?_)) (MeasurableSpace.generateFrom_le ?_)
      · exact MeasurableSpace.measurableSet_generateFrom ⟨B, univ, hB, MeasurableSet.univ, by simp⟩
      · obtain ⟨C, hC, rfl⟩ := hA
        exact MeasurableSpace.measurableSet_generateFrom ⟨univ, C, MeasurableSet.univ, hC, by simp⟩
      · rintro _ ⟨B, C, hB, hC, rfl⟩
        exact (le_sup_left (a := G) _ hB).inter (le_sup_right (b := observed R) _ ⟨C, hC, rfl⟩)
    have hpi : IsPiSystem {A | ∃ B C, MeasurableSet[G] B ∧ MeasurableSet C ∧ A = B ∩ R ⁻¹' C} := by
      rintro _ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ _ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
      exact ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, by ext ω; simp only [mem_inter_iff, mem_preimage]; tauto⟩
    have hE0 : ∫ ω in E, (cis (θ ω) - (c : ℂ)) ∂P = 0 := by
      simpa using hbasic univ univ MeasurableSet.univ MeasurableSet.univ
    intro A hA
    refine MeasurableSpace.induction_on_inter (m := G ⊔ observed R)
      (C := fun A _ => ∫ ω in A ∩ E, (cis (θ ω) - (c : ℂ)) ∂P = 0) hgen hpi ?_ ?_ ?_ ?_ A hA
    · simp
    · rintro _ ⟨B, C, hB, hC, rfl⟩; exact hbasic B C hB hC
    · intro t ht h0
      have htm : MeasurableSet t := hJ _ ht
      have h1 := integral_inter_add_sdiff (μ := P) (s := E) (f := fun ω => cis (θ ω) - (c : ℂ)) htm hint.integrableOn
      rw [inter_comm E t, h0, zero_add, hE0] at h1
      rw [show tᶜ ∩ E = E \ t by ext ω; simp [and_comm]]
      exact h1
    · intro f hdisj hfm hf
      have hfm' : ∀ i, MeasurableSet (f i ∩ E) := fun i => (hJ _ (hfm i)).inter (hG _ hE)
      rw [iUnion_inter, integral_iUnion hfm' (fun i j hij => (hdisj hij).mono inter_subset_left inter_subset_left)
        hint.integrableOn]
      simp [hf]
  have hEJ : MeasurableSet[G ⊔ observed R] E := le_sup_left (a := G) _ hE
  have hg0 : (0 : Ω → ℂ) =ᵐ[P] condExp (G ⊔ observed R) P (E.indicator fun ω => cis (θ ω) - (c : ℂ)) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hJ (hint.indicator (hG _ hE))
      (fun _ _ _ => integrableOn_zero) (fun A hA _ => ?_) aestronglyMeasurable_zero
    rw [setIntegral_indicator (hG _ hE), hclaim A hA]; simp
  have hind := condExp_indicator (m := G ⊔ observed R) hint hEJ
  have hsub := condExp_sub (m := G ⊔ observed R) (N2_2Integrand.integrable_cexp_I (μ := P) hθm) (integrable_const (c : ℂ))
  rw [condExp_const hJ] at hsub
  filter_upwards [hg0, hind, hsub] with ω h0 hi hs hωE
  rw [hi, indicator_of_mem hωE, Pi.zero_apply] at h0
  have h0' : (0 : ℂ) = condExp (G ⊔ observed R) P (fun ω => cis (θ ω)) ω - (c : ℂ) := h0.trans hs
  exact (sub_eq_zero.1 h0'.symm).trans hc_eq

/-! ### Pointwise Borel code for `rechartPullTest` -/

/-- Explicit pointwise Borel code for `rechartPullTest hc s v` from the observed past driver code. -/
def rechartPullTestCode (v : DiskTest) (p : InteractingSLE.Sec2.Assembly.PCode × ℝ≥0) (z : ℂ) : ℝ :=
  if z ∈ radialDomain (decodeAngle p.1) p.2 then v (diskMapRead (p.1, p.2, z)) else 0

theorem measurable_rechartPullTestCode (v : DiskTest) (z : ℂ) :
    Measurable fun p : InteractingSLE.Sec2.Assembly.PCode × ℝ≥0 => rechartPullTestCode v p z :=
  Measurable.ite ((measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) measurableSet_diskSurvives)
    (v.continuous.measurable.comp (measurable_diskMapRead.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))))
    measurable_const

theorem rechartPullTestCode_eq_past {r : Radial} (hc : Continuous r.W) (s : ℝ≥0)
    (v : DiskTest) (z : ℂ) :
    rechartPullTestCode v ((encodePast r s).1, s) z = rechartPullTest hc s v z := by
  have hw : EqOn (decodeAngle (encodePast r s).1) r.W (Iic s) := fun u hu => by
    change decodeAngle (InteractingSLE.Sec2.Assembly.enc (fun w => r.W (min s w))) u = r.W u
    rw [decodeAngle_enc (hc.comp (continuous_const.min continuous_id))]
    change r.W (min s u) = r.W u
    rw [min_eq_right hu]
  have hDom : z ∈ radialDomain (decodeAngle (encodePast r s).1) s ↔ z ∈ r.dom s :=
    ⟨fun ⟨y, hy⟩ => ⟨y, (diskSol_congr_driver hw).1 hy⟩,
     fun ⟨y, hy⟩ => ⟨y, (diskSol_congr_driver hw).2 hy⟩⟩
  rw [rechartPullTest_apply]
  unfold rechartPullTestCode
  by_cases hz : z ∈ r.dom s
  · rw [if_pos (hDom.2 hz), if_pos hz]
    obtain ⟨y, hy⟩ := hz
    have hh := (diskSol_congr_driver hw).2 hy
    change v (if z ∈ radialDomain (decodeAngle (encodePast r s).1) s then radialMap _ s z else 0) = v (r.g s z)
    rw [if_pos ⟨y, hh⟩, radialMap_eq hh, radialMap_eq hy]
  · rw [if_neg (fun h => hz (hDom.1 h)), if_neg hz]

/-- Two radial paths with identical continuous drivers on `[0, s]` produce the exact same
`rechart` operator on every `h : DiskField`. -/
theorem rechart_eq_of_eqOn_Iic {r₁ r₂ : Radial} (hc₁ : Continuous r₁.W) (hc₂ : Continuous r₂.W)
    (a : CircleWord) (q b C : ℝ) {s : ℝ≥0} (hWeq : EqOn r₁.W r₂.W (Iic s)) (h : DiskField) :
    r₁.rechart (a.strength q) (chi q) b s h = r₂.rechart (a.strength q) (chi q) b s h := by
  have hWs1 := contW hc₁ s
  have hWs2 := contW hc₂ s
  have hinv_eq : EqOn (r₁.inv s) (r₂.inv s) D := fun w hw => by
    have hw1 : ‖w‖ < 1 := by rwa [D, Metric.mem_ball, dist_zero_right] at hw
    have hst := N20_1T.radialInv_stable hWs1 hWs2 hw1 le_rfl le_rfl (ε := 0)
      (fun u hu => by rw [hWeq (Real.toNNReal_le_iff_le_coe.2 hu.2)]; simp)
    simp only [mul_zero, gronwallBound_ε0, sub_self, norm_zero, zero_mul] at hst
    exact sub_eq_zero.1 (norm_le_zero_iff.1 hst)
  have hdom_eq : r₁.dom s = r₂.dom s := by
    ext z; exact ⟨fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver hWeq).1 hγ⟩,
      fun ⟨γ, hγ⟩ => ⟨γ, (diskSol_congr_driver hWeq).2 hγ⟩⟩
  have hg_eq : EqOn (r₁.g s) (r₂.g s) (r₁.dom s) := fun z hz => by
    obtain ⟨γ, hγ⟩ := hz
    exact (radialMap_eq hγ).trans (radialMap_eq ((diskSol_congr_driver hWeq).1 hγ)).symm
  have hderiv_inv_eq (w : ℂ) (hw : w ∈ D) : deriv (r₁.inv s) w = deriv (r₂.inv s) w :=
    (Filter.mem_of_superset (RadGen.isOpen_D.mem_nhds hw) hinv_eq).deriv_eq
  have hlr_eq (w : ℂ) (hw : w ∈ D) :
      logRatio D (r₁.inv s) (-(s : ℝ)) w = logRatio D (r₂.inv s) (-(s : ℝ)) w := by
    obtain ⟨hl1, hl10, hl1e⟩ := logRatio_radialInv hWs1
    obtain ⟨hl2, hl20, hl2e⟩ := logRatio_radialInv hWs2
    exact eq_of_exp_eq_on_D hl1.continuousOn hl2.continuousOn (fun z hz => by
        by_cases hz0 : z = 0
        · subst hz0; rw [hl10, hl20]
        · have h1 := hl1e z hz; have h2 := hl2e z hz; rw [hinv_eq hz] at h1
          exact mul_left_cancel₀ hz0 (h1.symm.trans h2)) (by rw [hl10, hl20]) w hw
  have hld_eq (w : ℂ) (hw : w ∈ D) :
      logDeriv D (r₁.inv s) (-(s : ℝ)) w = logDeriv D (r₂.inv s) (-(s : ℝ)) w := by
    obtain ⟨hd1, hd10, hd1e⟩ := radialInv_logDeriv_spec hWs1
    obtain ⟨hd2, hd20, hd2e⟩ := radialInv_logDeriv_spec hWs2
    exact eq_of_exp_eq_on_D hd1.continuousOn hd2.continuousOn
      (fun z hz => by rw [hd1e z hz, hd2e z hz, hderiv_inv_eq z hz]) (by rw [hd10, hd20]) w hw
  ext φ
  obtain ⟨ψ₁, -, hψ₁, -, -, -, hread₁⟩ := exists_diskRechartTest_read hc₁ a q b C s φ
  obtain ⟨ψ₂, -, hψ₂, -, -, -, hread₂⟩ := exists_diskRechartTest_read hc₂ a q b C s φ
  have hψ_eq : ψ₁ = ψ₂ := by
    ext z
    rw [hread₁ z, hread₂ z]
    by_cases hz : z ∈ r₁.dom s
    · have hz2 : z ∈ r₂.dom s := hdom_eq ▸ hz
      have hderiv_g : deriv (r₁.g s) z = deriv (r₂.g s) z :=
        (Filter.mem_of_superset ((RadGen.isOpen_radialDomain hWs1).mem_nhds hz) hg_eq).deriv_eq
      rw [if_pos hz, if_pos hz2, hderiv_g, hg_eq hz]
    · have hz2 : z ∉ r₂.dom s := by rwa [← hdom_eq]
      rw [if_neg hz, if_neg hz2]
  rw [hψ₁ h, hψ₂ h, hψ_eq]
  congr 1
  unfold against
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ D
  · unfold diskRechartShift; rw [hlr_eq w hw, hld_eq w hw]
  · have hφ0 : φ w = 0 := φ.zero_on_compl (by rwa [points_diskWin])
    simp [hφ0]

end IGBlueprint.Lib.N24_2
