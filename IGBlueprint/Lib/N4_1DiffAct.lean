import IGBlueprint.Lib.N4_1DiffEv

/-! # Node 4.1, fact 5: the active mean at a protected stop of an evolution without a field

The moments of the tested active mean and of the integral at a protected stop (`prot_cmT_eq` is in
`N4_1DiffAct2`). The declarations are those of `N2_2Act5` to `N2_2Act8` with the signed coupling replaced by `Ev`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  IGBlueprint.Lib.N2_2Integrand QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}

/-- **The Poisson factor is jointly measurable in time, point and sample.** -/
theorem measurable_pkW_joint (hC : Ev q w P F X B) :
    Measurable fun p : ℝ × (ℂ × Ω) => pkW (drvW X) (drvζ X) (goodSet P X) p.1 p.2 := by
  have hk : ∀ k : ℕ, Measurable fun p : ℝ × (ℂ × Ω) =>
      pkClamp (drvW X) (drvζ X) (goodSet P X) (k : ℝ≥0) p.1 p.2 := fun k =>
    (measurable_pkW_clamp (contOn_goodSet hC) (adaptedBefore_drv hC) (measurableSet_goodSet hC)
      (k : ℝ≥0)).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono
        (prod_mono_right _ ((filt F P).le _)))) le_rfl
  refine measurable_of_tendsto_metrizable hk (tendsto_pi_nhds.2 fun p => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop ⌈p.1⌉₊] with k hk
  have hpk : p.1 ≤ ((k : ℝ≥0) : ℝ) := by
    simp only [NNReal.coe_natCast]
    exact (Nat.le_ceil p.1).trans (by exact_mod_cast hk)
  simp only [pkClamp, min_eq_left hpk]

section Prot

variable {ψ : HTest} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ}

theorem measurable_thetaZ (hC : Ev q w P F X B) (z : ℂ) (ω : Ω) :
    Measurable (thetaZ P X σ G z ω) := by
  have hpk : Measurable fun u : ℝ => pkW (drvW X) (drvζ X) (goodSet P X) u (z, ω) :=
    (measurable_pkW_joint hC).comp (measurable_id.prodMk measurable_const)
  by_cases hω : ω ∈ G
  · unfold thetaZ
    simp only [hω, true_and]
    exact Measurable.ite (measurableSet_lt ENNReal.measurable_ofReal measurable_const) hpk
      measurable_const
  · unfold thetaZ
    simp only [hω, false_and, ite_false]
    exact measurable_const

/-- The tested Green energy of `θ_z` before `σ` is bounded. -/
theorem prot_setIntegral_thetaZ_sq_le (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : Ev q w P F X B) {z : ℂ} (hz : z ∈ tsupport ψ) (ω : Ω) :
    ∫ u in below (stopE σ) ω ∩ Ioi 0, thetaZ P X σ G z ω u ^ 2 ≤ (2 / δ) ^ 2 * max N 0 := by
  by_cases hω : ω ∈ G
  · have hN : (σ ω : ℝ) ≤ max N 0 := ((hp.good ω hω).2.2.2.1).trans (le_max_left _ _)
    have hS := volume_below_ne_top σ ω
    have hint : IntegrableOn (fun u => thetaZ P X σ G z ω u ^ 2) (below (stopE σ) ω ∩ Ioi 0) :=
      integrableOn_of_abs_le ((measurable_thetaZ hC z ω).pow_const 2) hS (C := (2 / δ) ^ 2)
        fun u => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hp.abs_thetaZ_le hz ω u) 2
    calc ∫ u in below (stopE σ) ω ∩ Ioi 0, thetaZ P X σ G z ω u ^ 2
        ≤ ∫ u in below (stopE σ) ω ∩ Ioi 0, (2 / δ) ^ 2 := by
          refine setIntegral_mono hint (integrableOn_const hS) fun u => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hp.abs_thetaZ_le hz ω u) 2
      _ = (2 / δ) ^ 2 * volume.real (below (stopE σ) ω ∩ Ioi 0) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ (2 / δ) ^ 2 * max N 0 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine (measureReal_mono (below_inter_Ioi_subset σ ω) measure_Ioc_lt_top.ne).trans ?_
          rw [Real.volume_real_Ioc, sub_zero, max_eq_left (σ ω).coe_nonneg]
          exact hN
  · have e : ∀ u, thetaZ P X σ G z ω u = 0 := fun u => by simp [thetaZ, hω]
    simp only [e]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    exact mul_nonneg (sq_nonneg _) (le_max_right _ _)

/-- **The pairing of the mean at a point with the limit `I_σ(ψ)`.** -/
theorem prot_integral_mean_mul_ilimF (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : Ev q w P F X B) (hq : 0 < q) {z : ℂ} (hz : z ∈ tsupport ψ) :
    ∫ ω, couplingMean q (fun s : ℝ => drvW X s.toNNReal ω) ((σ ω : ℝ≥0) : ℝ)
        (uExt q w X ω (σ ω)) z * ilimF hC hp.stopE_stop ψ ω ∂P =
      ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0, integrand P X ψ ω u * thetaZ P X σ G z ω u) ∂P := by
  have : IsProbabilityMeasure P := hC.1
  have hzH : 0 < z.im := ψ.tsupport_subset hz
  have hσp : ∀ᵐ ω ∂P, ((σ ω : ℝ≥0) : ℝ≥0∞) < drvζ X ω ∧
      (∃ u, IsForwardSol (rpath (drvW X · ω)) z (σ ω) u) ∧
      δ ≤ (fwdMap (rpath (drvW X · ω)) (σ ω) z).im ∧ (σ ω : ℝ) ≤ N ∧
      ∀ s ≤ σ ω, |drvW X s ω| ≤ R ∧ |B s ω| ≤ R ∧ (∀ i, |drvL w X i s ω| ≤ R) ∧
        ∀ i, |drvR w X i s ω| ≤ R := by
    filter_upwards [hp.ae_mem] with ω hω
    obtain ⟨-, -, hσζ, hN, hR, hK⟩ := hp.good ω hω
    exact ⟨hσζ, (hK z hz).1, (hK z hz).2, hN, hR⟩
  obtain ⟨M, hM, hMae⟩ := exists_martingale_couplingMean_usualAugmentation (evol hC) hq hzH hp.stop
    hp.pos hσp (uExt q w X) (uExt_spec q w X)
  obtain ⟨M2, hM2, hM2ae⟩ := exists_martingale_couplingMean_mul_B_usualAugmentation (evol hC) hq hzH
    hp.stop hp.pos hσp (uExt q w X) (uExt_spec q w X)
  obtain ⟨C, hCb⟩ := exists_abs_meanVal_le (φ := ψ) ψ.tsupport_subset ψ.hasCompactSupport hp.pos
    (κ := q) (ρL := w.ρL) (ρR := w.ρR) (W := drvW X) (VL := drvL w X) (VR := drvR w X) (B := B)
    (ζ := drvζ X) (xL := w.xL) (xR := w.xR) (σ := σ) (R := R) (N := N)
  have hmeanG : ∀ ω ∈ G, ∀ t : ℝ≥0, |couplingMean q (fun s : ℝ => drvW X s.toNNReal ω)
      ((min t (σ ω) : ℝ≥0) : ℝ) (uExt q w X ω (min t (σ ω))) z| ≤ C := fun ω hω t => by
    rw [(hp.good ω hω).couplingMean_eq_meanVal ψ.tsupport_subset hz (min_le_right _ _)
      (uExt_spec q w X ω _)]
    exact hCb ω (hp.good ω hω) z hz _ (min_le_right _ _)
  have hMC : ∀ r, ∀ᵐ ω ∂P, |M r ω| ≤ C := fun r => by
    filter_upwards [hMae, hp.ae_mem] with ω h1 h2
    rw [h1 r]; exact hmeanG ω h2 r
  set N' : ℝ≥0 := N.toNNReal with hN'
  have hσN : ∀ ω ∈ G, σ ω ≤ N' := fun ω hω =>
    NNReal.le_toNNReal_of_coe_le (hp.good ω hω).2.2.2.1
  have hMN : ∀ T, N' ≤ T → M T =ᵐ[P] M N' := fun T hT => by
    filter_upwards [hMae, hp.ae_mem] with ω h1 h2
    rw [h1 T, h1 N', min_eq_right ((hσN ω h2).trans hT), min_eq_right (hσN ω h2)]
  set Y := stoppedProcess (noiseC P B) (stopE σ) with hYdef
  have hY : IsSqMart (filt F P) P Y (clockA (stopE σ)) := isSqMart_noiseC hC hp.stopE_stop
  have hrel : ∀ r, ∀ᵐ ω ∂P, M2 r ω = M r ω * Y r ω - driftT (thetaZ P X σ G z) (stopE σ) r ω :=
    fun r => by
      filter_upwards [hMae, hM2ae, hp.ae_mem] with ω h1 h2 h3
      rw [h2 r, h1 r, hYdef, stoppedNoise_eq (hp.sub h3).2, hp.driftT_thetaZ_eq hz h3]
  have hcross : HasCross (filt F P) P (M N') Y (thetaZ P X σ G z) (stopE σ) :=
    fun s t hst c hc Cc hcC => integral_mul_cross hY hM hMC hMN hM2 hrel hst hc hcC
  have hD : ∀ t, Integrable (driftT (thetaZ P X σ G z) (stopE σ) t) P := fun t => by
    have i1 := integrable_bdd_mul_ae ((hY.memLp t).integrable one_le_two)
      (hM.integrable t).aestronglyMeasurable (hMC t)
    refine (i1.sub (hM2.integrable t)).congr ?_
    filter_upwards [hrel t] with ω h
    simp only [Pi.sub_apply]; rw [h]; ring
  have hZ : MemLp (M N') 2 P := MemLp.of_bound (hM.integrable N').aestronglyMeasurable C
    ((hMC N').mono fun ω h => by rwa [Real.norm_eq_abs])
  have hθ : ∀ ω b, IntegrableOn (thetaZ P X σ G z ω) (Ioc 0 b) := fun ω b =>
    integrableOn_of_abs_le (measurable_thetaZ hC z ω) measure_Ioc_lt_top.ne (hp.abs_thetaZ_le hz ω)
  have hθ2 : ∀ ω, MemLp (thetaZ P X σ G z ω) 2 (volume.restrict (below (stopE σ) ω ∩ Ioi 0)) :=
    fun ω => memLp_two_of_abs_le (measurable_thetaZ hC z ω) (volume_below_ne_top σ ω)
      (hp.abs_thetaZ_le hz ω)
  have key := integral_mul_ilim hY (isIntegrand_coupling hC ψ) (ilimF_spec hC hp.stopE_stop ψ).2.1
    (ilimF_spec hC hp.stopE_stop ψ).1 hZ hcross hθ hD hθ2 (prot_setIntegral_thetaZ_sq_le hp hC hz)
  rw [← key]
  refine integral_congr_ae ?_
  filter_upwards [hMae, hp.ae_mem] with ω h1 h2
  rw [h1 N', min_eq_right (hσN ω h2)]

theorem QfS_le (hC : Ev q w P F X B) (σ : Ω → ℝ≥0) (ψ : HTest) (ω : Ω) :
    QfS P X σ ψ ω ≤ greenCov (points hWin) ψ ψ :=
  Qf_le hC (stopE σ) ψ ω

theorem measurable_QfS (hC : Ev q w P F X B) {σ : Ω → ℝ≥0}
    (hσ : Measurable (stopE σ)) (ψ : HTest) : Measurable (QfS P X σ ψ) :=
  measurable_Qf (measurable_integrand_uncurry hC ψ) hσ

/-- **The mean of the tested mean at the stop.** -/
theorem prot_integral_cmT (hp : IsProt P F q w X B ψ σ G δ R N) (hC : Ev q w P F X B)
    (hq : 0 < q) : ∫ ω, cmT q w X σ ψ ω ∂P = meanD w q ψ := by
  have : IsProbabilityMeasure P := hC.1
  have hEu := isIntegratedSLEEvolution_usualAugmentation (evol hC)
  have hσn := isStoppingTime_nullAugmented_usualAugmentation hp.stop
  have hG0 : MeasurableSet[nullAugmented (usualAugmentation F P) P 0] G :=
    le_nullAugmented _ P 0 G hp.meas
  have hMart := martingale_meanIntegral hEu hσn hG0 hp.good ψ.tsupport_subset ψ.continuous
    ψ.hasCompactSupport hp.pos hq hp.null (uExt q w X) (uExt_spec q w X)
  have h1 : ∫ ω, cmT q w X σ ψ ω ∂P = ∫ ω, (∫ z, meanIntegrand q w.ρL w.ρR (drvW X) (drvL w X)
      (drvR w X) B ψ σ G N.toNNReal z ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hp.ae_mem] with ω hω
    rw [integral_meanIntegrand_eq ψ.tsupport_subset hω (hp.good ω hω) (uExt q w X) (uExt_spec q w X),
      min_eq_right (hp.le_N hω)]
    rfl
  rw [h1, Martingale.integral_eq_of_le hMart (zero_le : (0 : ℝ≥0) ≤ N.toNNReal)]
  have h0 : (fun ω => ∫ z, meanIntegrand q w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) B ψ σ G 0 z ω)
      =ᵐ[P] fun _ => meanD w q ψ := by
    filter_upwards [hp.ae_mem] with ω hω
    rw [integral_meanIntegrand_eq ψ.tsupport_subset hω (hp.good ω hω) (uExt q w X) (uExt_spec q w X),
      min_eq_left (zero_le : (0 : ℝ≥0) ≤ σ ω), meanD_apply]
    exact IsGoodTest.testMean_zero (φ := ψ) ψ.tsupport_subset (uExt q w X) (uExt_spec q w X)
      (hp.good ω hω) (mean_ext w q)
  rw [integral_congr_ae h0, integral_const, probReal_univ, one_smul]

/-- **The second moment of the tested mean at the stop.** -/
theorem prot_integral_cmT_sq (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : Ev q w P F X B) (hq : 0 < q) :
    ∫ ω, cmT q w X σ ψ ω ^ 2 ∂P = meanD w q ψ ^ 2 + ∫ ω, QfS P X σ ψ ω ∂P := by
  have : IsProbabilityMeasure P := hC.1
  have hEu := isIntegratedSLEEvolution_usualAugmentation (evol hC)
  have hσn := isStoppingTime_nullAugmented_usualAugmentation hp.stop
  have hG0 : MeasurableSet[nullAugmented (usualAugmentation F P) P 0] G :=
    le_nullAugmented _ P 0 G hp.meas
  have hPair := martingale_pairIntegral hEu hσn hG0 hp.good ψ.tsupport_subset ψ.continuous
    ψ.hasCompactSupport hp.pos hq hp.null (uExt q w X) (uExt_spec q w X)
  set E0 : ℝ := zeroGFFTestCov upperHalfPlaneOpens ψ ψ with hE0
  have hLE0 : ∀ ω ∈ G, loewnerGreenEnergy (fun s : ℝ => drvW X s.toNNReal ω) 0 ψ = E0 :=
    fun ω hω => N2_2Act.energy_zero_eq (hp.good ω hω) ψ rfl
  have hpairEq := fun {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) => integral_pairIntegrand_eq hEu hσn hG0 hp.good
    ψ.tsupport_subset ψ.continuous ψ.hasCompactSupport hp.pos hω t
  have hmeanEq := fun {ω : Ω} (hω : ω ∈ G) (t : ℝ≥0) => integral_meanIntegrand_eq ψ.tsupport_subset hω
    (hp.good ω hω) (uExt q w X) (uExt_spec q w X) t
  -- at the horizon
  have hN : (fun ω => ∫ x, pairIntegrand q w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) B ψ σ G
      N.toNNReal x ω ∂((volume : Measure ℂ).prod volume)) =ᵐ[P]
      fun ω => cmT q w X σ ψ ω ^ 2 + E0 - QfS P X σ ψ ω := by
    filter_upwards [hp.ae_mem] with ω hω
    rw [hpairEq hω, hmeanEq hω, min_eq_right (hp.le_N hω), hp.QfS_eq hω]
    have h0 := hLE0 ω hω
    simp only [cmT]
    have e0 : loewnerGreenEnergy (rpath (drvW X · ω)) 0 ψ = E0 := h0
    rw [e0]
    have e1 : loewnerGreenEnergy (rpath (drvW X · ω)) (σ ω) ψ =
        loewnerGreenEnergy (fun s : ℝ => drvW X s.toNNReal ω) ((σ ω : ℝ≥0) : ℝ) ψ := rfl
    rw [e1]; ring
  -- at time zero
  have h0 : (fun ω => ∫ x, pairIntegrand q w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) B ψ σ G
      0 x ω ∂((volume : Measure ℂ).prod volume)) =ᵐ[P] fun _ => meanD w q ψ ^ 2 + E0 := by
    filter_upwards [hp.ae_mem] with ω hω
    rw [hpairEq hω, hmeanEq hω, min_eq_left (zero_le : (0 : ℝ≥0) ≤ σ ω), meanD_apply,
      IsGoodTest.testMean_zero (φ := ψ) ψ.tsupport_subset (uExt q w X) (uExt_spec q w X)
        (hp.good ω hω) (mean_ext w q)]
    simp only [NNReal.coe_zero]
    rw [hLE0 ω hω]
  have hQi : Integrable (fun ω => cmT q w X σ ψ ω ^ 2 + E0 - QfS P X σ ψ ω) P :=
    (hPair.integrable N.toNNReal).congr hN
  have hQfi : Integrable (QfS P X σ ψ) P :=
    (integrable_const (greenCov (points hWin) ψ ψ)).mono'
      (measurable_QfS hC hp.stopE_stop.measurable' ψ).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (IsProt.QfS_nonneg σ ψ ω)]
        exact QfS_le hC σ ψ ω)
  have hQint : ∫ ω, (cmT q w X σ ψ ω ^ 2 + E0 - QfS P X σ ψ ω) ∂P = meanD w q ψ ^ 2 + E0 := by
    rw [← integral_congr_ae hN, Martingale.integral_eq_of_le hPair (zero_le : (0 : ℝ≥0) ≤ N.toNNReal),
      integral_congr_ae h0, integral_const, probReal_univ, one_smul]
  have e : (fun ω => cmT q w X σ ψ ω ^ 2) =
      fun ω => (cmT q w X σ ψ ω ^ 2 + E0 - QfS P X σ ψ ω) + QfS P X σ ψ ω - E0 := by
    funext ω; ring
  have hsum : Integrable (fun ω => (cmT q w X σ ψ ω ^ 2 + E0 - QfS P X σ ψ ω) + QfS P X σ ψ ω) P :=
    hQi.add hQfi
  rw [e, integral_sub hsum (integrable_const E0), integral_add hQi hQfi, hQint,
    integral_const, probReal_univ, one_smul]
  ring

/-- **The limit has mean zero.** -/
theorem prot_integral_ilimF (hp : IsProt P F q w X B ψ σ G δ R N) (hC : Ev q w P F X B) :
    ∫ ω, ilimF hC hp.stopE_stop ψ ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hC.1
  have hY := isSqMart_noiseC hC hp.stopE_stop
  have hcross : HasCross (filt F P) P (fun _ => 1) (stoppedProcess (noiseC P B) (stopE σ))
      (fun _ _ => 0) (stopE σ) := fun s t hst c hc Cc hcC => by
    simp only [one_mul, driftT, integral_zero, sub_self, mul_zero]
    exact hY.integral_mul_incr hst hc (MemLp.of_bound ((hc.mono ((filt F P).le s)).aestronglyMeasurable)
      Cc (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hcC ω))
  have key := integral_mul_ilim hY (isIntegrand_coupling hC ψ) (ilimF_spec hC hp.stopE_stop ψ).2.1
    (ilimF_spec hC hp.stopE_stop ψ).1 (memLp_const 1) hcross (fun _ _ => integrableOn_zero)
    (fun t => by
      have e : driftT (fun _ _ => (0 : ℝ)) (stopE σ) t = fun _ : Ω => (0 : ℝ) := by
        funext ω; simp [driftT]
      rw [e]; exact integrable_zero _ _ _) (fun _ => MemLp.zero) (K' := 0) (fun ω => by simp)
  simpa using key

/-- **The isometry at the stop.** -/
theorem prot_integral_ilimF_sq (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : Ev q w P F X B) :
    ∫ ω, ilimF hC hp.stopE_stop ψ ω ^ 2 ∂P = ∫ ω, QfS P X σ ψ ω ∂P := by
  have : IsProbabilityMeasure P := hC.1
  exact integral_sq_ilim (isSqMart_noiseC hC hp.stopE_stop) hp.stopE_stop.measurable'
    (isIntegrand_coupling hC ψ) (ilimF_spec hC hp.stopE_stop ψ).2.1 (ilimF_spec hC hp.stopE_stop ψ).1

end Prot

end IGBlueprint.Lib.N4_1Diff
