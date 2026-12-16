import IGBlueprint.Lib.N2_2Act5

/-!
# Node 2.2, item 4: the moments at a protected stop

At a protected stop `σ` of the test `ψ`, with `C_σ = ∫ 𝔥_σ ψ` the tested mean (`cmT`) and
`Q_σ = ∫_0^σ g²` the tested Green energy of the time integrand (`QfS`):

* `E[C_σ] = m(ψ)` and `E[C_σ²] = m(ψ)² + E[Q_σ]` (`integral_cmT`, `integral_cmT_sq`), from Leo's martingales of
  the tested mean and of its square plus the Loewner energy, with `E_0 − E_σ = Q_σ` along good paths;
* `E[I_σ(ψ)] = 0` and `E[I_σ(ψ)²] = E[Q_σ]` (`integral_ilimF`, `integral_ilimF_sq`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- The tested mean at the stop. -/
def cmT (q : ℝ) (w : Word) (X : Ω → Stage) (σ : Ω → ℝ≥0) (ψ : HTest) (ω : Ω) : ℝ :=
  ∫ z, couplingMean q (fun s : ℝ => drvW X s.toNNReal ω) ((σ ω : ℝ≥0) : ℝ) (uExt q w X ω (σ ω)) z * ψ z

/-- The tested Green energy of the time integrand before the stop. -/
def QfS (P : Measure Ω) (X : Ω → Stage) (σ : Ω → ℝ≥0) (ψ : HTest) (ω : Ω) : ℝ :=
  ∫ u in below (stopE σ) ω ∩ Ioi 0, integrand P X ψ ω u ^ 2

theorem Martingale.integral_eq_of_le {𝓗 : Filtration ℝ≥0 mΩ} [IsFiniteMeasure P] {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓗 P) {s t : ℝ≥0} (hst : s ≤ t) : ∫ ω, M t ω ∂P = ∫ ω, M s ω ∂P := by
  have := integral_mul_martingale hM hst (f := fun _ => (1 : ℝ)) stronglyMeasurable_const
    (by simpa using hM.integrable t)
  simpa using this

omit mΩ in
theorem below_inter_Ioi_eq (σ : Ω → ℝ≥0) (ω : Ω) : below (stopE σ) ω ∩ Ioi 0 = Ioo 0 (σ ω : ℝ) := by
  ext u
  constructor
  · intro hu
    have := max_lt_of_ofReal_lt hu.1
    rw [max_eq_left (le_of_lt hu.2)] at this
    exact ⟨hu.2, this⟩
  · rintro ⟨h1, h2⟩
    exact ⟨ofReal_lt_coe h1.le h2, h1⟩

section Prot

variable {ψ : HTest} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ}

/-- Along good paths, the tested Green energy of the time integrand is the energy drop. -/
theorem IsProt.QfS_eq (hp : IsProt P F q w X B ψ σ G δ R N) {ω : Ω} (hω : ω ∈ G) :
    QfS P X σ ψ ω = loewnerGreenEnergy (rpath (drvW X · ω)) 0 ψ -
      loewnerGreenEnergy (rpath (drvW X · ω)) (σ ω) ψ := by
  have hg := hp.good ω hω
  rw [N2_2Act.energy_sub_eq ψ.tsupport_subset hg ψ.continuous ψ.hasCompactSupport hp.pos, QfS,
    below_inter_Ioi_eq, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  simp only [integrand, neg_sq]
  rw [N2_2Act.testPk_eq ψ.tsupport_subset hg (hp.sub hω).1 hu.1.le hu.2]

theorem IsProt.QfS_nonneg (σ : Ω → ℝ≥0) (ψ : HTest) (ω : Ω) : 0 ≤ QfS P X σ ψ ω :=
  integral_nonneg fun _ => sq_nonneg _

theorem QfS_eq_Qf (σ : Ω → ℝ≥0) (ψ : HTest) :
    QfS P X σ ψ = N2_2Ito.Qf (integrand P X ψ) (stopE σ) := rfl

theorem QfS_le (hC : SignedCoupling q w P F X B h) (σ : Ω → ℝ≥0) (ψ : HTest) (ω : Ω) :
    QfS P X σ ψ ω ≤ greenCov (points hWin) ψ ψ :=
  Qf_le hC (stopE σ) ψ ω

theorem measurable_QfS (hC : SignedCoupling q w P F X B h) {σ : Ω → ℝ≥0}
    (hσ : Measurable (stopE σ)) (ψ : HTest) : Measurable (QfS P X σ ψ) := by
  have e : QfS P X σ ψ = fun ω => greenCov (points hWin) ψ ψ - vcov P X (stopE σ) ψ ψ ω := by
    funext ω; rw [vcov_self_eq, QfS_eq_Qf]; ring
  rw [e]
  exact measurable_const.sub (measurable_vcov hC hσ ψ ψ)

theorem IsProt.le_N (hp : IsProt P F q w X B ψ σ G δ R N) {ω : Ω} (hω : ω ∈ G) :
    σ ω ≤ N.toNNReal :=
  NNReal.le_toNNReal_of_coe_le (hp.good ω hω).2.2.2.1

/-- **The mean of the tested mean at the stop.** -/
theorem IsProt.integral_cmT (hp : IsProt P F q w X B ψ σ G δ R N) (hC : SignedCoupling q w P F X B h)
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
theorem IsProt.integral_cmT_sq (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) (hq : 0 < q) :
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
theorem IsProt.integral_ilimF (hp : IsProt P F q w X B ψ σ G δ R N) (hC : SignedCoupling q w P F X B h) :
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
theorem IsProt.integral_ilimF_sq (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) :
    ∫ ω, ilimF hC hp.stopE_stop ψ ω ^ 2 ∂P = ∫ ω, QfS P X σ ψ ω ∂P := by
  have : IsProbabilityMeasure P := hC.1
  exact integral_sq_ilim (isSqMart_noiseC hC hp.stopE_stop) hp.stopE_stop.measurable'
    (isIntegrand_coupling hC ψ) (ilimF_spec hC hp.stopE_stop ψ).2.1 (ilimF_spec hC hp.stopE_stop ψ).1

end Prot

end IGBlueprint.Lib.N2_2Integrand
