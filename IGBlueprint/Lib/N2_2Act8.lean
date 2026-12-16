import IGBlueprint.Lib.N2_2Act7

/-!
# Node 2.2, item 4: the active mean at a protected stop

At a protected stop `σ` of the test `ψ`:

* `E[C_σ I_σ(ψ)] = −E[Q_σ]` (`integral_cmT_mul_ilimF`);
* hence `E[(C_σ − m(ψ) + I_σ(ψ))²] = 0`, so the tested mean is `C_σ = m(ψ) − I_σ(ψ)` almost surely (`cmT_eq`);
* and the Loewner energy at `σ` is the remaining Green form: `E_σ(ψ) = G_ℍ(ψ, ψ) − Q_σ` (`energy_eq_vcov`).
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

section Prot

variable {ψ : HTest} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ}

/-- The tested mean at the stop: bounded, and a.s. the martingale of Leo's tested mean at the horizon. -/
theorem IsProt.memLp_cmT (hp : IsProt P F q w X B ψ σ G δ R N) (hC : SignedCoupling q w P F X B h)
    (hq : 0 < q) : MemLp (cmT q w X σ ψ) 2 P := by
  have : IsProbabilityMeasure P := hC.1
  have hEu := isIntegratedSLEEvolution_usualAugmentation (evol hC)
  have hσn := isStoppingTime_nullAugmented_usualAugmentation hp.stop
  have hG0 : MeasurableSet[nullAugmented (usualAugmentation F P) P 0] G :=
    le_nullAugmented _ P 0 G hp.meas
  have hMart := martingale_meanIntegral hEu hσn hG0 hp.good ψ.tsupport_subset ψ.continuous
    ψ.hasCompactSupport hp.pos hq hp.null (uExt q w X) (uExt_spec q w X)
  obtain ⟨C, hCb⟩ := exists_abs_meanVal_le (φ := ψ) ψ.tsupport_subset ψ.hasCompactSupport hp.pos
    (κ := q) (ρL := w.ρL) (ρR := w.ρR) (W := drvW X) (VL := drvL w X) (VR := drvR w X) (B := B)
    (ζ := drvζ X) (xL := w.xL) (xR := w.xR) (σ := σ) (R := R) (N := N)
  have he : (fun ω => ∫ z, meanIntegrand q w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) B ψ σ G
      N.toNNReal z ω) =ᵐ[P] cmT q w X σ ψ := by
    filter_upwards [hp.ae_mem] with ω hω
    rw [integral_meanIntegrand_eq ψ.tsupport_subset hω (hp.good ω hω) (uExt q w X) (uExt_spec q w X),
      min_eq_right (hp.le_N hω)]
    rfl
  refine MemLp.of_bound ((hMart.integrable N.toNNReal).aestronglyMeasurable.congr he)
    (|C| * ∫ z, |ψ z|) ?_
  filter_upwards [he] with ω hω
  rw [← hω, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((integrable_abs_test ψ).const_mul _) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_meanIntegrand_le hp.good hCb _ z ω

/-- **The cross moment.** -/
theorem IsProt.integral_cmT_mul_ilimF (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : SignedCoupling q w P F X B h) (hq : 0 < q) :
    ∫ ω, cmT q w X σ ψ ω * ilimF hC hp.stopE_stop ψ ω ∂P = -∫ ω, QfS P X σ ψ ω ∂P := by
  have : IsProbabilityMeasure P := hC.1
  set I := ilimF hC hp.stopE_stop ψ with hIdef
  have hI := (ilimF_spec hC hp.stopE_stop ψ).1
  have hEu := isIntegratedSLEEvolution_usualAugmentation (evol hC)
  have hσn := isStoppingTime_nullAugmented_usualAugmentation hp.stop
  have hG0 : MeasurableSet[nullAugmented (usualAugmentation F P) P 0] G :=
    le_nullAugmented _ P 0 G hp.meas
  obtain ⟨C, hCb⟩ := exists_abs_meanVal_le (φ := ψ) ψ.tsupport_subset ψ.hasCompactSupport hp.pos
    (κ := q) (ρL := w.ρL) (ρR := w.ρR) (W := drvW X) (VL := drvL w X) (VR := drvR w X) (B := B)
    (ζ := drvζ X) (xL := w.xL) (xR := w.xR) (σ := σ) (R := R) (N := N)
  set mI : ℂ → Ω → ℝ := fun z ω => meanIntegrand q w.ρL w.ρR (drvW X) (drvL w X) (drvR w X) B ψ σ G
    N.toNNReal z ω with hmI
  have hmIm : Measurable fun p : ℂ × Ω => mI p.1 p.2 :=
    (measurable_meanIntegrand hEu hσn hG0 hp.good ψ.tsupport_subset ψ.continuous
      N.toNNReal).mono (prod_mono_right _ ((nullAugmented (usualAugmentation F P) P).le _)) le_rfl
  have hmIb : ∀ z ω, |mI z ω| ≤ |C| * |ψ z| := fun z ω =>
    abs_meanIntegrand_le hp.good hCb N.toNNReal z ω
  -- the tested mean as an integral over the points
  have A1 : ∫ ω, cmT q w X σ ψ ω * I ω ∂P = ∫ ω, (∫ z, mI z ω * I ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hp.ae_mem] with ω hω
    rw [integral_mul_const, hmI]
    dsimp only
    rw [integral_meanIntegrand_eq ψ.tsupport_subset hω (hp.good ω hω) (uExt q w X) (uExt_spec q w X),
      min_eq_right (hp.le_N hω)]
    rfl
  -- exchange
  have hint : Integrable (uncurry fun ω z => mI z ω * I ω) (P.prod volume) := by
    refine ((hI.integrable one_le_two).abs.mul_prod
      ((integrable_abs_test ψ).const_mul |C|)).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((hmIm.comp measurable_swap).aestronglyMeasurable).mul
        hI.aestronglyMeasurable.comp_fst
    · show ‖mI p.2 p.1 * I p.1‖ ≤ |I p.1| * (|C| * |ψ p.2|)
      rw [Real.norm_eq_abs, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (hmIb p.2 p.1) (abs_nonneg _)
  have A2 := integral_integral_swap hint
  -- the pairings at points
  have A3 : ∀ z, ∫ ω, mI z ω * I ω ∂P = ψ z * ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
      integrand P X ψ ω u * thetaZ P X σ G z ω u) ∂P := by
    intro z
    by_cases hz : z ∈ tsupport ψ
    · rw [← hp.integral_mean_mul_ilimF hC hq hz, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hp.ae_mem] with ω hω
      simp only [hmI, meanIntegrand, hω, ite_true, min_eq_right (hp.le_N hω)]
      rw [← (hp.good ω hω).couplingMean_eq_meanVal ψ.tsupport_subset hz le_rfl (uExt_spec q w X ω _)]
      ring
    · have h0 : ∀ ω, mI z ω = 0 := fun ω => by
        simp [hmI, meanIntegrand, image_eq_zero_of_notMem_tsupport hz]
      simp [h0, image_eq_zero_of_notMem_tsupport hz]
  -- recombine the points
  have A5 : ∀ᵐ ω ∂P, (∫ u in below (stopE σ) ω ∩ Ioi 0,
      integrand P X ψ ω u * ∫ z, ψ z * thetaZ P X σ G z ω u) = -QfS P X σ ψ ω := by
    filter_upwards [hp.ae_mem] with ω hω
    have hS : MeasurableSet (below (stopE σ) ω ∩ Ioi 0) :=
      (measurableSet_below _ ω).inter measurableSet_Ioi
    have e : ∀ u ∈ below (stopE σ) ω ∩ Ioi 0,
        integrand P X ψ ω u * (∫ z, ψ z * thetaZ P X σ G z ω u) = -(integrand P X ψ ω u ^ 2) := by
      intro u hu
      have e1 : ∫ z, ψ z * thetaZ P X σ G z ω u = testPk (drvW X) (drvζ X) (goodSet P X) ψ ω u := by
        have hc : ENNReal.ofReal u < ((σ ω : ℝ≥0) : ℝ≥0∞) := hu.1
        simp only [thetaZ, hω, hc, and_self, ite_true]
        rfl
      rw [e1]
      simp only [integrand]
      ring
    rw [setIntegral_congr_fun hS e, integral_neg]
    rfl
  calc ∫ ω, cmT q w X σ ψ ω * I ω ∂P
      = ∫ ω, (∫ z, mI z ω * I ω) ∂P := A1
    _ = ∫ z, (∫ ω, mI z ω * I ω ∂P) := A2
    _ = ∫ z, ψ z * ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
          integrand P X ψ ω u * thetaZ P X σ G z ω u) ∂P := integral_congr_ae (ae_of_all _ A3)
    _ = ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
          integrand P X ψ ω u * ∫ z, ψ z * thetaZ P X σ G z ω u) ∂P :=
        hp.integral_test_mul_eq hC
    _ = ∫ ω, -QfS P X σ ψ ω ∂P := integral_congr_ae A5
    _ = -∫ ω, QfS P X σ ψ ω ∂P := integral_neg _

/-- **The active mean at a protected stop**: `C_σ = m(ψ) − I_σ(ψ)` almost surely. -/
theorem IsProt.cmT_eq (hp : IsProt P F q w X B ψ σ G δ R N) (hC : SignedCoupling q w P F X B h)
    (hq : 0 < q) :
    ∀ᵐ ω ∂P, cmT q w X σ ψ ω = meanD w q ψ - ilimF hC hp.stopE_stop ψ ω := by
  have : IsProbabilityMeasure P := hC.1
  exact eq_of_moments (hp.memLp_cmT hC hq) (ilimF_spec hC hp.stopE_stop ψ).1 (hp.integral_cmT hC hq)
    (hp.integral_cmT_sq hC hq) (hp.integral_cmT_mul_ilimF hC hq) (hp.integral_ilimF hC)
    (hp.integral_ilimF_sq hC)
where
  eq_of_moments [IsProbabilityMeasure P] {c I : Ω → ℝ} {m Q : ℝ} (hc : MemLp c 2 P)
      (hI : MemLp I 2 P) (h1 : ∫ ω, c ω ∂P = m) (h2 : ∫ ω, c ω ^ 2 ∂P = m ^ 2 + Q)
      (h3 : ∫ ω, c ω * I ω ∂P = -Q) (h4 : ∫ ω, I ω ∂P = 0) (h5 : ∫ ω, I ω ^ 2 ∂P = Q) :
      ∀ᵐ ω ∂P, c ω = m - I ω := by
    have hD : MemLp (fun ω => c ω - m + I ω) 2 P := (hc.sub (memLp_const m)).add hI
    have i1 : Integrable (fun ω => c ω ^ 2) P := hc.integrable_sq
    have i2 : Integrable (fun ω => I ω ^ 2) P := hI.integrable_sq
    have i3 : Integrable (fun ω => c ω * I ω) P := hc.integrable_mul hI
    have i4 : Integrable c P := hc.integrable one_le_two
    have i5 : Integrable I P := hI.integrable one_le_two
    have j0 : Integrable (fun ω => c ω ^ 2 + I ω ^ 2) P := i1.add i2
    have j1 : Integrable (fun ω => c ω ^ 2 + I ω ^ 2 + 2 * (c ω * I ω)) P := j0.add (i3.const_mul 2)
    have k1 : Integrable (fun ω => 2 * m * c ω) P := i4.const_mul _
    have k2 : Integrable (fun ω => 2 * m * I ω) P := i5.const_mul _
    have j2 : Integrable (fun ω => 2 * m * c ω + 2 * m * I ω) P := k1.add k2
    have j3 : Integrable (fun ω => (c ω ^ 2 + I ω ^ 2 + 2 * (c ω * I ω)) -
        (2 * m * c ω + 2 * m * I ω)) P := j1.sub j2
    have hsq : ∫ ω, (c ω - m + I ω) ^ 2 ∂P = 0 := by
      have e : (fun ω => (c ω - m + I ω) ^ 2) = fun ω => ((c ω ^ 2 + I ω ^ 2 + 2 * (c ω * I ω)) -
          (2 * m * c ω + 2 * m * I ω)) + m ^ 2 := by funext ω; ring
      rw [e, integral_add j3 (integrable_const _), integral_sub j1 j2, integral_add j0 (i3.const_mul 2),
        integral_add i1 i2, integral_add k1 k2, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const, probReal_univ, one_smul, h1, h2, h3, h4, h5]
      ring
    have hz := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (c ω - m + I ω))
      hD.integrable_sq).1 hsq
    filter_upwards [hz] with ω hω
    have : c ω - m + I ω = 0 := by simpa using hω
    linarith

/-- **The Loewner energy at a protected stop is the remaining Green form.** -/
theorem IsProt.energy_eq_vcov (hp : IsProt P F q w X B ψ σ G δ R N) {ω : Ω} (hω : ω ∈ G) :
    loewnerGreenEnergy (fun s : ℝ => drvW X s.toNNReal ω) ((σ ω : ℝ≥0) : ℝ) ψ =
      vcov P X (stopE σ) ψ ψ ω := by
  rw [vcov_self_eq, ← QfS_eq_Qf, hp.QfS_eq hω]
  have h0 : loewnerGreenEnergy (rpath (drvW X · ω)) 0 ψ = greenCov (points hWin) ψ ψ :=
    N2_2Act.energy_zero_eq (hp.good ω hω) ψ rfl
  rw [h0]
  ring_nf
  rfl

end Prot

end IGBlueprint.Lib.N2_2Integrand
