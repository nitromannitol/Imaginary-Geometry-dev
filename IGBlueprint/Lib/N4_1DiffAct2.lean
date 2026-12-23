import IGBlueprint.Lib.N4_1DiffAct

/-! # Node 4.1, fact 5: the active mean at a protected stop of an evolution without a field, part two

`prot_cmT_eq`: at a protected stop `σ` of the test `ψ` the tested active mean is `m(ψ) − I_σ(ψ)`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory
open scoped ENNReal NNReal Classical

namespace IGBlueprint.Lib.N4_1Diff

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  IGBlueprint.Lib.N2_2Integrand QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ}

section Prot

variable {ψ : HTest} {σ : Ω → ℝ≥0} {G : Set Ω} {δ R N : ℝ}

theorem prot_measurable_cutT (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : Ev q w P F X B) : Measurable (cutT P X σ G ψ) := by
  have hσm : Measurable (stopE σ) := hp.stopE_stop.measurable'
  have hGm : MeasurableSet G := (filt F P).le 0 G hp.meas
  have hSm : MeasurableSet {x : ℂ × (Ω × ℝ) | x.2.2 ∈ below (stopE σ) x.2.1 ∩ Ioi 0} :=
    (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
      (hσm.comp (measurable_fst.comp measurable_snd))).inter
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd))
  have hg : Measurable fun x : ℂ × (Ω × ℝ) => integrand P X ψ x.2.1 x.2.2 :=
    (measurable_integrand_uncurry hC ψ).comp
      ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hcut : MeasurableSet {x : ℂ × (Ω × ℝ) | x.2.1 ∈ G ∧
      ENNReal.ofReal x.2.2 < ((σ x.2.1 : ℝ≥0) : ℝ≥0∞)} :=
    (measurable_fst.comp measurable_snd hGm).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_snd))
        (hσm.comp (measurable_fst.comp measurable_snd)))
  have hpk : Measurable fun x : ℂ × (Ω × ℝ) =>
      pkW (drvW X) (drvζ X) (goodSet P X) x.2.2 (x.1, x.2.1) :=
    (measurable_pkW_joint hC).comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have hθ : Measurable fun x : ℂ × (Ω × ℝ) => thetaZ P X σ G x.1 x.2.1 x.2.2 := by
    unfold thetaZ
    exact Measurable.ite hcut hpk measurable_const
  have e : cutT P X σ G ψ = fun x => if x ∈ {x : ℂ × (Ω × ℝ) | x.2.2 ∈ below (stopE σ) x.2.1 ∩ Ioi 0}
      then integrand P X ψ x.2.1 x.2.2 * thetaZ P X σ G x.1 x.2.1 x.2.2 else 0 := by
    funext x
    simp only [cutT, indicator_apply, mem_setOf_eq]
  rw [e]
  exact Measurable.ite hSm (hg.mul hθ) measurable_const

/-- **Exchanging the points and the sample.** -/
theorem prot_integral_test_mul_eq (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : Ev q w P F X B) :
    ∫ z, ψ z * ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
        integrand P X ψ ω u * thetaZ P X σ G z ω u) ∂P =
      ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
        integrand P X ψ ω u * ∫ z, ψ z * thetaZ P X σ G z ω u) ∂P := by
  have hP : IsProbabilityMeasure P := hC.1
  have hσm : Measurable (stopE σ) := hp.stopE_stop.measurable'
  have hSm : ∀ ω, MeasurableSet (below (stopE σ) ω ∩ Ioi 0) := fun ω =>
    (measurableSet_below _ ω).inter measurableSet_Ioi
  have hTm := prot_measurable_cutT hp hC
  have hdom := integrable_domT hP δ ψ N
  -- integrability in the sample and time for a point of the support
  have hTint : ∀ z ∈ tsupport ψ, Integrable (fun p => cutT P X σ G ψ (z, p)) (P.prod volume) :=
    fun z hz => hdom.mono' (hTm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hp.abs_cutT_le hz p)
  -- the full integrand
  set Φ : ℂ × (Ω × ℝ) → ℝ := fun x => ψ x.1 * cutT P X σ G ψ x with hΦ
  have hΦm : Measurable Φ := (ψ.continuous.measurable.comp measurable_fst).mul hTm
  have hΦint : Integrable Φ ((volume : Measure ℂ).prod (P.prod volume)) := by
    refine ((integrable_abs_test ψ).mul_prod hdom).mono' hΦm.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, hΦ, abs_mul]
    by_cases hz : x.1 ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_left (hp.abs_cutT_le hz x.2) (abs_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hz]
  -- step 1: the inner sample-time integrals
  have s1 : ∀ z, ψ z * ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
      integrand P X ψ ω u * thetaZ P X σ G z ω u) ∂P = ∫ p, Φ (z, p) ∂(P.prod volume) := by
    intro z
    by_cases hz : z ∈ tsupport ψ
    · rw [show ∫ p, Φ (z, p) ∂(P.prod volume) = ψ z * ∫ p, cutT P X σ G ψ (z, p) ∂(P.prod volume) by
        rw [← integral_const_mul]]
      congr 1
      rw [integral_prod _ (hTint z hz)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      dsimp only
      rw [← integral_indicator (hSm ω)]
      rfl
    · simp [hΦ, image_eq_zero_of_notMem_tsupport hz]
  -- step 2: exchange
  have s2 := integral_integral_swap (f := fun z p => Φ (z, p)) hΦint
  -- step 3: the inner point integrals
  have s3 : ∀ p : Ω × ℝ, ∫ z, Φ (z, p) = (below (stopE σ) p.1 ∩ Ioi 0).indicator
      (fun u => integrand P X ψ p.1 u * ∫ z, ψ z * thetaZ P X σ G z p.1 u) p.2 := by
    intro p
    by_cases hS : p.2 ∈ below (stopE σ) p.1 ∩ Ioi 0
    · rw [indicator_of_mem hS, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [hΦ, cutT, indicator_of_mem hS]
      ring
    · rw [indicator_of_notMem hS]
      simp [hΦ, cutT, indicator_of_notMem hS]
  have hrint : Integrable (fun p : Ω × ℝ => ∫ z, Φ (z, p)) (P.prod volume) :=
    hΦint.integral_prod_right
  calc ∫ z, ψ z * ∫ ω, (∫ u in below (stopE σ) ω ∩ Ioi 0,
        integrand P X ψ ω u * thetaZ P X σ G z ω u) ∂P
      = ∫ z, ∫ p, Φ (z, p) ∂(P.prod volume) := integral_congr_ae (ae_of_all _ s1)
    _ = ∫ p, (∫ z, Φ (z, p)) ∂(P.prod volume) := s2
    _ = ∫ ω, (∫ u, (∫ z, Φ (z, (ω, u)))) ∂P := integral_prod _ hrint
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun ω => ?_)
        dsimp only
        rw [← integral_indicator (hSm ω)]
        exact integral_congr_ae (ae_of_all _ fun u => s3 (ω, u))

/-- The tested mean at the stop: bounded, and a.s. the martingale of Leo's tested mean at the horizon. -/
theorem prot_memLp_cmT (hp : IsProt P F q w X B ψ σ G δ R N) (hC : Ev q w P F X B)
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
theorem prot_integral_cmT_mul_ilimF (hp : IsProt P F q w X B ψ σ G δ R N)
    (hC : Ev q w P F X B) (hq : 0 < q) :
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
    · rw [← prot_integral_mean_mul_ilimF hp hC hq hz, ← integral_const_mul]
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
        prot_integral_test_mul_eq hp hC
    _ = ∫ ω, -QfS P X σ ψ ω ∂P := integral_congr_ae A5
    _ = -∫ ω, QfS P X σ ψ ω ∂P := integral_neg _

/-- **The active mean at a protected stop**: `C_σ = m(ψ) − I_σ(ψ)` almost surely. -/
theorem prot_cmT_eq (hp : IsProt P F q w X B ψ σ G δ R N) (hC : Ev q w P F X B)
    (hq : 0 < q) :
    ∀ᵐ ω ∂P, cmT q w X σ ψ ω = meanD w q ψ - ilimF hC hp.stopE_stop ψ ω := by
  have : IsProbabilityMeasure P := hC.1
  exact IsProt.cmT_eq.eq_of_moments (prot_memLp_cmT hp hC hq) (ilimF_spec hC hp.stopE_stop ψ).1 (prot_integral_cmT hp hC hq)
    (prot_integral_cmT_sq hp hC hq) (prot_integral_cmT_mul_ilimF hp hC hq) (prot_integral_ilimF hp hC)
    (prot_integral_ilimF_sq hp hC)

end Prot

end IGBlueprint.Lib.N4_1Diff
