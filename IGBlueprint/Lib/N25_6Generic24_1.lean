import IGBlueprint.Lib.N6_1Path
import IGBlueprint.Lib.N24_1HarmonicDiff
import IGBlueprint.Lib.N2_2PTest
import IGBlueprint.Lib.N4_1Corr
import IGBlueprint.Lib.N4_1Ind
import QuantumZipper.Proofs.GFF.K3.Conformal
import QuantumZipper.Proofs.GFF.K3.HarmonicPart
import InteractingSLE.Foundations.Loewner.YuanTrace
import InteractingSLE.Foundations.Loewner.ConformalImageFullRate
import IGBlueprint.Lib.N24_1ProjApprox
import IGBlueprint.Lib.N24_1SurvivorMean
import IGBlueprint.Lib.N24_1Tilt
import IGBlueprint.Lib.N21_1PairWindowRestart
import IGBlueprint.Lib.N4_1NoiseTransport
import InteractingSLE.WangWu.UnboundedComponent
import QuantumZipper.Proofs.GFF.K3.DualExistence
import QuantumZipper.Proofs.Thm11.AddendumAssemblyLin
import IGBlueprint.Lib.N24_1SurvivorCond
import IGBlueprint.Lib.N24_1MeasurableCut
import IGBlueprint.Lib.N20_1Z
import IGBlueprint.Lib.N21_1ParamWord
import IGBlueprint.Lib.N21_1PairChartMeas
import IGBlueprint.Lib.N6_1Path
import InteractingSLE.Spec.Sec7.PhaseSelFull
import InteractingSLE.Spec.Sec7.PhaseSelFullWord
import InteractingSLE.Spec.Sec7.Aux117
import InteractingSLE.Spec.Sec7.SideHeightHull
import InteractingSLE.Spec.Sec2.MartingaleFinalGeom
import InteractingSLE.Spec.Sec2.AddMarksGirsanov
import InteractingSLE.Stochastic.Martingale.OptionalSampling
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import IGBlueprint.Lib.N24_1ChordalMart

set_option autoImplicit false
noncomputable 
section
open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N24_1
open IGBlueprint.Lib.N6_1 SupercriticalConformalCovariance.ZBConformal
open QuantumZipper (zeroSpace)
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.ChartPath
  IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath IGBlueprint.Lib.ChartAC
  IGBlueprint.Lib.N6_1
  InteractingSLE InteractingSLE.MartChar.RealFlow
  QuantumZipper.K3 QuantumZipper.Thm11Asm SupercriticalConformalCovariance
  SupercriticalConformalCovariance.ZBConformal
open QuantumZipper (zeroSpace)

set_option maxHeartbeats 1600000 in
/-- The Dirichlet pairing limit follows from any supported energy approximants of the shift projection. -/
theorem tendsto_shift_dirTest_of_greenCov_zero {D_s : Set ℂ} (hD_open : IsOpen D_s)
    (hDH : D_s⊆QuantumZipper.H) {uShift diffExt : ℂ→ℝ}
    (hProj : let Pφ : ℂ→ℝ := fun z=>uShift z+diffExt z
      ∃ u : ℕ→HTest,(∀ n,tsupport (u n : ℂ→ℝ)⊆D_s) ∧
        Tendsto (fun n=>energy D_s (fun z=>Pφ z-u n z)) atTop (𝓝 0) ∧
        (∃ C : ℝ,∀ n,energy QuantumZipper.H (u n)≤C) ∧
        (∀ ψ : HTest,tsupport (ψ : ℂ→ℝ)⊆D_s→Tendsto (fun n=>∫ z,u n z*ψ z) atTop (𝓝 (∫ z,Pφ z*ψ z))) ∧
        (∀ (n : ℕ) (η : HTest),tsupport (η : ℂ→ℝ)⊆D_s→
          |(∫ z,uShift z*dirTest η z) - (∫ z,u n z*dirTest η z)|≤
            Real.sqrt (energy D_s (fun z=>Pφ z-u n z))*Real.sqrt (energy QuantumZipper.H η)))
    {ψ : HTest} (hψ : tsupport (ψ : ℂ→ℝ)⊆D_s)
    {η : ℕ→HTest} (hη_supp : ∀ n,tsupport (η n : ℂ→ℝ)⊆D_s)
    (hη_lim : Tendsto (fun n=>greenCov D_s (ψ-dirTest (η n)) (ψ-dirTest (η n))) atTop (𝓝 0)) :
    Tendsto (fun n=>energy QuantumZipper.H (η n)) atTop (𝓝 (greenCov D_s ψ ψ)) ∧
    Tendsto (fun n=>∫ z,uShift z*dirTest (η n) z) atTop (𝓝 (∫ z,(uShift z+diffExt z)*ψ z)) := by
  have hnorm_lim : Tendsto (fun n => ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖) atTop (𝓝 0) := by
    have heq : ∀ n, ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖ =
        Real.sqrt (greenCov D_s (ψ - dirTest (η n)) (ψ - dirTest (η n))) := fun n => by
      change _ = Real.sqrt (greenCov D_s ((ψ - dirTest (η n) : HTest) : ℂ → ℝ) ((ψ - dirTest (η n) : HTest) : ℂ → ℝ))
      rw [N2_2Integrand.greenCov_eq_inner hD_open hDH, real_inner_self_eq_norm_sq, map_sub,
        N2_2Integrand.covL_apply hD_open hDH, N2_2Integrand.covL_apply hD_open hDH, Real.sqrt_sq (norm_nonneg _)]
    simpa only [heq, Real.sqrt_zero] using hη_lim.sqrt
  have hE_eq : ∀ n, energy QuantumZipper.H (η n) = ‖covVec D_s (dirTest (η n))‖ ^ 2 := fun n => by
    rw [N2_2Integrand.covVec_dirTest hD_open hDH (η n) (hη_supp n)]
    have hmem : (η n : ℂ → ℝ) ∈ zeroSpace D_s := ⟨(η n).contDiff, (η n).hasCompactSupport, hη_supp n⟩
    rw [norm_gradFeat_sq ((isDNSpace_zeroSpace D_s).smooth _ hmem) ((isDNSpace_zeroSpace D_s).energy _ hmem),
      N2_2Integrand.energy_eq (hη_supp n) hDH]
    rfl
  have hE_lim : Tendsto (fun n => energy QuantumZipper.H (η n)) atTop (𝓝 (greenCov D_s ψ ψ)) := by
    have hcov_lim : Tendsto (fun n => covVec D_s (dirTest (η n))) atTop (𝓝 (covVec D_s ψ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hnorm_lim.congr fun n => norm_sub_rev _ _
    have hsq := (hcov_lim.norm.pow 2)
    rw [← real_inner_self_eq_norm_sq, ← N2_2Integrand.covL_apply hD_open hDH,
      ← N2_2Integrand.greenCov_eq_inner hD_open hDH] at hsq
    simpa only [hE_eq] using hsq
  refine ⟨hE_lim, ?_⟩
  obtain ⟨u, hu_supp, hu_lim, ⟨Cu, hCu⟩, hu_pair, hu_cs⟩ :=
    hProj
  let Pφ : ℂ → ℝ := fun z => uShift z + diffExt z
  -- Uniform bound `M_η` on `√(energy H (η n))`!
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (hE_lim.eventually (gt_mem_nhds (lt_add_one (greenCov D_s ψ ψ))))
  let E_max : ℝ := max (greenCov D_s ψ ψ + 1)
    ((Finset.range (N0 + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ N0)⟩ (fun n => energy QuantumZipper.H (η n)))
  have hE_le : ∀ n, energy QuantumZipper.H (η n) ≤ E_max := fun n => by
    by_cases hn : n < N0 + 1
    · exact (Finset.le_sup' (fun m => energy QuantumZipper.H (η m)) (Finset.mem_range.2 hn)).trans (le_max_right _ _)
    · exact (hN0 n (by omega)).le.trans (le_max_left _ _)
  let M_η : ℝ := Real.sqrt (max E_max 1)
  have hM_η_pos : 0 < M_η := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hsqrt_η_le : ∀ n, Real.sqrt (energy QuantumZipper.H (η n)) ≤ M_η := fun n =>
    Real.sqrt_le_sqrt ((hE_le n).trans (le_max_left _ _))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by positivity
  -- Pick `k` large so that `√(energy D_s (Pφ - u k)) * M_η < δ / 3` and `|∫ u k * ψ - ∫ Pφ * ψ| < δ / 3`!
  have hlim_k : Tendsto (fun k => Real.sqrt (energy D_s (fun z => Pφ z - u k z)) * M_η) atTop (𝓝 0) := by
    simpa using (hu_lim.sqrt.mul_const M_η)
  obtain ⟨k, hk1, hk2⟩ := ((hlim_k.eventually (gt_mem_nhds hδ3)).and
    ((hu_pair ψ hψ).eventually (Metric.ball_mem_nhds _ hδ3))).exists
  -- For this fixed `k`, pick `N` so that `√(energy H (u k)) * ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖ < δ / 3`!
  have hlim_n : Tendsto (fun n => Real.sqrt (max Cu 1) * ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖) atTop (𝓝 0) := by
    simpa using (hnorm_lim.const_mul (Real.sqrt (max Cu 1)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hlim_n.eventually (gt_mem_nhds hδ3))
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  -- Three-term triangle inequality:
  -- 1. `|∫ openingShift * dirTest (η n) - ∫ u k * dirTest (η n)| ≤ √(energy D_s (Pφ - u k)) * M_η < δ / 3`
  have ht1 : |(∫ z, uShift z * dirTest (η n) z) - (∫ z, u k z * dirTest (η n) z)| < δ / 3 := by
    have h1 := hu_cs k (η n) (hη_supp n)
    have h2 : Real.sqrt (energy D_s (fun z => Pφ z - u k z)) * Real.sqrt (energy QuantumZipper.H (η n)) ≤
        Real.sqrt (energy D_s (fun z => Pφ z - u k z)) * M_η :=
      mul_le_mul_of_nonneg_left (hsqrt_η_le n) (Real.sqrt_nonneg _)
    exact (h1.trans h2).trans_lt hk1
  -- 2. `|∫ u k * dirTest (η n) - ∫ u k * ψ| = |⟪covVec D_s (dirTest (u k)), covVec D_s (dirTest (η n) - ψ)⟫| < δ / 3`
  have ht2 : |(∫ z, u k z * dirTest (η n) z) - (∫ z, u k z * ψ z)| < δ / 3 := by
    have hpair : (∫ z, u k z * dirTest (η n) z) - (∫ z, u k z * ψ z) =
        ⟪covVec D_s (dirTest (u k)), covVec D_s (dirTest (η n)) - covVec D_s ψ⟫ := by
      rw [inner_sub_right, N2_2Integrand.inner_covVec_dirTest_left hD_open hDH (hu_supp k),
        N2_2Integrand.inner_covVec_dirTest_left hD_open hDH (hu_supp k)]
    rw [hpair]
    have hcs := abs_real_inner_le_norm (covVec D_s (dirTest (u k))) (covVec D_s (dirTest (η n)) - covVec D_s ψ)
    have huk_norm : ‖covVec D_s (dirTest (u k))‖ = Real.sqrt (energy QuantumZipper.H (u k)) := by
      have hsq : ‖covVec D_s (dirTest (u k))‖ ^ 2 = energy QuantumZipper.H (u k) := by
        rw [N2_2Integrand.covVec_dirTest hD_open hDH (u k) (hu_supp k)]
        have hmem : (u k : ℂ → ℝ) ∈ zeroSpace D_s := ⟨(u k).contDiff, (u k).hasCompactSupport, hu_supp k⟩
        rw [norm_gradFeat_sq ((isDNSpace_zeroSpace D_s).smooth _ hmem) ((isDNSpace_zeroSpace D_s).energy _ hmem),
          N2_2Integrand.energy_eq (hu_supp k) hDH]
        rfl
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [huk_norm, norm_sub_rev] at hcs
    have hle : Real.sqrt (energy QuantumZipper.H (u k)) * ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖ ≤
        Real.sqrt (max Cu 1) * ‖covVec D_s ψ - covVec D_s (dirTest (η n))‖ :=
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((hCu k).trans (le_max_left _ _))) (norm_nonneg _)
    exact (hcs.trans hle).trans_lt (hN n hn)
  -- 3. `|∫ u k * ψ - ∫ Pφ * ψ| < δ / 3`
  have ht3 : |(∫ z, u k z * ψ z) - (∫ z, Pφ z * ψ z)| < δ / 3 := by
    simpa [Metric.mem_ball, Real.dist_eq] using hk2
  have htri : |(∫ z, uShift z * dirTest (η n) z) - (∫ z, Pφ z * ψ z)| ≤
      |(∫ z, uShift z * dirTest (η n) z) - (∫ z, u k z * dirTest (η n) z)| +
      |(∫ z, u k z * dirTest (η n) z) - (∫ z, u k z * ψ z)| +
      |(∫ z, u k z * ψ z) - (∫ z, Pφ z * ψ z)| := by
    have h1 := abs_add_le (((∫ z, uShift z * dirTest (η n) z) - (∫ z, u k z * dirTest (η n) z)) +
      ((∫ z, u k z * dirTest (η n) z) - (∫ z, u k z * ψ z))) ((∫ z, u k z * ψ z) - (∫ z, Pφ z * ψ z))
    have h2 := abs_add_le ((∫ z, uShift z * dirTest (η n) z) - (∫ z, u k z * dirTest (η n) z))
      ((∫ z, u k z * dirTest (η n) z) - (∫ z, u k z * ψ z))
    have heq : ((∫ z, uShift z * dirTest (η n) z) - (∫ z, u k z * dirTest (η n) z)) +
        ((∫ z, u k z * dirTest (η n) z) - (∫ z, u k z * ψ z)) +
        ((∫ z, u k z * ψ z) - (∫ z, Pφ z * ψ z)) =
        (∫ z, uShift z * dirTest (η n) z) - (∫ z, Pφ z * ψ z) := by ring
    rw [heq] at h1; linarith
  linarith

set_option maxHeartbeats 8000000 in
/-- **Full `Q`-conditional survivor characteristic function**: for the tilted measure `Q ~ J`
from `exists_tilted_measure`, at every `RecordStop τ` with `τ r ≤ o.time r` a.s. and every
test `ψ : HTest`, `Q`-a.e. on `tsupport ψ ⊆ D_τ`, the conditional characteristic function of
`tiltedField y ψ` given `readSigma Q recd` is Gaussian with mean `∫ couplingMean * ψ` and
variance `greenCov (D_τ x) ψ ψ`. -/
theorem condExp_tiltedField_of_projection {q b C : ℝ} (hq : 0 < q) {o : Opening} (hv : o.valid)
    {J Q : Measure DiskPair} (hDS : DiskSurvival q b C o.a J)
    [IsProbabilityMeasure Q] (hEquiv : Equivalent Q J)
    {τ : Radial → ℝ≥0} (hτ : RecordStop (J.map Prod.fst) Radial.past τ)
    (tEnd : Radial→ℝ≥0) (hτ_le : ∀ᵐ x ∂Q, τ x.1 ≤ tEnd x.1)
    (uShift : ℂ→ℝ) (hShiftLoc : LocallyIntegrableOn uShift (points hWin))
    (targetMean : DiskPair→ℂ→ℝ)
    (hData : ∀ᵐ x∂Q,
      let A := QuantumZipper.H∩o.f ⁻¹' (x.1.dom (τ x.1))
      ∃ diffExt : ℂ→ℝ,Harmonic A diffExt ∧ ContinuousOn (targetMean x) A ∧
        (∀ z∈A,x.1.survivorMean o.a q b C (τ x.1) (o.f z)-o.a.harmonic q C (o.f z)-diffExt z+
          o.word.mean q z=targetMean x z) ∧
        ∀ (ψ : HTest),tsupport (ψ : ℂ→ℝ)⊆A→∀ η : ℕ→HTest,
          (∀ n,tsupport (η n : ℂ→ℝ)⊆A)→
          Tendsto (fun n=>greenCov A (ψ-dirTest (η n)) (ψ-dirTest (η n))) atTop (𝓝 0)→
          Tendsto (fun n=>energy QuantumZipper.H (η n)) atTop (𝓝 (greenCov A ψ ψ)) ∧
          Tendsto (fun n=>∫ z,uShift z*dirTest (η n) z) atTop (𝓝 (∫ z,(uShift z+diffExt z)*ψ z)))
    (hQ_dir :
      let hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
      let recd := fun x : DiskPair => x.1.record o.a (τ x.1)
      let A := fun x : DiskPair => QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (τ x.1))
      ∀ η : HTest, ∀ᵐ x ∂Q, tsupport (η : ℂ → ℝ) ⊆ A x →
        condExp (readSigma Q recd) Q (fun y => cis (pulledCentered o q C hz_pos y (dirTest η))) x =
          charGaussian (-∫ z, uShift z * dirTest η z) (energy QuantumZipper.H η))
    (ψ : HTest) :
    let hz_pos : 0 < o.z.im := by linarith [hv.2.1, hv.2.2.1]
    let recd := fun x : DiskPair => x.1.record o.a (τ x.1)
    let A := fun x : DiskPair => QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (τ x.1))
    ∀ᵐ x ∂Q, tsupport (ψ : ℂ → ℝ) ⊆ A x →
      condExp (readSigma Q recd) Q (fun y => cis (tiltedFieldOfShift o q C uShift hz_pos y ψ)) x =
        charGaussian
          (∫ z, targetMean x z * ψ z)
          (greenCov (A x) ψ ψ) := by
  intro hz_pos recd A
  haveI : IsProbabilityMeasure J := hDS.1
  have ho := opening_full_disk o hz_pos
  let H_ℍ := pulledCentered o q C hz_pos
  let h' := tiltedFieldOfShift o q C uShift hz_pos
  -- Equality of `readSigma Q recd` and `readSigma J recd` since `Q ~ J`!
  have hread_eq : readSigma Q recd = readSigma J recd := by
    unfold readSigma
    congr 1; ext S; simp only [mem_setOf_eq, Known]
    constructor <;> rintro ⟨hSm, B, hBm, hBae⟩ <;> refine ⟨hSm, B, hBm, ?_⟩
    · exact hEquiv.2.ae_le hBae
    · exact hEquiv.1.ae_le hBae
  have hread_le : readSigma J recd ≤ Prod.instMeasurableSpace :=
    MeasurableSpace.generateFrom_le fun _ h => h.1
  have hreadQ_le : readSigma Q recd ≤ Prod.instMeasurableSpace := hread_eq ▸ hread_le
  -- `J`-a.e. and `Q`-a.e. pathwise regularity from `ae_radial_solves_all` + `DiskSurvival`!
  have hPath_J : ∀ᵐ x ∂J,
      x.1.life = ⊤ ∧ x.1.valid ∧ Continuous x.1.W ∧ (∀ i, Continuous (x.1.V i)) ∧
      x.1.W 0 = o.a.w ∧ (∀ i : o.a.Idx, x.1.V i.val 0 = o.a.v i) ∧
      (∀ (i : o.a.Idx) (T : ℝ≥0), (T : ℝ≥0∞) ≤ x.1.life →
        GapOn (fun s => x.1.W s.toNNReal) (fun s => x.1.gap o.a i s.toNNReal) T) ∧
      τ x.1 ≤ tEnd x.1 := by
    have hrad := ae_of_ae_map measurable_fst.aemeasurable
      (hDS.2.1.1.symm ▸ ae_radial_solves_all (μ := b / Real.sqrt q) hq hv.1)
    filter_upwards [hDS.2.2.1, hrad, hEquiv.2.ae_le (by
      filter_upwards [hτ_le] with x hx; exact hx)] with x hlife hrad' hle
    exact ⟨hlife, hrad'.1, hrad'.2.1, hrad'.2.2.1, hrad'.2.2.2.1, hrad'.2.2.2.2.1, hrad'.2.2.2.2.2, hle⟩
  have hPath_Q := hEquiv.1.ae_eq (by
    filter_upwards [hPath_J] with x hx; exact eq_true hx)
  -- Push-forward helper: for every `φ : HTest`, `φ_D := confPushTest ho φ` satisfies
  -- `H_ℍ y φ = y.2 φ_D - ∫ o.a.harmonic (o.f z) * φ z` and `greenCov (x.1.dom (τ x.1)) φ_D φ_D = greenCov (A x) φ φ`!
  have hloc_ha : LocallyIntegrableOn (o.a.harmonic q C) (points dWin) :=
    ContinuousOn.locallyIntegrableOn
      (fun z hzD => (N21_1.harmonic_harmonic o.a q C z (interior_subset hzD)).1.continuousAt.continuousWithinAt)
      dWin.isOpen.measurableSet
  let pushT : HTest → DiskTest := fun φ => confPushTest ho φ
  have hcis_meas : Measurable cis := by
    have : cis = fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) := rfl
    rw [this]; fun_prop
  have hH_eq_push : ∀ (φ : HTest) (y : DiskPair),
      H_ℍ y φ = y.2 (pushT φ) - ∫ z, o.a.harmonic q C (o.f z) * φ z := fun φ y => by
    dsimp only [H_ℍ, pulledCentered, pushT]
    rw [distPullback_apply (hφ := ho), ContinuousLinearMap.sub_apply, N25_2.regular_apply hloc_ha,
      SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest ho φ (o.a.harmonic q C)]
  have hpush_supp : ∀ (φ : HTest) (x : DiskPair),
      tsupport (φ : ℂ → ℝ) ⊆ A x → tsupport (pushT φ : ℂ → ℝ) ⊆ x.1.dom (τ x.1) := fun φ x hsub y hy => by
    obtain ⟨z, hz, rfl⟩ := InteractingSLE.WangWu.tsupport_confPushTest_subset ho φ hy
    exact (hsub hz).2
  have hpush_gc : ∀ (φ : HTest) (x : DiskPair), Continuous x.1.W →
      greenCov (x.1.dom (τ x.1)) (pushT φ) (pushT φ) = greenCov (A x) φ φ := fun φ x hWc => by
    have hdom_open : IsOpen (x.1.dom (τ x.1)) :=
      RadGen.isOpen_radialDomain (hWc.comp continuous_real_toNNReal).continuousOn
    have hA_open' : IsOpen (A x) :=
      ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hdom_open
    have hdom_sub : x.1.dom (τ x.1) ⊆ D := fun z ⟨y, hy⟩ => by
      have := hy.2.1 (left_mem_Icc.2 (τ x.1).2); rwa [hy.1] at this
    have himg : o.f '' A x = x.1.dom (τ x.1) := by
      ext v; constructor
      · rintro ⟨z, ⟨_, hzv⟩, rfl⟩; exact hzv
      · intro hv
        have hvD : v ∈ points dWin := by
          change v ∈ interior D; rw [show D = Metric.ball 0 1 from rfl, isOpen_ball.interior_eq]; exact hdom_sub hv
        obtain ⟨z, hzH, hzv⟩ := ho.2.surjOn hvD
        exact ⟨z, ⟨hzH, show o.f z ∈ x.1.dom (τ x.1) by rwa [hzv]⟩, hzv⟩
    exact N4_1.greenCov_subdomain_transport ho (fun z hz => by
        show z ∈ QuantumZipper.H; exact hz.1)
      hA_open' hdom_open himg φ φ
  -- `J`-conditional char function of `H_ℍ y φ` for every `φ : HTest`!
  have hJ_cond_H : ∀ φ : HTest, ∀ᵐ x ∂J, tsupport (φ : ℂ → ℝ) ⊆ A x →
      condExp (readSigma J recd) J (fun y => cis (H_ℍ y φ)) x =
        charGaussian (against (x.1.survivorMean o.a q b C (τ x.1)) (pushT φ) -
          ∫ z, o.a.harmonic q C (o.f z) * φ z) (greenCov (A x) φ φ) := by
    intro φ
    let c₀ : ℝ := ∫ z, o.a.harmonic q C (o.f z) * φ z
    have hfac : condExp (readSigma J recd) J (fun y => cis (H_ℍ y φ)) =ᵐ[J]
        fun x => cis (-c₀) * condExp (readSigma J recd) J (fun y => cis (y.2 (pushT φ))) x := by
      have heq : (fun y => cis (H_ℍ y φ)) = fun y => cis (-c₀) * cis (y.2 (pushT φ)) := funext fun y => by
        rw [hH_eq_push φ y, ← N21_2.cis_add]; congr 1; ring
      rw [heq]
      exact (condExp_smul (cis (-c₀)) (fun y => cis (y.2 (pushT φ))) (readSigma J recd) (μ := J)).trans
        (ae_of_all _ fun _ => rfl)
    have hDS_φ := (hDS.2.2.2 τ hτ).2 (pushT φ)
    filter_upwards [hfac, hDS_φ, hPath_J] with x hfx hds hpx hsub
    rw [hfx, hds (hpush_supp φ x hsub), hpush_gc φ x hpx.2.2.1]
    unfold cis charGaussian
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  -- `readSigma J recd`-measurable set `E_sub φ` =ᵐ[J] `{x | tsupport φ ⊆ A x}` for EVERY `φ : HTest`!
  have hE_ex : ∀ φ : HTest, ∃ E : Set DiskPair, MeasurableSet[readSigma J recd] E ∧
      E =ᵐ[J] {x : DiskPair | tsupport (φ : ℂ → ℝ) ⊆ A x} := fun φ => by
    let Kφ : Set ℂ := o.f '' tsupport (φ : ℂ → ℝ)
    have hK_comp : IsCompact Kφ :=
      φ.hasCompactSupport.image_of_continuousOn (ho.1.continuousOn.mono φ.tsupport_subset)
    have hK_D : Kφ ⊆ D := by
      rintro _ ⟨z, hz, rfl⟩
      simpa [points, dWin, isOpen_ball.interior_eq] using interior_subset (ho.2.mapsTo (φ.tsupport_subset hz))
    obtain ⟨E, hEm, hEae⟩ := exists_readSigma_subset_dom hq hv.1.1 hDS hτ hK_comp hK_D
    refine ⟨E, hEm, hEae.trans (ae_of_all _ fun x => ?_)⟩
    simp only [eq_iff_iff, mem_setOf_eq, Kφ, A]
    exact ⟨fun h z hz => ⟨φ.tsupport_subset hz, h ⟨z, hz, rfl⟩⟩, fun h y hy => by
      rcases hy with ⟨z, hz, rfl⟩; exact (h hz).2⟩
  choose E_sub hE_sub_m hE_sub_ae using hE_ex
  -- `readSigma J recd`-measurable variance `v_m φ` =ᵐ[J] `greenCov (A x) φ φ` on `{tsupport φ ⊆ A x}`!
  let v_m : HTest → DiskPair → ℝ := fun φ x =>
    -2 * Real.log ‖condExp (readSigma J recd) J (fun y => cis (H_ℍ y φ)) x‖
  have hv_m_meas : ∀ φ : HTest, Measurable[readSigma J recd] (v_m φ) := fun φ => by
    letI : MeasurableSpace DiskPair := readSigma J recd
    exact measurable_const.mul (Real.measurable_log.comp (stronglyMeasurable_condExp.measurable.norm))
  have hv_m_ae : ∀ φ : HTest, ∀ᵐ x ∂J, tsupport (φ : ℂ → ℝ) ⊆ A x → v_m φ x = greenCov (A x) φ φ := by
    intro φ
    filter_upwards [hJ_cond_H φ] with x hx hsub
    rw [show v_m φ x = -2 * Real.log ‖condExp (readSigma J recd) J (fun y => cis (H_ℍ y φ)) x‖ from rfl, hx hsub]
    unfold charGaussian
    rw [Complex.norm_exp]
    have hre : (Complex.I * ↑(against (x.1.survivorMean o.a q b C (τ x.1)) (pushT φ) -
        ∫ z, o.a.harmonic q C (o.f z) * φ z) - ↑(greenCov (A x) φ φ) / 2).re = -greenCov (A x) φ φ / 2 := by
      simp [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre, Real.log_exp]; ring
  -- `readSigma J recd`-measurable phase `phase_m x` =ᵐ[J] `cis (μ_Δ x)` on `{tsupport ψ ⊆ A x}`!
  let phase_m : DiskPair → ℂ := fun x =>
    (Real.exp (v_m ψ x / 2) : ℂ) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y ψ)) x
  have hphase_meas : Measurable[readSigma J recd] phase_m :=
    (Complex.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp ((hv_m_meas ψ).div_const 2))).mul
      stronglyMeasurable_condExp.measurable
  have hphase_ae : ∀ᵐ x ∂J, tsupport (ψ : ℂ → ℝ) ⊆ A x →
      phase_m x = cis (against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
        ∫ z, o.a.harmonic q C (o.f z) * ψ z) := by
    filter_upwards [hJ_cond_H ψ, hv_m_ae ψ] with x hx hvx hsub
    dsimp only [phase_m]
    rw [hx hsub, hvx hsub]
    unfold charGaussian cis
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  -- `readSigma J recd`-measurable index `k_n x : ℕ` with `tsupport (testFamH (k_n x)) ⊆ A x` and
  -- `greenCov (A x) (ψ - dirTest (testFamH (k_n x)))² < 1 / (n + 1)^2`!
  let goodJ : ℕ → ℕ → Set DiskPair := fun n j =>
    E_sub (testFamH j) ∩ {x | v_m (ψ - dirTest (testFamH j)) x < 1 / ((n : ℝ) + 1) ^ 2}
  have hgoodJ_m : ∀ n j, MeasurableSet[readSigma J recd] (goodJ n j) := fun n j =>
    (hE_sub_m (testFamH j)).inter (measurableSet_lt (hv_m_meas _) measurable_const)
  let k_n : ℕ → DiskPair → ℕ := fun n x =>
    if h : ∃ j : ℕ, x ∈ goodJ n j then Nat.find h else 0
  let slice : ℕ → ℕ → Set DiskPair := fun n j =>
    E_sub ψ ∩ goodJ n j ∩ ⋂ (m : ℕ) (_ : m < j), (goodJ n m)ᶜ
  have hslice_m : ∀ n j, MeasurableSet[readSigma J recd] (slice n j) := fun n j =>
    ((hE_sub_m ψ).inter (hgoodJ_m n j)).inter
      (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hgoodJ_m n m).compl)
  have hslice_disj : ∀ n, Pairwise (Function.onFun Disjoint (slice n)) := by
    intro n i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (mem_iInter.1 (mem_iInter.1 hxj.2 i) hlt) hxi.1.2
    · exact (mem_iInter.1 (mem_iInter.1 hxi.2 j) hgt) hxj.1.2
  have hslice_eq : ∀ n j x, x ∈ slice n j → k_n n x = j := by
    intro n j x hx
    have hex : ∃ m, x ∈ goodJ n m := ⟨j, hx.1.2⟩
    dsimp only [k_n]; rw [dif_pos hex, Nat.find_eq_iff]
    exact ⟨hx.1.2, fun m hm => mem_iInter.1 (mem_iInter.1 hx.2 m) hm⟩
  -- `J`-a.e. on `E_sub ψ`, `∃ j, x ∈ goodJ n j` (so `⋃ j, slice n j =ᵐ[J] E_sub ψ`)!
  have hcov_ae : ∀ n, ∀ᵐ x ∂J, x ∈ E_sub ψ → ∃ j : ℕ, x ∈ slice n j := by
    intro n
    have hall_E : ∀ᵐ x ∂J, ∀ j : ℕ, (x ∈ E_sub (testFamH j) ↔ tsupport (testFamH j : ℂ → ℝ) ⊆ A x) :=
      ae_all_iff.2 fun j => by
        filter_upwards [hE_sub_ae (testFamH j)] with x hx; simpa using hx
    have hall_v : ∀ᵐ x ∂J, ∀ j : ℕ, tsupport ((ψ - dirTest (testFamH j) : HTest) : ℂ → ℝ) ⊆ A x →
        v_m (ψ - dirTest (testFamH j)) x = greenCov (A x) (ψ - dirTest (testFamH j)) (ψ - dirTest (testFamH j)) :=
      ae_all_iff.2 fun j => hv_m_ae (ψ - dirTest (testFamH j))
    filter_upwards [hPath_J, hE_sub_ae ψ, hall_E, hall_v] with x hpx hEψ hEj hvj hxE
    have hψA : tsupport (ψ : ℂ → ℝ) ⊆ A x := by simpa using hEψ.mp hxE
    have hA_open : IsOpen (A x) :=
      ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
        (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)
    obtain ⟨j₀, hj₀A, hj₀v⟩ := exists_testFamH_greenCov_lt hA_open inter_subset_left ψ
      (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2)
    have hsub_diff : tsupport ((ψ - dirTest (testFamH j₀) : HTest) : ℂ → ℝ) ⊆ A x := by
      have hdt_sub : tsupport (dirTest (testFamH j₀) : ℂ → ℝ) ⊆ tsupport (testFamH j₀ : ℂ → ℝ) := by
        refine closure_minimal (fun w hw => ?_) isClosed_closure
        rw [Function.mem_support] at hw; by_contra hnot
        exact hw (by rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq ((testFamH j₀).contDiff.of_le (by simp)),
          (InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hnot)).self_of_nhds]; simp [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const])
      exact (tsupport_sub (ψ : ℂ → ℝ) (dirTest (testFamH j₀) : ℂ → ℝ)).trans
        (union_subset hψA (hdt_sub.trans hj₀A))
    have hex : ∃ j, x ∈ goodJ n j := ⟨j₀, (hEj j₀).2 hj₀A, by show v_m _ x < _; rw [hvj j₀ hsub_diff]; exact hj₀v⟩
    let j := Nat.find hex
    refine ⟨j, ⟨hxE, Nat.find_spec hex⟩, mem_iInter.2 fun m => mem_iInter.2 fun hm => Nat.find_min hex hm⟩
  have hkn_meas : ∀ n, Measurable[readSigma J recd] (k_n n) := fun n => by
    letI : MeasurableSpace DiskPair := readSigma J recd
    refine measurable_to_countable' fun j => ?_
    by_cases hj : j = 0
    · subst hj
      have heq : k_n n ⁻¹' {0} = goodJ n 0 ∪ (⋃ m, goodJ n m)ᶜ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
        dsimp only [k_n]
        by_cases h : ∃ m, x ∈ goodJ n m
        · rw [dif_pos h, Nat.find_eq_zero]; simp [h]
        · rw [dif_neg h]; simp [h]
      rw [heq]; exact (hgoodJ_m n 0).union (MeasurableSet.iUnion (hgoodJ_m n)).compl
    · have heq : k_n n ⁻¹' {j} = goodJ n j ∩ ⋂ (m : ℕ) (_ : m < j), (goodJ n m)ᶜ := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff]
        dsimp only [k_n]
        by_cases h : ∃ m, x ∈ goodJ n m
        · rw [dif_pos h, Nat.find_eq_iff]
        · rw [dif_neg h]
          constructor
          · intro h0; exact absurd h0.symm hj
          · rintro ⟨hxj, -⟩; exact absurd ⟨j, hxj⟩ h
      rw [heq]; exact (hgoodJ_m n j).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hgoodJ_m n m).compl)
  -- Define `f_n x := (⋃ j, slice n j).indicator (fun y => phase_m y * cis (H_ℍ y (dirTest (testFamH (k_n n y))))) x`
  -- and `f_lim x := (E_sub ψ).indicator (fun y => cis (H_ℍ y ψ)) x`!
  let f_n : ℕ → DiskPair → ℂ := fun n x =>
    (⋃ j, slice n j).indicator (fun y => phase_m y * cis (H_ℍ y (dirTest (testFamH (k_n n y))))) x
  let f_lim : DiskPair → ℂ := (E_sub ψ).indicator (fun y => cis (H_ℍ y ψ))
  have hH_meas : Measurable H_ℍ := measurable_pulledCentered o q C hz_pos
  have hf_n_meas : ∀ n, Measurable (f_n n) := fun n => by
    have hunion_m : MeasurableSet (⋃ j, slice n j) := MeasurableSet.iUnion fun j => hread_le _ (hslice_m n j)
    refine Measurable.indicator ?_ hunion_m
    have hH_kn : Measurable (fun y : DiskPair => H_ℍ y (dirTest (testFamH (k_n n y)))) := by
      intro s hs
      have heq : (fun y : DiskPair => H_ℍ y (dirTest (testFamH (k_n n y)))) ⁻¹' s =
          ⋃ j : ℕ, (k_n n ⁻¹' {j}) ∩ ((fun y => H_ℍ y (dirTest (testFamH j))) ⁻¹' s) := by
        ext y; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
        exact ⟨fun hy => ⟨k_n n y, rfl, hy⟩, fun ⟨j, hj, hy⟩ => hj ▸ hy⟩
      rw [heq]
      refine MeasurableSet.iUnion fun j => (hread_le _ ((hkn_meas n) (measurableSet_singleton j))).inter ?_
      exact ((N25_2.measurable_eval (dirTest (testFamH j))).comp hH_meas) hs
    exact (hphase_meas.mono hread_le le_rfl).mul (hcis_meas.comp hH_kn)
  have hf_lim_meas : Measurable f_lim :=
    (hcis_meas.comp ((N25_2.measurable_eval ψ).comp hH_meas)).indicator (hread_le _ (hE_sub_m ψ))
  -- Pointwise norm bound `‖f_n n x‖ ≤ 1` `J`-a.e. (and `Q`-a.e.)!
  have hphase_norm_ae : ∀ᵐ x ∂J, x ∈ E_sub ψ → ‖phase_m x‖ = 1 := by
    filter_upwards [hphase_ae, hE_sub_ae ψ] with x hpx hEψ hxE
    rw [hpx (by simpa using hEψ.mp hxE)]
    exact norm_cis _
  -- **Step 2e**: `L²(J)` convergence `∫ ‖f_lim - f_n n‖^2 ∂J ≤ 1 / (n + 1)^2`!
  -- First, for each `j`, `against (r.survivorMean o.a q b C t) (pushT (dirTest (testFamH j))) - ∫ o.a.harmonic (o.f z) * dirTest (testFamH j) z = 0`
  -- on `tsupport (testFamH j) ⊆ A x` because `r.survivorMean ∘ o.f - o.a.harmonic ∘ o.f` is harmonic on `A x`!
  have hharm_kill : ∀ (j : ℕ) (x : DiskPair),
      x.1.life = ⊤ → x.1.valid → Continuous x.1.W →
      tsupport (testFamH j : ℂ → ℝ) ⊆ A x →
      against (x.1.survivorMean o.a q b C (τ x.1)) (pushT (dirTest (testFamH j))) -
        ∫ z, o.a.harmonic q C (o.f z) * dirTest (testFamH j) z = 0 := by
    intro j x hlife hval hWc hjA
    have hWct : ContinuousOn (fun s : ℝ => x.1.W s.toNNReal) (Icc 0 (τ x.1 : ℝ)) :=
      (hWc.comp continuous_real_toNNReal).continuousOn
    have hdom_open : IsOpen (x.1.dom (τ x.1)) := RadGen.isOpen_radialDomain hWct
    have hA_open : IsOpen (A x) := ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H hdom_open
    have hsurv_dom : Harmonic (x.1.dom (τ x.1)) (x.1.survivorMean o.a q b C (τ x.1)) := by
      have hrg_d : DifferentiableOn ℂ (x.1.g (τ x.1)) (x.1.dom (τ x.1)) := fun z hz =>
        (N21_1Pair.radialMap_deriv_inverse hWct hz).differentiableAt.differentiableWithinAt
      have hrg_maps : MapsTo (x.1.g (τ x.1)) (x.1.dom (τ x.1)) D :=
        fun _ hz => radialMap_mem hz
      have h1 : Harmonic (x.1.dom (τ x.1)) (fun v => (x.1.atCut o.a (τ x.1)).harmonic q C (x.1.g (τ x.1) v)) :=
        LQGMetric.harmonicOnNhd_comp_holo RadGen.isOpen_D hdom_open
          (N21_1.harmonic_harmonic (x.1.atCut o.a (τ x.1)) q C) hrg_d hrg_maps
      have hlr_d := (N21_1Pair.radialMap_logRatio_spec (W := x.1.W) (T := τ x.1) hWct).1
      have hld_d := (N21_1Pair.radialMap_logDeriv_spec (W := x.1.W) (T := τ x.1) hWct).1
      intro v hv
      exact (((h1 v hv).add ((hlr_d.analyticOnNhd hdom_open v hv).harmonicAt_im.const_smul (c := _))).sub
        ((hld_d.analyticOnNhd hdom_open v hv).harmonicAt_im.const_smul (c := _))).add
        ((hlr_d.analyticOnNhd hdom_open v hv).harmonicAt_re.const_smul (c := _))
    let g_harm : ℂ → ℝ := fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) - o.a.harmonic q C (o.f z)
    have hg_harm : Harmonic (A x) g_harm := by
      have h1 : Harmonic (A x) (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z)) :=
        LQGMetric.harmonicOnNhd_comp_holo hdom_open hA_open hsurv_dom
          (ho.1.mono inter_subset_left) (fun z hz => hz.2)
      have h2 : Harmonic (A x) (fun z => o.a.harmonic q C (o.f z)) :=
        LQGMetric.harmonicOnNhd_comp_holo RadGen.isOpen_D hA_open (N21_1.harmonic_harmonic o.a q C)
          (ho.1.mono inter_subset_left) (fun z hz => interior_subset (ho.2.mapsTo hz.1))
      intro z hz; exact (h1 z hz).sub (h2 z hz)
    -- Rewrite LHS as `∫ z, g_harm z * dirTest (testFamH j) z` via `integral_mul_confPushTest`!
    have hdt_sub : tsupport (dirTest (testFamH j) : ℂ → ℝ) ⊆ tsupport (testFamH j : ℂ → ℝ) := by
      refine closure_minimal (fun w hw => ?_) isClosed_closure
      rw [Function.mem_support] at hw; by_contra hnot
      exact hw (by rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq ((testFamH j).contDiff.of_le (by simp)),
        (InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hnot)).self_of_nhds]; simp [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const])
    have h1 : against (x.1.survivorMean o.a q b C (τ x.1)) (pushT (dirTest (testFamH j))) =
        ∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * dirTest (testFamH j) z := by
      unfold against pushT
      exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest ho (dirTest (testFamH j))
        (x.1.survivorMean o.a q b C (τ x.1))
    have hi1 : Integrable (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) * dirTest (testFamH j) z) := by
      have hcont : Continuous (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) * dirTest (testFamH j) z) := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hzA : z ∈ A x
        · exact ((hsurv_dom (o.f z) hzA.2).1.continuousAt.comp (ho.1.continuousOn.continuousAt
            (QuantumZipper.isOpen_H.mem_nhds hzA.1))).mul (dirTest (testFamH j)).continuous.continuousAt
        · exact (continuousAt_const (y := (0 : ℝ))).congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
            hzA (hjA (hdt_sub hm))) fun w hw => by simp [hw])
      exact hcont.integrable_of_hasCompactSupport ((dirTest (testFamH j)).hasCompactSupport.mul_left)
    have hi2 : Integrable (fun z => o.a.harmonic q C (o.f z) * dirTest (testFamH j) z) := by
      have hcont : Continuous (fun z => o.a.harmonic q C (o.f z) * dirTest (testFamH j) z) := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hzH : z ∈ QuantumZipper.H
        · exact ((N21_1.harmonic_harmonic o.a q C (o.f z) (interior_subset (ho.2.mapsTo hzH))).1.continuousAt.comp
            (ho.1.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hzH))).mul (dirTest (testFamH j)).continuous.continuousAt
        · exact (continuousAt_const (y := (0 : ℝ))).congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
            hzH ((dirTest (testFamH j)).tsupport_subset hm)) fun w hw => by simp [hw])
      exact hcont.integrable_of_hasCompactSupport ((dirTest (testFamH j)).hasCompactSupport.mul_left)
    rw [h1, ← integral_sub hi1 hi2]
    have hsub_eq : (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) * dirTest (testFamH j) z -
        o.a.harmonic q C (o.f z) * dirTest (testFamH j) z) =
        fun z => g_harm z * dirTest (testFamH j) z := funext fun z => by dsimp only [g_harm]; ring
    rw [hsub_eq]
    -- Green's identity with smooth cutoff `χ` (`= 1` on open `O ⊇ tsupport (testFamH j)`, `tsupport χ ⊆ A x`)!
    obtain ⟨O, hO_open, hηO, hO_sub, hO_comp⟩ :=
      exists_open_between_and_isCompact_closure (testFamH j).hasCompactSupport hA_open hjA
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_supp, hχ_one⟩ := InteractingSLE.GFF.exists_cutoff hO_comp hA_open hO_sub
    let w : ℂ → ℝ := fun z => χ z * g_harm z
    have hw_cd : ContDiff ℝ 2 w := by
      rw [contDiff_iff_contDiffAt]; intro z
      by_cases hzA : z ∈ A x
      · exact ((hχ_cd.of_le (by simp)).contDiffAt).mul (hg_harm z hzA).1
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm => hzA (hχ_supp hm)) fun y hy => by simp [w, hy])
    have hw_cs : HasCompactSupport w := hχ_cs.mul_right
    have hF1 := QuantumZipper.K3.integral_gradInner_eq_neg_integral_mul_laplacian
      (hw_cd.of_le (by simp)) ((testFamH j).contDiff.of_le (by simp)) (testFamH j).hasCompactSupport
    have hF2 := QuantumZipper.K3.integral_gradInner_eq_neg_integral_mul_laplacian
      ((testFamH j).contDiff.of_le (by simp)) hw_cd hw_cs
    simp only [QuantumZipper.K3.gradInner_comm_k3 w (testFamH j : ℂ → ℝ)] at hF1
    have hlap_eq : ∫ z, w z * Laplacian.laplacian (testFamH j : ℂ → ℝ) z =
        ∫ z, (testFamH j : ℂ → ℝ) z * Laplacian.laplacian w z := by linarith
    have hlap_w_zero : ∀ z, (testFamH j : ℂ → ℝ) z * Laplacian.laplacian w z = 0 := fun z => by
      by_cases hts : z ∈ tsupport (testFamH j : ℂ → ℝ)
      · have hev : w =ᶠ[𝓝 z] g_harm :=
          Eventually.mono (hO_open.mem_nhds (hηO hts)) fun y hy => by simp [w, hχ_one (subset_closure hy)]
        have hΔ0 : Laplacian.laplacian w z = 0 := by
          rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds]; exact (hg_harm z (hjA hts)).2.self_of_nhds
        rw [hΔ0, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hts, zero_mul]
    have h_int_w : ∫ z, w z * Laplacian.laplacian (testFamH j : ℂ → ℝ) z = 0 := by
      rw [hlap_eq]; simp [hlap_w_zero]
    have hdt_eq : (fun z => g_harm z * dirTest (testFamH j) z) =
        fun z => (-(2 * π)⁻¹) * (w z * Laplacian.laplacian (testFamH j : ℂ → ℝ) z) := funext fun z => by
      rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq ((testFamH j).contDiff.of_le (by simp))]
      by_cases hts : z ∈ tsupport (testFamH j : ℂ → ℝ)
      · simp only [w, hχ_one (subset_closure (hηO hts)), Pi.one_apply, one_mul]; field_simp [Real.pi_ne_zero]
      · have hΔ0 : Laplacian.laplacian (testFamH j : ℂ → ℝ) z = 0 := by
          rw [(InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hts)).self_of_nhds]
          simp [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const]
        simp [hΔ0]
    rw [hdt_eq, integral_const_mul, h_int_w, mul_zero]
  -- Now bound `∫⁻ x, ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2) ∂J ≤ ENNReal.ofReal (1 / (n + 1)^2)`!
  have hL2_bd : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2) ∂J ≤
      ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hpiece_eq : ∀ᵐ x ∂J,
        ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2) =
        ∑' j : ℕ, (slice n j).indicator (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH j)))‖ ^ 2)) x := by
      filter_upwards [hcov_ae n] with x hcx
      by_cases hxE : x ∈ E_sub ψ
      · obtain ⟨j, hxj⟩ := hcx hxE
        have hmem_u : x ∈ ⋃ m, slice n m := mem_iUnion.2 ⟨j, hxj⟩
        have htsum : (∑' m : ℕ, (slice n m).indicator
            (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH m)))‖ ^ 2)) x) =
            ENNReal.ofReal (‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ^ 2) := by
          rw [tsum_eq_single j]
          · exact indicator_of_mem hxj _
          · intro m hmj
            exact indicator_of_notMem (fun hxm => Set.disjoint_left.1 (hslice_disj n hmj) hxm hxj) _
        rw [htsum]; dsimp only [f_lim, f_n]
        rw [indicator_of_mem hxE, indicator_of_mem hmem_u, hslice_eq n j x hxj]
      · have hnot_u : x ∉ ⋃ m, slice n m := fun h => by
          obtain ⟨m, hm⟩ := mem_iUnion.1 h; exact hxE hm.1.1
        have htsum : (∑' m : ℕ, (slice n m).indicator
            (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH m)))‖ ^ 2)) x) = 0 := by
          refine ENNReal.tsum_eq_zero.2 fun m => indicator_of_notMem (fun hm => hxE hm.1.1) _
        rw [htsum]; dsimp only [f_lim, f_n]
        rw [indicator_of_notMem hxE, indicator_of_notMem hnot_u, sub_self, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    have hlt_j := lintegral_tsum (μ := J) (f := fun j x => (slice n j).indicator
      (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH j)))‖ ^ 2)) x)
      (fun j => ((ENNReal.measurable_ofReal.comp (((hcis_meas.comp ((N25_2.measurable_eval ψ).comp hH_meas)).sub
        ((hphase_meas.mono hread_le le_rfl).mul (hcis_meas.comp ((N25_2.measurable_eval _).comp hH_meas)))).norm.pow_const 2)).indicator
        (hread_le _ (hslice_m n j))).aemeasurable)
    rw [lintegral_congr_ae hpiece_eq, hlt_j]
    -- Bound each slice `j` by `ENNReal.ofReal (1 / (n + 1)^2) * J (slice n j)`!
    have hslice_bd : ∀ j : ℕ,
        ∫⁻ x, (slice n j).indicator (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH j)))‖ ^ 2)) x ∂J ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * J (slice n j) := by
      intro j
      rw [lintegral_indicator (hread_le _ (hslice_m n j))]
      let φj : HTest := ψ - dirTest (testFamH j)
      have hnorm_id : ∀ᵐ x ∂J.restrict (slice n j),
          ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ^ 2 =
          2 - 2 * (star (phase_m x) * cis (H_ℍ x φj)).re := by
        filter_upwards [ae_restrict_of_ae hphase_norm_ae, ae_restrict_mem (hread_le _ (hslice_m n j))] with x hpn hxs
        have hp1 : ‖phase_m x‖ = 1 := hpn hxs.1.1
        have h1 : ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ =
            ‖star (phase_m x) * cis (H_ℍ x φj) - 1‖ := by
          have hmul : phase_m x * cis (H_ℍ x (dirTest (testFamH j))) * (star (phase_m x) * cis (H_ℍ x φj) - 1) =
              cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j))) := by
            have hpp : phase_m x * star (phase_m x) = 1 := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp1, one_pow, Complex.ofReal_one]
            have hcis : cis (H_ℍ x (dirTest (testFamH j))) * cis (H_ℍ x φj) = cis (H_ℍ x ψ) := by
              rw [← N21_2.cis_add]; congr 1
              dsimp only [φj]; rw [map_sub]; ring
            calc phase_m x * cis (H_ℍ x (dirTest (testFamH j))) * (star (phase_m x) * cis (H_ℍ x φj) - 1)
                = (phase_m x * star (phase_m x)) * (cis (H_ℍ x (dirTest (testFamH j))) * cis (H_ℍ x φj)) -
                  phase_m x * cis (H_ℍ x (dirTest (testFamH j))) := by ring
              _ = cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j))) := by rw [hpp, hcis, one_mul]
          rw [← hmul, norm_mul, norm_mul, hp1, one_mul, show ‖cis (H_ℍ x (dirTest (testFamH j)))‖ = 1 from norm_cis _, one_mul]
        rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul,
          Complex.star_def, Complex.normSq_conj, Complex.normSq_eq_norm_sq, hp1, one_pow, one_mul,
          Complex.normSq_eq_norm_sq, show ‖cis (H_ℍ x φj)‖ = 1 from norm_cis _, one_pow]
        simp [Complex.mul_re, Complex.one_re, Complex.one_im]
        ring
      have hInt_norm : IntegrableOn (fun x => ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ^ 2) (slice n j) J := by
        refine Integrable.mono' (integrableOn_const (C := (4 : ℝ)) (hs := measure_ne_top J _))
          ((((hcis_meas.comp ((N25_2.measurable_eval ψ).comp hH_meas)).sub
            ((hphase_meas.mono hread_le le_rfl).mul (hcis_meas.comp
            ((N25_2.measurable_eval _).comp hH_meas)))).norm.pow_const 2).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_of_ae hphase_norm_ae, ae_restrict_mem (hread_le _ (hslice_m n j))] with x hpn hxs
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have htri : ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ≤ 2 := by
          calc ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖
              ≤ ‖cis (H_ℍ x ψ)‖ + ‖phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ := norm_sub_le _ _
            _ = 1 + ‖phase_m x‖ * 1 := by rw [norm_mul, norm_cis, norm_cis]
            _ = 2 := by rw [hpn hxs.1.1]; norm_num
        nlinarith [norm_nonneg (cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j))))]
      rw [← ofReal_integral_eq_lintegral_ofReal hInt_norm (ae_of_all _ fun _ => sq_nonneg _)]
      -- Compute `∫ x in slice n j, (2 - 2 * (star (phase_m x) * cis (H_ℍ x φj)).re) ∂J` via `setIntegral_condExp`!
      have hprod_int : Integrable (fun x => (slice n j).indicator (fun y => star (phase_m y) * cis (H_ℍ y φj)) x) J := by
        refine (integrable_const (1 : ℝ)).mono'
          ((((Complex.continuous_conj.measurable.comp (hphase_meas.mono hread_le le_rfl)).mul
            (hcis_meas.comp ((N25_2.measurable_eval φj).comp hH_meas))).indicator
            (hread_le _ (hslice_m n j))).aestronglyMeasurable) ?_
        filter_upwards [hphase_norm_ae] with x hpn
        by_cases hxs : x ∈ slice n j
        · rw [indicator_of_mem hxs, norm_mul, norm_star, hpn hxs.1.1, norm_cis, mul_one]
        · rw [indicator_of_notMem hxs, norm_zero]; exact zero_le_one
      have hce_prod : ∫ x in slice n j, star (phase_m x) * cis (H_ℍ x φj) ∂J =
          ∫ x in slice n j, star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x ∂J := by
        have h1 : ∫ x in slice n j, star (phase_m x) * cis (H_ℍ x φj) ∂J =
            ∫ x in slice n j, (slice n j).indicator (fun y => star (phase_m y) * cis (H_ℍ y φj)) x ∂J := by
          rw [setIntegral_indicator (hread_le _ (hslice_m n j)), inter_self]
        rw [h1, ← setIntegral_condExp hread_le hprod_int (hslice_m n j)]
        have hpull : condExp (readSigma J recd) J
            (fun y => (slice n j).indicator (fun z => star (phase_m z) * cis (H_ℍ z φj)) y) =ᵐ[J]
            fun x => ((slice n j).indicator (fun z => star (phase_m z)) x) *
              condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x := by
          have heq : (fun y => (slice n j).indicator (fun z => star (phase_m z) * cis (H_ℍ z φj)) y) =
              fun y => ((slice n j).indicator (fun z => star (phase_m z)) y) * cis (H_ℍ y φj) := funext fun y => by
            by_cases hy : y ∈ slice n j <;> simp [hy]
          rw [heq]
          refine condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
            ((Complex.continuous_conj.measurable.comp hphase_meas).stronglyMeasurable.indicator (hslice_m n j))
            (by exact hprod_int.congr (ae_of_all _ fun y => by by_cases hy : y ∈ slice n j <;> simp [hy]))
            ((integrable_const (1 : ℝ)).mono' ((hcis_meas.comp
              ((N25_2.measurable_eval φj).comp hH_meas)).aestronglyMeasurable) (ae_of_all _ fun _ => by simp [cis]))
        refine setIntegral_congr_ae (hread_le _ (hslice_m n j)) ?_
        filter_upwards [hpull] with x hx hxs
        rw [hx, indicator_of_mem hxs]
      have hre_eval : ∀ᵐ x ∂J.restrict (slice n j),
          (star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x).re =
          Real.exp (-greenCov (A x) φj φj / 2) ∧ greenCov (A x) φj φj < 1 / ((n : ℝ) + 1) ^ 2 := by
        filter_upwards [ae_restrict_of_ae hPath_J, ae_restrict_of_ae (hE_sub_ae ψ),
          ae_restrict_of_ae (hE_sub_ae (testFamH j)), ae_restrict_of_ae hphase_ae,
          ae_restrict_of_ae (hJ_cond_H φj), ae_restrict_of_ae (hv_m_ae φj),
          ae_restrict_mem (hread_le _ (hslice_m n j))] with x hpx hEψ hEj hph hJφ hvφ hxs
        have hψA : tsupport (ψ : ℂ → ℝ) ⊆ A x := by simpa using hEψ.mp hxs.1.1
        have hjA : tsupport (testFamH j : ℂ → ℝ) ⊆ A x := by simpa using hEj.mp hxs.1.2.1
        have hdt_sub : tsupport (dirTest (testFamH j) : ℂ → ℝ) ⊆ tsupport (testFamH j : ℂ → ℝ) := by
          refine closure_minimal (fun w hw => ?_) isClosed_closure
          rw [Function.mem_support] at hw; by_contra hnot
          exact hw (by rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq ((testFamH j).contDiff.of_le (by simp)),
            (InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hnot)).self_of_nhds]; simp [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const])
        have hφA : tsupport (φj : ℂ → ℝ) ⊆ A x :=
          (tsupport_sub (ψ : ℂ → ℝ) (dirTest (testFamH j) : ℂ → ℝ)).trans (union_subset hψA (hdt_sub.trans hjA))
        have hkill := hharm_kill j x hpx.1 hpx.2.1 hpx.2.2.1 hjA
        have hmean_eq : against (x.1.survivorMean o.a q b C (τ x.1)) (pushT φj) -
            ∫ z, o.a.harmonic q C (o.f z) * φj z =
            against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
            ∫ z, o.a.harmonic q C (o.f z) * ψ z := by
          have hlin : pushT φj = pushT ψ - pushT (dirTest (testFamH j)) := map_sub (confPushTest ho) _ _
          have ha_lin : against (x.1.survivorMean o.a q b C (τ x.1)) (pushT φj) =
              against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
              against (x.1.survivorMean o.a q b C (τ x.1)) (pushT (dirTest (testFamH j))) := by
            unfold against; rw [hlin]
            have h1 : Integrable (fun z => x.1.survivorMean o.a q b C (τ x.1) z * pushT ψ z) := by
              -- Use `N25_2.regular_apply` / direct compact support continuity on `x.1.dom (τ x.1)`!
              have hWct : ContinuousOn (fun s : ℝ => x.1.W s.toNNReal) (Icc 0 (τ x.1 : ℝ)) :=
            (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn
              have hdom_open := RadGen.isOpen_radialDomain hWct
              have hsurv_c : ContinuousOn (x.1.survivorMean o.a q b C (τ x.1)) (x.1.dom (τ x.1)) := by
                have hrg_d : DifferentiableOn ℂ (x.1.g (τ x.1)) (x.1.dom (τ x.1)) :=
                  fun z hz => (N21_1Pair.radialMap_deriv_inverse hWct hz).differentiableAt.differentiableWithinAt
                have hrg_c : ContinuousOn (x.1.g (τ x.1)) (x.1.dom (τ x.1)) := hrg_d.continuousOn
                have hrg_m : MapsTo (x.1.g (τ x.1)) (x.1.dom (τ x.1)) D := fun _ hz => radialMap_mem hz
                have h1d : ContinuousOn ((x.1.atCut o.a (τ x.1)).harmonic q C) D :=
                  fun z hz => (N21_1.harmonic_harmonic (x.1.atCut o.a (τ x.1)) q C z hz).1.continuousAt.continuousWithinAt
                have h1 := h1d.comp hrg_c hrg_m
                have h2 := (N21_1Pair.radialMap_logRatio_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
                have h3 := (N21_1Pair.radialMap_logDeriv_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
                exact ((h1.add (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))).sub
                  (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h3))).add
                  (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h2))
              have hcont : Continuous (fun z => x.1.survivorMean o.a q b C (τ x.1) z * pushT ψ z) := by
                rw [continuous_iff_continuousAt]; intro z
                by_cases hzd : z ∈ x.1.dom (τ x.1)
                · exact (hsurv_c.continuousAt (hdom_open.mem_nhds hzd)).mul (pushT ψ).continuous.continuousAt
                · exact (continuousAt_const (y := (0 : ℝ))).congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
                    hzd (hpush_supp ψ x hψA hm)) fun w hw => by simp [hw])
              exact hcont.integrable_of_hasCompactSupport ((pushT ψ).hasCompactSupport.mul_left)
            have h2 : Integrable (fun z => x.1.survivorMean o.a q b C (τ x.1) z * pushT (dirTest (testFamH j)) z) := by
              have hWct : ContinuousOn (fun s : ℝ => x.1.W s.toNNReal) (Icc 0 (τ x.1 : ℝ)) :=
            (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn
              have hdom_open := RadGen.isOpen_radialDomain hWct
              have hsurv_c : ContinuousOn (x.1.survivorMean o.a q b C (τ x.1)) (x.1.dom (τ x.1)) := by
                have hrg_d : DifferentiableOn ℂ (x.1.g (τ x.1)) (x.1.dom (τ x.1)) :=
                  fun z hz => (N21_1Pair.radialMap_deriv_inverse hWct hz).differentiableAt.differentiableWithinAt
                have hrg_c : ContinuousOn (x.1.g (τ x.1)) (x.1.dom (τ x.1)) := hrg_d.continuousOn
                have hrg_m : MapsTo (x.1.g (τ x.1)) (x.1.dom (τ x.1)) D := fun _ hz => radialMap_mem hz
                have h1d : ContinuousOn ((x.1.atCut o.a (τ x.1)).harmonic q C) D :=
                  fun z hz => (N21_1.harmonic_harmonic (x.1.atCut o.a (τ x.1)) q C z hz).1.continuousAt.continuousWithinAt
                have h1 := h1d.comp hrg_c hrg_m
                have h2 := (N21_1Pair.radialMap_logRatio_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
                have h3 := (N21_1Pair.radialMap_logDeriv_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
                exact ((h1.add (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))).sub
                  (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h3))).add
                  (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h2))
              have hcont : Continuous (fun z => x.1.survivorMean o.a q b C (τ x.1) z * pushT (dirTest (testFamH j)) z) := by
                rw [continuous_iff_continuousAt]; intro z
                by_cases hzd : z ∈ x.1.dom (τ x.1)
                · exact (hsurv_c.continuousAt (hdom_open.mem_nhds hzd)).mul (pushT (dirTest (testFamH j))).continuous.continuousAt
                · exact (continuousAt_const (y := (0 : ℝ))).congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
                    hzd (hpush_supp (dirTest (testFamH j)) x (hdt_sub.trans hjA) hm)) fun w hw => by simp [hw])
              exact hcont.integrable_of_hasCompactSupport ((pushT (dirTest (testFamH j))).hasCompactSupport.mul_left)
            rw [← integral_sub h1 h2]
            exact integral_congr_ae (ae_of_all _ fun z => by simp [mul_sub])
          have hh_lin : ∫ z, o.a.harmonic q C (o.f z) * φj z =
              (∫ z, o.a.harmonic q C (o.f z) * ψ z) - ∫ z, o.a.harmonic q C (o.f z) * dirTest (testFamH j) z := by
            have hloc_ha : LocallyIntegrableOn (fun z => o.a.harmonic q C (o.f z)) (points hWin) :=
              ContinuousOn.locallyIntegrableOn
                (fun z hzH =>
                  (N21_1.harmonic_harmonic o.a q C (o.f z) (by
                    have h := ho.2.mapsTo hzH; change o.f z ∈ interior D at h
                    rwa [show D = Metric.ball 0 1 from rfl, isOpen_ball.interior_eq] at h)).1.continuousAt.continuousWithinAt.comp
                    (ho.1.continuousOn z hzH)
                    (fun _ hw => by
                      have h := ho.2.mapsTo hw; change o.f _ ∈ interior D at h
                      rwa [show D = Metric.ball 0 1 from rfl, isOpen_ball.interior_eq] at h))
                QuantumZipper.isOpen_H.measurableSet
            have h1 : Integrable (fun z => o.a.harmonic q C (o.f z) * ψ z) := N4_1.integrable_mul_test_locW hloc_ha ψ
            have h2 : Integrable (fun z => o.a.harmonic q C (o.f z) * dirTest (testFamH j) z) := N4_1.integrable_mul_test_locW hloc_ha (dirTest (testFamH j))
            rw [← integral_sub h1 h2]
            exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [φj]; simp [mul_sub])
          linarith
        rw [hph hψA, hJφ hφA, hmean_eq]
        refine ⟨?_, ?_⟩
        · unfold cis charGaussian
          have hst : star (Complex.exp (↑(against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
              ∫ z, o.a.harmonic q C (o.f z) * ψ z) * I)) =
              Complex.exp (-(↑(against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
              ∫ z, o.a.harmonic q C (o.f z) * ψ z) * I)) := by
            rw [Complex.star_def, ← Complex.exp_conj]; simp
          rw [hst, ← Complex.exp_add]
          have he : -(↑(against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
              ∫ z, o.a.harmonic q C (o.f z) * ψ z) * I) +
              (I * ↑(against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) -
              ∫ z, o.a.harmonic q C (o.f z) * ψ z) - ↑(greenCov (A x) φj φj) / 2) =
              ((-greenCov (A x) φj φj / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [he, ← Complex.ofReal_exp, Complex.ofReal_re]
        · rw [← hvφ hφA]; exact hxs.1.2.2
      have hInt_le : ∫ x in slice n j, ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ^ 2 ∂J ≤
          (1 / ((n : ℝ) + 1) ^ 2) * J.real (slice n j) := by
        rw [integral_congr_ae hnorm_id]
        have hi_re : IntegrableOn (fun x => (star (phase_m x) * cis (H_ℍ x φj)).re) (slice n j) J := by
          have h1 : IntegrableOn (fun x => ((slice n j).indicator (fun y => star (phase_m y) * cis (H_ℍ y φj)) x).re) (slice n j) J :=
            Complex.reCLM.integrable_comp (hprod_int.integrableOn (s := slice n j))
          exact IntegrableOn.congr_fun h1 (fun x hx => by simp [hx]) (hread_le _ (hslice_m n j))
        have hi_re_ce : IntegrableOn (fun x => (star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x).re) (slice n j) J := by
          have hm_re_ce : Measurable (fun x => (star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x).re) :=
            Complex.continuous_re.measurable.comp ((Complex.continuous_conj.measurable.comp (hphase_meas.mono hread_le le_rfl)).mul
              ((stronglyMeasurable_condExp (m := readSigma J recd) (μ := J)).measurable.mono hread_le le_rfl))
          refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _))
            hm_re_ce.aestronglyMeasurable ?_
          filter_upwards [hre_eval, ae_restrict_of_ae hPath_J] with x ⟨hx, _⟩ hpx
          rw [hx, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.2 (by
            have h0 : 0 ≤ greenCov (A x) φj φj := by
              have hA_open_x : IsOpen (A x) :=
                ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
                  (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)
              exact InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hA_open_x inter_subset_left φj
            linarith)
        have hre_comm1 : ∫ x in slice n j, (star (phase_m x) * cis (H_ℍ x φj)).re ∂J =
            (∫ x in slice n j, star (phase_m x) * cis (H_ℍ x φj) ∂J).re := by
          have h := Complex.reCLM.integral_comp_comm (IntegrableOn.congr_fun (hprod_int.integrableOn (s := slice n j))
            (fun x hx => indicator_of_mem hx _) (hread_le _ (hslice_m n j)))
          exact h
        have hce_int_slice : IntegrableOn (fun x => star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x) (slice n j) J := by
          have hm_ce : Measurable (fun x => star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x) :=
            (Complex.continuous_conj.measurable.comp (hphase_meas.mono hread_le le_rfl)).mul
              ((stronglyMeasurable_condExp (m := readSigma J recd) (μ := J)).measurable.mono hread_le le_rfl)
          refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_ne_top J _))
            hm_ce.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_of_ae hphase_norm_ae, ae_restrict_of_ae (hJ_cond_H φj),
            ae_restrict_of_ae (hE_sub_ae ψ), ae_restrict_of_ae (hE_sub_ae (testFamH j)),
            ae_restrict_of_ae hPath_J, ae_restrict_mem (hread_le _ (hslice_m n j))] with x hpn hJφ hEψ hEj hpx hxs
          have hψA : tsupport (ψ : ℂ → ℝ) ⊆ A x := by simpa using hEψ.mp hxs.1.1
          have hjA : tsupport (testFamH j : ℂ → ℝ) ⊆ A x := by simpa using hEj.mp hxs.1.2.1
          have hdt_sub : tsupport (dirTest (testFamH j) : ℂ → ℝ) ⊆ tsupport (testFamH j : ℂ → ℝ) := by
            refine closure_minimal (fun w hw => ?_) isClosed_closure
            rw [Function.mem_support] at hw; by_contra hnot
            exact hw (by rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq ((testFamH j).contDiff.of_le (by simp)),
              (InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hnot)).self_of_nhds]; simp [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const])
          have hφA : tsupport (φj : ℂ → ℝ) ⊆ A x :=
            (tsupport_sub (ψ : ℂ → ℝ) (dirTest (testFamH j) : ℂ → ℝ)).trans (union_subset hψA (hdt_sub.trans hjA))
          rw [norm_mul, norm_star, hpn hxs.1.1, one_mul, hJφ hφA]
          unfold charGaussian; rw [Complex.norm_exp]
          simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub, Complex.div_ofNat_re]
          exact Real.exp_le_one_iff.2 (by
            have h0 : 0 ≤ greenCov (A x) φj φj :=
              InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg
                (ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
                  (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn))
                inter_subset_left φj
            linarith)
        have hre_comm2 : (∫ x in slice n j, star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x ∂J).re =
            ∫ x in slice n j, (star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x).re ∂J :=
          (Complex.reCLM.integral_comp_comm hce_int_slice).symm
        rw [integral_sub (integrableOn_const (C := (2 : ℝ)) (hs := measure_ne_top J _)) (hi_re.const_mul 2),
          integral_const_mul, hre_comm1, hce_prod, hre_comm2,
          ← integral_const_mul, ← integral_sub (integrableOn_const (C := (2 : ℝ)) (hs := measure_ne_top J _)) (hi_re_ce.const_mul 2)]
        have hpt_le : ∀ᵐ x ∂J.restrict (slice n j),
            (2 : ℝ) - 2 * (star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x).re ≤
            1 / ((n : ℝ) + 1) ^ 2 := by
          filter_upwards [hre_eval] with x ⟨hx, hlt⟩
          rw [hx]
          have hexp : 1 - greenCov (A x) φj φj / 2 ≤ Real.exp (-greenCov (A x) φj φj / 2) := by
            have := Real.add_one_le_exp (-greenCov (A x) φj φj / 2); linarith
          linarith
        calc ∫ x in slice n j, ((2 : ℝ) - 2 * (star (phase_m x) * condExp (readSigma J recd) J (fun y => cis (H_ℍ y φj)) x).re) ∂J
            ≤ ∫ _ in slice n j, (1 / ((n : ℝ) + 1) ^ 2) ∂J :=
              integral_mono_ae ((integrable_const _).sub (hi_re_ce.const_mul 2))
                (integrable_const _) hpt_le
          _ = (1 / ((n : ℝ) + 1) ^ 2) * J.real (slice n j) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc ENNReal.ofReal (∫ x in slice n j, ‖cis (H_ℍ x ψ) - phase_m x * cis (H_ℍ x (dirTest (testFamH j)))‖ ^ 2 ∂J)
          ≤ ENNReal.ofReal ((1 / ((n : ℝ) + 1) ^ 2) * J.real (slice n j)) := ENNReal.ofReal_le_ofReal hInt_le
        _ = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * J (slice n j) := by
            rw [ENNReal.ofReal_mul (by positivity), Measure.real, ENNReal.ofReal_toReal (measure_ne_top J _)]
    calc ∑' j : ℕ, ∫⁻ x, (slice n j).indicator
            (fun y => ENNReal.ofReal (‖cis (H_ℍ y ψ) - phase_m y * cis (H_ℍ y (dirTest (testFamH j)))‖ ^ 2)) x ∂J
        ≤ ∑' j : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * J (slice n j) := ENNReal.tsum_le_tsum hslice_bd
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * ∑' j : ℕ, J (slice n j) := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * J (⋃ j, slice n j) := by
          rw [measure_iUnion (hslice_disj n) (fun j => hread_le _ (hslice_m n j))]
      _ ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) * 1 :=
          mul_le_mul' le_rfl prob_le_one
      _ = ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := mul_one _
  -- **Step 2f**: Summability of `1 / (n + 1)^2` gives `f_n n → f_lim` `J`-a.e., hence `Q`-a.e.!
  have hf_ae_J : ∀ᵐ x ∂J, Tendsto (fun n => f_n n x) atTop (𝓝 (f_lim x)) := by
    have hsum_ne_top : ∫⁻ x, ∑' n : ℕ, ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2) ∂J ≠ ⊤ := by
      have hlt_n := lintegral_tsum (μ := J) (f := fun n x => ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2))
        (fun n => (ENNReal.measurable_ofReal.comp ((hf_lim_meas.sub (hf_n_meas n)).norm.pow_const 2)).aemeasurable)
      rw [hlt_n]
      have hsum_real : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
        have h := (Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
        exact h.congr fun n => by simp [Function.comp_apply, one_div]
      have hle_sum : ∑' n : ℕ, ∫⁻ x, ENNReal.ofReal (‖f_lim x - f_n n x‖ ^ 2) ∂J ≤
          ENNReal.ofReal (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) :=
        (ENNReal.tsum_le_tsum hL2_bd).trans_eq
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_real).symm
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_sum
    have hfin := ae_lt_top (Measurable.tsum fun n => ENNReal.measurable_ofReal.comp
      ((hf_lim_meas.sub (hf_n_meas n)).norm.pow_const 2)) hsum_ne_top
    filter_upwards [hfin] with x hx
    have hsum_x : Summable (fun n : ℕ => ‖f_lim x - f_n n x‖ ^ 2) := by
      have h := ENNReal.summable_toReal hx.ne
      refine h.congr fun n => ?_
      simp only [Function.comp_apply, Pi.sub_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
    have hlim0 : Tendsto (fun n => ‖f_n n x - f_lim x‖) atTop (𝓝 0) := by
      have h1 := hsum_x.tendsto_atTop_zero.sqrt
      simpa only [Real.sqrt_sq (norm_nonneg _), norm_sub_rev (f_lim x), Real.sqrt_zero] using h1
    exact tendsto_iff_norm_sub_tendsto_zero.2 hlim0
  have hf_ae_Q : ∀ᵐ x ∂Q, Tendsto (fun n => f_n n x) atTop (𝓝 (f_lim x)) :=
    hEquiv.1.ae_eq (by filter_upwards [hf_ae_J] with x hx; exact eq_true hx) |>.mono fun _ h => of_eq_true h
  -- **Step 2g**: Compute `Q[f_n n | readSigma Q recd]` explicitly on every slice `slice n j`, and pass to `n → ∞`!
  let G_n : ℕ → DiskPair → ℂ := fun n x =>
    (⋃ j, slice n j).indicator (fun y => phase_m y *
      charGaussian (-∫ z, uShift z * dirTest (testFamH (k_n n y)) z)
        (energy QuantumZipper.H (testFamH (k_n n y)))) x
  have hQ_fn_eq : ∀ n : ℕ, condExp (readSigma Q recd) Q (f_n n) =ᵐ[Q] G_n n := by
    intro n
    have hfn_int : Integrable (f_n n) Q := by
      refine (integrable_const (1 : ℝ)).mono' (hf_n_meas n).aestronglyMeasurable ?_
      filter_upwards [hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx)] with x hpn
      by_cases hu : x ∈ ⋃ j, slice n j
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
        dsimp only [f_n]; rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, norm_cis, mul_one]
      · dsimp only [f_n]; rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one
    have hGn_meas : StronglyMeasurable[readSigma Q recd] (G_n n) := by
      have hunion_m : MeasurableSet[readSigma Q recd] (⋃ j, slice n j) :=
        hread_eq ▸ MeasurableSet.iUnion (hslice_m n)
      refine Measurable.stronglyMeasurable (Measurable.indicator ?_ hunion_m)
      have hkn_Q : Measurable[readSigma Q recd] (k_n n) := hread_eq ▸ hkn_meas n
      have hchar_m : Measurable[readSigma Q recd] (fun y : DiskPair =>
          charGaussian (-∫ z, uShift z * dirTest (testFamH (k_n n y)) z)
            (energy QuantumZipper.H (testFamH (k_n n y)))) :=
        (measurable_of_countable (fun j : ℕ => charGaussian (-∫ z, uShift z * dirTest (testFamH j) z)
          (energy QuantumZipper.H (testFamH j)))).comp hkn_Q
      exact (hread_eq ▸ hphase_meas).mul hchar_m
    have hGn_int : Integrable (G_n n) Q := by
      refine (integrable_const (1 : ℝ)).mono' (hGn_meas.mono hreadQ_le).aestronglyMeasurable ?_
      filter_upwards [hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx)] with x hpn
      by_cases hu : x ∈ ⋃ j, slice n j
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
        dsimp only [G_n]; rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, one_mul]
        unfold charGaussian; rw [Complex.norm_exp]
        simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub, Complex.div_ofNat_re]
        exact Real.exp_le_one_iff.2 (by
          have h0 : 0 ≤ energy QuantumZipper.H (testFamH (k_n n x)) :=
            mul_nonneg (by positivity) (setIntegral_nonneg QuantumZipper.isOpen_H.measurableSet fun _ _ => sq_nonneg _)
          linarith)
      · dsimp only [G_n]; rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hreadQ_le
      (fun s _ _ => integrable_condExp.integrableOn)
      (fun s _ _ => hGn_int.integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable hGn_meas.aestronglyMeasurable
    rw [setIntegral_condExp hreadQ_le hfn_int hs]
    -- Split `s ∩ (⋃ j, slice n j)` into the countable disjoint union `⋃ j, s ∩ slice n j`!
    have hsplit_fn : ∫ x in s, f_n n x ∂Q = ∑' j : ℕ, ∫ x in s ∩ slice n j, f_n n x ∂Q := by
      have h1 : ∫ x in s, f_n n x ∂Q = ∫ x in s ∩ (⋃ j, slice n j), f_n n x ∂Q := by
        rw [← integral_indicator (hreadQ_le _ hs), ← integral_indicator (hreadQ_le _ (hs.inter (hread_eq ▸ MeasurableSet.iUnion (hslice_m n))))]
        congr 1; funext x; dsimp only [f_n]; by_cases hx : x ∈ s <;> by_cases hu : x ∈ ⋃ j, slice n j <;> simp [hx, hu]
      rw [h1, inter_iUnion]
      exact integral_iUnion (fun j => (hreadQ_le _ hs).inter (hread_le _ (hslice_m n j)))
        (fun i j hij => (hslice_disj n hij).mono inter_subset_right inter_subset_right)
        hfn_int.integrableOn
    have hsplit_Gn : ∫ x in s, G_n n x ∂Q = ∑' j : ℕ, ∫ x in s ∩ slice n j, G_n n x ∂Q := by
      have h1 : ∫ x in s, G_n n x ∂Q = ∫ x in s ∩ (⋃ j, slice n j), G_n n x ∂Q := by
        rw [← integral_indicator (hreadQ_le _ hs), ← integral_indicator (hreadQ_le _ (hs.inter (hread_eq ▸ MeasurableSet.iUnion (hslice_m n))))]
        congr 1; funext x; dsimp only [G_n]; by_cases hx : x ∈ s <;> by_cases hu : x ∈ ⋃ j, slice n j <;> simp [hx, hu]
      rw [h1, inter_iUnion]
      exact integral_iUnion (fun j => (hreadQ_le _ hs).inter (hread_le _ (hslice_m n j)))
        (fun i j hij => (hslice_disj n hij).mono inter_subset_right inter_subset_right)
        hGn_int.integrableOn
    rw [hsplit_fn, hsplit_Gn]
    congr 1; funext j
    have hsj_m : MeasurableSet[readSigma Q recd] (s ∩ slice n j) := hs.inter (hread_eq ▸ hslice_m n j)
    have hpull_j : ∫ x in s ∩ slice n j, f_n n x ∂Q =
        ∫ x in s ∩ slice n j, phase_m x * condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y (dirTest (testFamH j)))) x ∂Q := by
      have h1 : ∫ x in s ∩ slice n j, f_n n x ∂Q =
          ∫ x in s ∩ slice n j, (s ∩ slice n j).indicator (fun y => phase_m y * cis (H_ℍ y (dirTest (testFamH j)))) x ∂Q := by
        refine setIntegral_congr_fun (hreadQ_le _ hsj_m) fun x hx => ?_
        dsimp only [f_n]; rw [indicator_of_mem (mem_iUnion.2 ⟨j, hx.2⟩), indicator_of_mem hx, hslice_eq n j x hx.2]
      have hint_j : Integrable (fun y => (s ∩ slice n j).indicator (fun z => phase_m z * cis (H_ℍ z (dirTest (testFamH j)))) y) Q := by
        have hm_j : Measurable (fun y => (s ∩ slice n j).indicator (fun z => phase_m z * cis (H_ℍ z (dirTest (testFamH j)))) y) :=
          Measurable.indicator ((hphase_meas.mono hread_le le_rfl).mul
            (hcis_meas.comp ((N25_2.measurable_eval (dirTest (testFamH j))).comp hH_meas)))
            (hreadQ_le _ hsj_m)
        refine (integrable_const (1 : ℝ)).mono' hm_j.aestronglyMeasurable ?_
        filter_upwards [hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx)] with x hpn
        by_cases hx : x ∈ s ∩ slice n j
        · rw [indicator_of_mem hx, norm_mul, of_eq_true hpn hx.2.1.1, norm_cis, mul_one]
        · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
      rw [h1, ← setIntegral_condExp hreadQ_le hint_j hsj_m]
      have hpull := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) (m := readSigma Q recd) (μ := Q)
        ((hread_eq ▸ hphase_meas).stronglyMeasurable.indicator hsj_m)
        (hint_j.congr (ae_of_all _ fun y => by
          by_cases hy : y ∈ s ∩ slice n j
          · simp only [indicator_of_mem hy, ContinuousLinearMap.mul_apply']; rfl
          · simp only [indicator_of_notMem hy, map_zero, ContinuousLinearMap.zero_apply]))
        ((integrable_const (1 : ℝ)).mono' ((hcis_meas.comp
          ((N25_2.measurable_eval (dirTest (testFamH j))).comp hH_meas)).aestronglyMeasurable)
          (ae_of_all _ fun _ => le_of_eq (norm_cis _)))
      refine setIntegral_congr_ae (hreadQ_le _ hsj_m) ?_
      filter_upwards [hpull] with x hx hxsj
      have hmul_eq : (fun y => (s ∩ slice n j).indicator (fun z => phase_m z * cis (H_ℍ z (dirTest (testFamH j)))) y) =
          fun ω => (ContinuousLinearMap.mul ℝ ℂ ((s ∩ slice n j).indicator phase_m ω)) (cis (H_ℍ ω (dirTest (testFamH j)))) :=
        funext fun y => by by_cases hy : y ∈ s ∩ slice n j <;> simp [hy]
      rw [hmul_eq]; exact hx.trans (by simp [Function.comp_def, indicator_of_mem hxsj])
    rw [hpull_j]
    refine setIntegral_congr_ae (hreadQ_le _ hsj_m) ?_
    filter_upwards [hQ_dir (testFamH j), hEquiv.1.ae_eq (by
      filter_upwards [hE_sub_ae (testFamH j)] with x hx; exact hx)] with x hQx hEj hxsj
    have hjA : tsupport (testFamH j : ℂ → ℝ) ⊆ A x := by simpa using hEj.mp hxsj.2.1.2.1
    rw [hQx hjA]
    dsimp only [G_n]
    rw [indicator_of_mem (mem_iUnion.2 ⟨j, hxsj.2⟩), hslice_eq n j x hxsj.2]
  -- Pointwise `Q`-a.e. limit of `G_n n x` as `n → ∞`!
  let G_lim : DiskPair → ℂ := (E_sub ψ).indicator fun x =>
    charGaussian (∫ z, (targetMean x z - o.word.mean q z - uShift z) * ψ z)
      (greenCov (A x) ψ ψ)
  have hG_lim_ae : ∀ᵐ x ∂Q, Tendsto (fun n => G_n n x) atTop (𝓝 (G_lim x)) := by
    have hall_cov := ae_all_iff.2 fun n => hEquiv.1.ae_eq (by
      filter_upwards [hcov_ae n] with x hx; exact eq_true hx)
    have hall_Ej := ae_all_iff.2 fun j => hEquiv.1.ae_eq (hE_sub_ae (testFamH j))
    have hall_vj := ae_all_iff.2 fun j => hEquiv.1.ae_eq (by
      filter_upwards [hv_m_ae (ψ - dirTest (testFamH j))] with x hx; exact eq_true hx)
    filter_upwards [hData, hPath_Q, hEquiv.1.ae_eq (hE_sub_ae ψ),
      hEquiv.1.ae_eq (by filter_upwards [hphase_ae] with x hx; exact eq_true hx),
      hall_cov, hall_Ej, hall_vj] with x hxData hpx' hEψ hph' hcov' hEj hvj'
    have hpx := of_eq_true hpx'
    by_cases hxE : x ∈ E_sub ψ
    · have hψA : tsupport (ψ : ℂ → ℝ) ⊆ A x := by simpa using hEψ.mp hxE
      obtain ⟨diffExt,hHarm,hCont,hSurv,hLimit⟩ := hxData
      let η : ℕ → HTest := fun n => testFamH (k_n n x)
      have hη_supp : ∀ n, tsupport (η n : ℂ → ℝ) ⊆ A x := by
        intro n
        obtain ⟨j, hj⟩ := of_eq_true (hcov' n) hxE
        dsimp only [η]; rw [hslice_eq n j x hj]
        exact (hEj j).mp hj.1.2.1
      have hη_gc : Tendsto (fun n => greenCov (A x)
          (ψ - dirTest (η n)) (ψ - dirTest (η n))) atTop (𝓝 0) := by
        have hAo : IsOpen (A x) :=
          show IsOpen (QuantumZipper.H ∩ o.f ⁻¹' (x.1.dom (τ x.1))) from
            ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
              (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)
        have hAs : A x ⊆ QuantumZipper.H := fun z hz => hz.1
        have hnn : ∀ n : ℕ, 0 ≤ greenCov (A x) ((ψ - dirTest (η n) : HTest) : ℂ → ℝ)
            ((ψ - dirTest (η n) : HTest) : ℂ → ℝ) := fun n =>
          InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hAo hAs (ψ - dirTest (η n))
        refine squeeze_zero hnn (fun n => ?_)
          (show Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) from
            (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 :
              Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0)).congr fun n => by rw [div_pow, one_pow])
        obtain ⟨j, hj⟩ := of_eq_true (hcov' n) hxE
        dsimp only [η]; rw [hslice_eq n j x hj]
        have hjA : tsupport (testFamH j : ℂ → ℝ) ⊆ A x := (hEj j).mp hj.1.2.1
        have hdt_sub : tsupport (dirTest (testFamH j) : ℂ → ℝ) ⊆ tsupport (testFamH j : ℂ → ℝ) := by
          refine closure_minimal (fun w hw => ?_) isClosed_closure
          rw [Function.mem_support] at hw; by_contra hnot
          exact hw (by rw [N4_1.dirTest_apply', N2_2Integrand.negLap_eq ((testFamH j).contDiff.of_le (by simp)),
            (InnerProductSpace.laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.1 hnot)).self_of_nhds]; simp [show (0 : ℂ → ℝ) = fun _ => 0 from rfl, InnerProductSpace.laplacian_const])
        have hφA : tsupport ((ψ - dirTest (testFamH j) : HTest) : ℂ → ℝ) ⊆ A x :=
          (tsupport_sub (ψ : ℂ → ℝ) (dirTest (testFamH j) : ℂ → ℝ)).trans (union_subset hψA (hdt_sub.trans hjA))
        change greenCov (A x) ((ψ - dirTest (testFamH j) : HTest) : ℂ → ℝ)
          ((ψ - dirTest (testFamH j) : HTest) : ℂ → ℝ) ≤ _
        rw [← of_eq_true (hvj' j) hφA]
        exact hj.1.2.2.le
      obtain ⟨hE_lim, hPair_lim⟩ := hLimit ψ hψA η hη_supp hη_gc
      have hchar_lim : Tendsto (fun n => phase_m x *
          charGaussian (-∫ z, uShift z * dirTest (η n) z) (energy QuantumZipper.H (η n))) atTop
          (𝓝 (phase_m x * charGaussian (-∫ z, (uShift z + diffExt z) * ψ z) (greenCov (A x) ψ ψ))) := by
        refine tendsto_const_nhds.mul ?_
        unfold charGaussian
        refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
        exact (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hPair_lim.neg)).sub
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hE_lim).div_const 2)
      -- Match the limit with `G_lim x`!
      have htarget_eq : phase_m x * charGaussian (-∫ z, (uShift z + diffExt z) * ψ z) (greenCov (A x) ψ ψ) =
          G_lim x := by
        dsimp only [G_lim]; rw [indicator_of_mem hxE, of_eq_true hph' hψA]
        have ha_eq : against (x.1.survivorMean o.a q b C (τ x.1)) (pushT ψ) =
            ∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z :=
          SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest ho ψ (x.1.survivorMean o.a q b C (τ x.1))
        rw [ha_eq]
        have hi_surv : Integrable (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) := by
          have hWct : ContinuousOn (fun s : ℝ => x.1.W s.toNNReal) (Icc 0 (τ x.1 : ℝ)) :=
            (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn
          have hdom_open := RadGen.isOpen_radialDomain hWct
          have hsurv_c : ContinuousOn (x.1.survivorMean o.a q b C (τ x.1)) (x.1.dom (τ x.1)) := by
            have hrg_d : DifferentiableOn ℂ (x.1.g (τ x.1)) (x.1.dom (τ x.1)) :=
              fun z hz => (N21_1Pair.radialMap_deriv_inverse hWct hz).differentiableAt.differentiableWithinAt
            have hrg_c : ContinuousOn (x.1.g (τ x.1)) (x.1.dom (τ x.1)) := hrg_d.continuousOn
            have hrg_m : MapsTo (x.1.g (τ x.1)) (x.1.dom (τ x.1)) D := fun _ hz => radialMap_mem hz
            have h1d : ContinuousOn ((x.1.atCut o.a (τ x.1)).harmonic q C) D :=
              fun z hz => (N21_1.harmonic_harmonic (x.1.atCut o.a (τ x.1)) q C z hz).1.continuousAt.continuousWithinAt
            have h1 := h1d.comp hrg_c hrg_m
            have h2 := (N21_1Pair.radialMap_logRatio_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
            have h3 := (N21_1Pair.radialMap_logDeriv_spec (W := x.1.W) (T := τ x.1) hWct).1.continuousOn
            exact ((h1.add (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h2))).sub
              (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h3))).add
              (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn h2))
          have hcont : Continuous (fun z => x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) := by
            rw [continuous_iff_continuousAt]; intro z
            by_cases hzA : z ∈ A x
            · exact ((hsurv_c.continuousAt (hdom_open.mem_nhds hzA.2)).comp
                (ho.1.continuousOn.continuousAt (QuantumZipper.isOpen_H.mem_nhds hzA.1))).mul ψ.continuous.continuousAt
            · exact (continuousAt_const (y := (0 : ℝ))).congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
                hzA (hψA hm)) fun w hw => by simp [hw])
          exact hcont.integrable_of_hasCompactSupport (ψ.hasCompactSupport.mul_left)
        have hi_ha : Integrable (fun z => o.a.harmonic q C (o.f z) * ψ z) := by
          have hloc_ha : LocallyIntegrableOn (fun z => o.a.harmonic q C (o.f z)) (points hWin) :=
            ContinuousOn.locallyIntegrableOn
              (fun z hzH =>
                (N21_1.harmonic_harmonic o.a q C (o.f z) (by
                  have h := ho.2.mapsTo hzH; change o.f z ∈ interior D at h
                  rwa [show D = Metric.ball 0 1 from rfl, isOpen_ball.interior_eq] at h)).1.continuousAt.continuousWithinAt.comp
                  (ho.1.continuousOn z hzH)
                  (fun _ hw => by
                    have h := ho.2.mapsTo hw; change o.f _ ∈ interior D at h
                    rwa [show D = Metric.ball 0 1 from rfl, isOpen_ball.interior_eq] at h))
              QuantumZipper.isOpen_H.measurableSet
          exact N4_1.integrable_mul_test_locW hloc_ha ψ
        have hi_Pφ : Integrable (fun z => (uShift z + diffExt z) * ψ z) := by
          have h1 := N4_1.integrable_mul_test_locW hShiftLoc ψ
          have h2 : Integrable (fun z => diffExt z * ψ z) := by
            have hcont : Continuous (fun z => diffExt z * ψ z) := by
              rw [continuous_iff_continuousAt]; intro z
              by_cases hzA : z ∈ A x
              · exact (hHarm z hzA).1.continuousAt.mul ψ.continuous.continuousAt
              · exact (continuousAt_const (y := (0 : ℝ))).congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm =>
                  hzA (hψA hm)) fun w hw => by simp [hw])
            exact hcont.integrable_of_hasCompactSupport (ψ.hasCompactSupport.mul_left)
          exact (h1.add h2).congr (ae_of_all _ fun z => by dsimp only [Pi.add_apply]; ring)
        have hmean_comb : (∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) -
            (∫ z, o.a.harmonic q C (o.f z) * ψ z) - ∫ z, (uShift z + diffExt z) * ψ z =
            ∫ z, (targetMean x z - o.word.mean q z - uShift z) * ψ z := by
          have hsub1 : (∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) -
              (∫ z, o.a.harmonic q C (o.f z) * ψ z) =
              ∫ z, (x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z - o.a.harmonic q C (o.f z) * ψ z) :=
            (integral_sub hi_surv hi_ha).symm
          have hsub2 : (∫ z, (x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z - o.a.harmonic q C (o.f z) * ψ z)) -
              (∫ z, (uShift z + diffExt z) * ψ z) =
              ∫ z, ((x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z - o.a.harmonic q C (o.f z) * ψ z) -
                (uShift z + diffExt z) * ψ z) :=
            (integral_sub (hi_surv.sub hi_ha) hi_Pφ).symm
          rw [hsub1, hsub2]
          refine integral_congr_ae (ae_of_all _ fun z => ?_)
          by_cases hzA : z ∈ A x
          · have hid := hSurv z hzA
            dsimp only
            rw [← hid]; ring
          · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hzA (hψA hm)
            simp [hψ0]
        unfold cis charGaussian
        rw [← Complex.exp_add]
        congr 1
        have hre_e : ↑((∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) -
              (∫ z, o.a.harmonic q C (o.f z) * ψ z)) * I +
            (I * ↑(-∫ z, (uShift z + diffExt z) * ψ z) - ↑(greenCov (A x) ψ ψ) / 2) =
            I * ↑((∫ z, x.1.survivorMean o.a q b C (τ x.1) (o.f z) * ψ z) -
              (∫ z, o.a.harmonic q C (o.f z) * ψ z) - ∫ z, (uShift z + diffExt z) * ψ z) -
            ↑(greenCov (A x) ψ ψ) / 2 := by push_cast; ring
        rw [hre_e, hmean_comb]
      rw [← htarget_eq]
      refine hchar_lim.congr fun n => ?_
      obtain ⟨j, hj⟩ := of_eq_true (hcov' n) hxE
      dsimp only [G_n, η]; rw [indicator_of_mem (mem_iUnion.2 ⟨j, hj⟩)]
    · dsimp only [G_lim]; rw [indicator_of_notMem hxE]
      refine tendsto_const_nhds.congr fun n => ?_
      have hnot : x ∉ ⋃ j, slice n j := fun h => by obtain ⟨j, hj⟩ := mem_iUnion.1 h; exact hxE hj.1.1
      dsimp only [G_n]; rw [indicator_of_notMem hnot]
  -- Pass to `L^1(Q)` to identify `condExp (readSigma Q recd) Q f_lim =ᵐ[Q] G_lim`!
  have hce_lim : condExp (readSigma Q recd) Q f_lim =ᵐ[Q] G_lim := by
    have hfl_int : Integrable f_lim Q :=
      (integrable_const (1 : ℝ)).mono' hf_lim_meas.aestronglyMeasurable (ae_of_all _ fun x => by
        dsimp only [f_lim]; by_cases hx : x ∈ E_sub ψ <;> simp [hx, cis])
    have hfn_dom : ∀ n, ∀ᵐ x ∂Q, ‖f_n n x - f_lim x‖ ≤ 2 := fun n => by
      filter_upwards [hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx)] with x hpn
      have h1 : ‖f_n n x‖ ≤ 1 := by
        dsimp only [f_n]; by_cases hu : x ∈ ⋃ j, slice n j
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
          rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, norm_cis, mul_one]
        · rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one
      have h2 : ‖f_lim x‖ ≤ 1 := by
        dsimp only [f_lim]; by_cases hx : x ∈ E_sub ψ <;> simp [hx, cis]
      linarith [norm_sub_le (f_n n x) (f_lim x)]
    have hL1_f : Tendsto (fun n => ∫ x, ‖f_n n x - f_lim x‖ ∂Q) atTop (𝓝 0) := by
      have := tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        (fun n => ((hf_n_meas n).sub hf_lim_meas).norm.aestronglyMeasurable)
        (integrable_const (2 : ℝ))
        (fun n => (hfn_dom n).mono fun x hx => by rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)])
        (hf_ae_Q.mono fun x hx => by simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hx))
      simpa using this
    have hL1_ce : Tendsto (fun n => ∫ x, ‖G_n n x - condExp (readSigma Q recd) Q f_lim x‖ ∂Q) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hL1_f
      have hce_sub : (fun x => G_n n x - condExp (readSigma Q recd) Q f_lim x) =ᵐ[Q]
          condExp (readSigma Q recd) Q (fun x => f_n n x - f_lim x) := by
        have hfn_int : Integrable (f_n n) Q := (integrable_const (1 : ℝ)).mono' (hf_n_meas n).aestronglyMeasurable
          (hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx) |>.mono fun x hpn => by
            dsimp only [f_n]; by_cases hu : x ∈ ⋃ j, slice n j
            · obtain ⟨j, hj⟩ := mem_iUnion.1 hu; rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, norm_cis, mul_one]
            · rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one)
        filter_upwards [hQ_fn_eq n, condExp_sub hfn_int hfl_int (readSigma Q recd)] with x hx1 hx2
        exact (congrArg (· - condExp (readSigma Q recd) Q f_lim x) hx1.symm).trans hx2.symm
      calc ∫ x, ‖G_n n x - condExp (readSigma Q recd) Q f_lim x‖ ∂Q
          = ∫ x, ‖condExp (readSigma Q recd) Q (fun y => f_n n y - f_lim y) x‖ ∂Q :=
            integral_congr_ae (hce_sub.mono fun x hx => by simpa using congrArg norm hx)
        _ ≤ ∫ x, ‖f_n n x - f_lim x‖ ∂Q := by
            have hfn_int : Integrable (f_n n) Q := (integrable_const (1 : ℝ)).mono' (hf_n_meas n).aestronglyMeasurable
              (hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx) |>.mono fun x hpn => by
                dsimp only [f_n]; by_cases hu : x ∈ ⋃ j, slice n j
                · obtain ⟨j, hj⟩ := mem_iUnion.1 hu; rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, norm_cis, mul_one]
                · rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one)
            exact (integral_mono_ae integrable_condExp.norm integrable_condExp
              (norm_condExp_le (fun x => f_n n x - f_lim x))).trans (integral_condExp hreadQ_le).le
    -- Meanwhile `‖G_n n x - condExp ... f_lim x‖ → ‖G_lim x - condExp ... f_lim x‖` `Q`-a.e., bounded by `1 + ‖condExp‖`!
    have hL1_lim : Tendsto (fun n => ∫ x, ‖G_n n x - condExp (readSigma Q recd) Q f_lim x‖ ∂Q) atTop
        (𝓝 (∫ x, ‖G_lim x - condExp (readSigma Q recd) Q f_lim x‖ ∂Q)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => 1 + ‖condExp (readSigma Q recd) Q f_lim x‖)
        (fun n => by
          have hunion_m : MeasurableSet (⋃ j, slice n j) := MeasurableSet.iUnion fun j => hread_le _ (hslice_m n j)
          have hcg_m : Measurable (fun y => charGaussian (-∫ z, uShift z * dirTest (testFamH (k_n n y)) z)
              (energy QuantumZipper.H (testFamH (k_n n y)))) :=
            (measurable_of_countable (fun j : ℕ => charGaussian (-∫ z, uShift z * dirTest (testFamH j) z)
              (energy QuantumZipper.H (testFamH j)))).comp ((hkn_meas n).mono hread_le le_rfl)
          have hGm : Measurable (G_n n) := Measurable.indicator ((hphase_meas.mono hread_le le_rfl).mul hcg_m) hunion_m
          have hce_m : Measurable (condExp (readSigma Q recd) Q f_lim) :=
            (stronglyMeasurable_condExp (m := readSigma Q recd) (μ := Q)).measurable.mono hreadQ_le le_rfl
          exact (hGm.sub hce_m).norm.aestronglyMeasurable)
        ((integrable_const (1 : ℝ)).add integrable_condExp.norm)
        (fun n => by
          filter_upwards [hEquiv.1.ae_eq (by filter_upwards [hphase_norm_ae] with x hx; exact eq_true hx)] with x hpn
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          have h1 : ‖G_n n x‖ ≤ 1 := by
            dsimp only [G_n]; by_cases hu : x ∈ ⋃ j, slice n j
            · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
              rw [indicator_of_mem hu, norm_mul, of_eq_true hpn hj.1.1, one_mul]
              unfold charGaussian; rw [Complex.norm_exp]
              simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub, Complex.div_ofNat_re]
              exact Real.exp_le_one_iff.2 (by
                have h0 : 0 ≤ energy QuantumZipper.H (testFamH (k_n n x)) :=
                  mul_nonneg (by positivity) (setIntegral_nonneg QuantumZipper.isOpen_H.measurableSet fun _ _ => sq_nonneg _)
                linarith)
            · rw [indicator_of_notMem hu, norm_zero]; exact zero_le_one
          linarith [norm_sub_le (G_n n x) (condExp (readSigma Q recd) Q f_lim x)])
        (hG_lim_ae.mono fun x hx => (hx.sub tendsto_const_nhds).norm)
    have hzero : ∫ x, ‖G_lim x - condExp (readSigma Q recd) Q f_lim x‖ ∂Q = 0 :=
      tendsto_nhds_unique hL1_lim hL1_ce
    have hint_diff : Integrable (fun x => ‖G_lim x - condExp (readSigma Q recd) Q f_lim x‖) Q := by
      have hG_aesm : AEStronglyMeasurable G_lim Q :=
        aestronglyMeasurable_of_tendsto_ae atTop (fun n => by
          have hunion_m : MeasurableSet (⋃ j, slice n j) := MeasurableSet.iUnion fun j => hread_le _ (hslice_m n j)
          have hcg_m : Measurable (fun y => charGaussian (-∫ z, uShift z * dirTest (testFamH (k_n n y)) z)
              (energy QuantumZipper.H (testFamH (k_n n y)))) :=
            (measurable_of_countable (fun j : ℕ => charGaussian (-∫ z, uShift z * dirTest (testFamH j) z)
              (energy QuantumZipper.H (testFamH j)))).comp ((hkn_meas n).mono hread_le le_rfl)
          exact (Measurable.indicator ((hphase_meas.mono hread_le le_rfl).mul hcg_m) hunion_m).aestronglyMeasurable)
          hG_lim_ae
      refine ((integrable_const (1 : ℝ)).add (integrable_condExp (m := readSigma Q recd) (μ := Q) (f := f_lim)).norm).mono'
        (hG_aesm.sub ((stronglyMeasurable_condExp (m := readSigma Q recd) (μ := Q)).mono hreadQ_le).aestronglyMeasurable).norm ?_
      filter_upwards [hPath_Q] with x hpx'
      have hpx := of_eq_true hpx'
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have h1 : ‖G_lim x‖ ≤ 1 := by
        dsimp only [G_lim]; by_cases hx : x ∈ E_sub ψ
        · rw [indicator_of_mem hx]; unfold charGaussian; rw [Complex.norm_exp]
          simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, one_mul, sub_zero, zero_sub, Complex.div_ofNat_re]
          exact Real.exp_le_one_iff.2 (by
            have hA_op : IsOpen (A x) :=
              ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
                (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)
            have h0 : 0 ≤ greenCov (A x) ψ ψ :=
              InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg hA_op inter_subset_left ψ
            linarith)
        · rw [indicator_of_notMem hx, norm_zero]; exact zero_le_one
      dsimp only [Pi.add_apply]; linarith [norm_sub_le (G_lim x) (condExp (readSigma Q recd) Q f_lim x)]
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hint_diff).1 hzero
    filter_upwards [hae0] with x hx
    exact (sub_eq_zero.1 (norm_eq_zero.1 hx)).symm
  -- Finally, multiply by the deterministic phase `cis (∫ (o.word.mean q + uShift) * ψ)`!
  have hloc_mean : LocallyIntegrableOn (o.word.mean q) (points hWin) := by
    obtain ⟨u₀, hu₀, -⟩ := existsUnique_isBoundedHarmonicExtension_forceBoundaryData
      q o.word.ρL o.word.ρR o.word.xL o.word.xR
    have hm := Classical.epsilon_spec (p := IsBoundedHarmonicExtension (o.word.heights q) o.word.marks) ⟨u₀, hu₀⟩
    exact ContinuousOn.locallyIntegrableOn
      (fun z hzH => (hm.1 z hzH).1.continuousAt.continuousWithinAt)
      QuantumZipper.isOpen_H.measurableSet
  have hloc_sh : LocallyIntegrableOn (uShift) (points hWin) :=
    hShiftLoc
  let c_shift : ℝ := (∫ z, o.word.mean q z * ψ z) + ∫ z, uShift z * ψ z
  have htilted_val : ∀ y : DiskPair, h' y ψ = H_ℍ y ψ + c_shift := fun y => by
    dsimp only [h', tiltedFieldOfShift, c_shift]
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply,
      N25_2.regular_apply hloc_mean, N25_2.regular_apply hloc_sh]
    ring
  have hce_ind : condExp (readSigma Q recd) Q f_lim =ᵐ[Q]
      (E_sub ψ).indicator (condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y ψ))) :=
    condExp_indicator (m := readSigma Q recd)
      ((integrable_const (1 : ℝ)).mono' ((hcis_meas.comp
        ((N25_2.measurable_eval ψ).comp hH_meas)).aestronglyMeasurable) (ae_of_all _ fun _ => by simp only [norm_cis]; exact le_rfl))
      (hread_eq ▸ hE_sub_m ψ)
  have hce_shift : condExp (readSigma Q recd) Q (fun y => cis (h' y ψ)) =ᵐ[Q]
      fun x => cis c_shift * condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y ψ)) x := by
    have heq : (fun y => cis (h' y ψ)) = fun y => cis c_shift * cis (H_ℍ y ψ) := funext fun y => by
      rw [htilted_val y, N21_2.cis_add, mul_comm]
    rw [heq]
    have hsm := condExp_smul (cis c_shift) (fun y => cis (H_ℍ y ψ)) (readSigma Q recd) (μ := Q)
    have hcongr : condExp (readSigma Q recd) Q (fun y => cis c_shift * cis (H_ℍ y ψ)) =ᵐ[Q]
        condExp (readSigma Q recd) Q (cis c_shift • fun y => cis (H_ℍ y ψ)) :=
      condExp_congr_ae (ae_of_all _ fun _ => rfl)
    exact hcongr.trans (hsm.mono fun _ hx => by simpa [smul_eq_mul, Pi.smul_apply] using hx)
  filter_upwards [hData, hce_lim, hce_ind, hce_shift, hEquiv.1.ae_eq (hE_sub_ae ψ), hPath_Q] with x hxData hcl hci hcs hEψ hpx' hψA
  have hxE : x ∈ E_sub ψ := hEψ.mpr (by simpa using hψA)
  have hpx := of_eq_true hpx'
  rw [hcs]
  have hH_ce : condExp (readSigma Q recd) Q (fun y => cis (H_ℍ y ψ)) x = G_lim x := by
    have h1 := hci.symm.trans hcl
    simp only [indicator_of_mem hxE] at h1
    exact h1
  rw [hH_ce]
  dsimp only [G_lim]; rw [indicator_of_mem hxE]
  unfold cis charGaussian
  rw [← Complex.exp_add]
  congr 1
  -- Combine `c_shift + ∫ (couplingMean - o.word.mean - openingShift) * ψ = ∫ couplingMean * ψ`!
  have hi_m : Integrable (fun z => o.word.mean q z * ψ z) := N4_1.integrable_mul_test_locW hloc_mean ψ
  have hi_s : Integrable (fun z => uShift z * ψ z) := N4_1.integrable_mul_test_locW hloc_sh ψ
  obtain ⟨_,_,hCont,_,_⟩ := hxData
  have hi_cm : Integrable (fun z=>targetMean x z*ψ z) := by
    have hA_open : IsOpen (A x) := ho.1.continuousOn.isOpen_inter_preimage QuantumZipper.isOpen_H
      (RadGen.isOpen_radialDomain (hpx.2.2.1.comp continuous_real_toNNReal).continuousOn)
    have hcont : Continuous (fun z=>targetMean x z*ψ z) := by
      rw [continuous_iff_continuousAt];intro z
      by_cases hzA : z∈A x
      · exact (hCont.continuousAt (hA_open.mem_nhds hzA)).mul ψ.continuous.continuousAt
      · exact (continuousAt_const (y:=(0:ℝ))).congr (Eventually.mono (notMem_tsupport_iff_eventuallyEq.1 fun hm=>
          hzA (hψA hm)) fun w hw=>by simp [show ψ w = 0 from hw])
    exact hcont.integrable_of_hasCompactSupport (ψ.hasCompactSupport.mul_left)
  have hsum_int : c_shift + ∫ z, (targetMean x z - o.word.mean q z - uShift z) * ψ z =
      ∫ z, targetMean x z * ψ z := by
    have heq_f : (fun z => (targetMean x z - o.word.mean q z - uShift z) * ψ z) =
        fun z => targetMean x z * ψ z - o.word.mean q z * ψ z - uShift z * ψ z :=
      funext fun z => by ring
    have hsub1 : ∫ z, ((targetMean x z * ψ z - o.word.mean q z * ψ z) - uShift z * ψ z) =
        (∫ z, (targetMean x z * ψ z - o.word.mean q z * ψ z)) -
        (∫ z, uShift z * ψ z) := integral_sub (hi_cm.sub hi_m) hi_s
    have hsub2 : ∫ z, (targetMean x z * ψ z - o.word.mean q z * ψ z) =
        (∫ z, targetMean x z * ψ z) - (∫ z, o.word.mean q z * ψ z) := integral_sub hi_cm hi_m
    rw [heq_f, hsub1, hsub2]
    dsimp only [c_shift]; ring
  have hcast : ↑c_shift * I + (I * ↑(∫ z, (targetMean x z - o.word.mean q z - uShift z) * ψ z) -
      ↑(greenCov (A x) ψ ψ) / 2) =
      I * ↑(c_shift + ∫ z, (targetMean x z - o.word.mean q z - uShift z) * ψ z) -
      ↑(greenCov (A x) ψ ψ) / 2 := by push_cast; ring
  rw [hcast, hsum_int]

end IGBlueprint.Lib.N24_1
end

section
open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N24_1
open IGBlueprint.Lib.N6_1 SupercriticalConformalCovariance.ZBConformal
open QuantumZipper (zeroSpace)
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.ChartPath
  IGBlueprint.Lib.ChartProc IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath IGBlueprint.Lib.ChartAC
  IGBlueprint.Lib.N6_1
  InteractingSLE InteractingSLE.MartChar InteractingSLE.MartChar.RealFlow
  InteractingSLE.Sec7.PhaseSelFull QuantumZipper.K3

set_option maxHeartbeats 1600000 in
/-- The stopped word evolution follows from continuous far-point martingales and
the actual adapted driver and force-point reads. The geometric construction of
the stopping clock and the field conditional expectation can be supplied independently. -/
theorem exists_isSLEEvolutionUpTo_of_far_martingales {q : ℝ} (hq : 0 < q)
    {o : Opening} (hv : o.valid) {Q : Measure DiskPair} [IsProbabilityMeasure Q]
    (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace DiskPair))
    (R : ℝ) (hR : 0 ≤ R) (D : DiskPair → ℝ → ℝ) (cap : DiskPair → ℝ≥0)
    (hD0 : ∀ x, D x 0 = 0) (hDc : ∀ x, Continuous (D x))
    (hDa : StronglyAdapted 𝓕 (fun s x => D x s))
    (hLa : ∀ j : Fin o.word.left.length, StronglyAdapted 𝓕
      (fun s x => limg (D x) (o.word.xL j) s))
    (hRa : ∀ j : Fin o.word.right.length, StronglyAdapted 𝓕
      (fun s x => rightImg (D x) (o.word.xR j) s))
    (hcap : IsStoppingTime 𝓕 (fun x => (cap x : WithTop ℝ≥0)))
    (hFar_mart : ∀ z ∈ QuantumZipper.H, R < ‖z‖ →
      ∃ Y : ℝ≥0 → DiskPair → ℝ, (∀ x, Continuous fun s => Y s x) ∧ Martingale Y 𝓕 Q ∧
        ∀ᵐ x ∂Q, ∀ s : ℝ≥0, Y s x =
          coupProc q o.word.ρL o.word.ρR (fun s x => D x s)
            (fun j s x => limg (D x) (o.word.xL j) s)
            (fun j s x => rightImg (D x) (o.word.xR j) s) z (min s (cap x)) x) :
    ∃ (Ω₀ : Type) (m₀ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (𝓦 : Filtration ℝ≥0 m₀) (B : ℝ≥0 → DiskPair × Ω₀ → ℝ),
      Sec2.IsSLEEvolutionUpTo q o.word.xL o.word.xR o.word.ρL o.word.ρR
        (Q.prod P₀) (WholeField.prodFiltration 𝓕 𝓦)
        (fun s p => D p.1 s)
        (fun j s p => limg (D p.1) (o.word.xL j) s)
        (fun j s p => rightImg (D p.1) (o.word.xR j) s)
        B (fun p => (cap p.1 : ℝ≥0∞)) := by
  let W : ℝ≥0 → DiskPair → ℝ := fun s x => D x s
  let VL : Fin o.word.left.length → ℝ≥0 → DiskPair → ℝ := fun j s x => limg (D x) (o.word.xL j) s
  let VR : Fin o.word.right.length → ℝ≥0 → DiskPair → ℝ := fun j s x => rightImg (D x) (o.word.xR j) s
  let V := jointV VL VR
  let ρ := jointρ o.word.ρL o.word.ρR
  let T : DiskPair → WithTop ℝ≥0 := fun x => (cap x : WithTop ℝ≥0)
  have hW0 : ∀ x, W 0 x = 0 := fun x => hD0 x
  have hWc : ∀ x, Continuous fun s => W s x := fun x => (hDc x).comp NNReal.continuous_coe
  have hpathL : ∀ x j, IsForcePath (fun s => W s x) (fun s => VL j s x) := fun x j =>
    N6_1.isForcePath_limg (hDc x) (o.word.xL j)
  have hpathR : ∀ x j, IsForcePath (fun s => W s x) (fun s => VR j s x) := fun x j =>
    InteractingSLE.MartChar.isForcePath_rightImg (hDc x) (o.word.xR j)
  have hVLc : ∀ j x, Continuous fun s => VL j s x := fun j x => (hpathL x j).1
  have hVRc : ∀ j x, Continuous fun s => VR j s x := fun j x => (hpathR x j).1
  have hVc : ∀ j x, Continuous fun s => V j s x := fun j x => by cases j with | inl i => exact hVLc i x | inr i => exact hVRc i x
  have hWa : StronglyAdapted 𝓕 W := hDa
  have hVLa : ∀ j, StronglyAdapted 𝓕 (VL j) := hLa
  have hVRa : ∀ j, StronglyAdapted 𝓕 (VR j) := hRa
  have hVa : ∀ j, StronglyAdapted 𝓕 (V j) := fun j => by cases j with | inl i => exact hVLa i | inr i => exact hVRa i
  have hordL : ∀ x s j, VL j s x ≤ W s x := fun x s j => by
    have h := le_rightImg (hDc x).neg (-o.word.xL j) s.2
    change IGBlueprint.Lib.N6_1.limg (D x) (o.word.xL j) s ≤ D x s
    unfold IGBlueprint.Lib.N6_1.limg
    exact (neg_le_neg h).trans_eq (neg_neg (D x s))
  have hordR : ∀ x s j, W s x ≤ VR j s x := fun x s j =>
    le_rightImg (hDc x) (o.word.xR j) s.2
  have hT_st : IsStoppingTime 𝓕 T := hcap
  -- For every `n : ℕ`, apply `PhaseSelFull.martingale_driftProc_quadProc_of_setIntegral` at `τ_n = lifeLoc W V T n`!
  have hword_ord : IsOrderedForceWord o.word.xL o.word.xR := (opening_word_legal hv).1
  have hVL0 : ∀ i x, VL i 0 x = o.word.xL i := fun i x => by
    dsimp only [VL, limg]
    try rw [NNReal.coe_zero]
    change -rightImg (-D x) (-o.word.xL i) 0 = _
    rw [rightImg_zero (hDc x).neg (by simp [hD0])
      (neg_nonneg.2 (hword_ord.2.1 i)), neg_neg]
  have hVR0 : ∀ j x, VR j 0 x = o.word.xR j := fun j x => by
    dsimp only [VR]
    rw [NNReal.coe_zero, rightImg_zero (hDc x) (hD0 x) (hword_ord.2.2.2 j)]
  let C₀ : ℝ := ∑ j, |jointV o.word.xL o.word.xR j|
  have hV0_le : ∀ x j, |V j 0 x| ≤ C₀ := fun x j => by
    have hEq : V j 0 x = jointV o.word.xL o.word.xR j := by
      cases j with
      | inl i => exact hVL0 i x
      | inr i => exact hVR0 i x
    rw [hEq]
    exact Finset.single_le_sum (f := fun k => |jointV o.word.xL o.word.xR k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hpathV : ∀ x j, IsForcePath (fun s => W s x) (fun s => V j s x) := fun x j => by
    cases j with | inl i => exact hpathL x i | inr i => exact hpathR x i
  have hMM_n : ∀ n : ℕ,
      Martingale (stoppedProcess (martProc ρ W V) (lifeLoc W V T n)) 𝓕 Q ∧
      Martingale (stoppedProcess (fun t x => martProc ρ W V t x ^ 2 - q * t) (lifeLoc W V T n)) 𝓕 Q := by
    intro n
    let τ_n := lifeLoc W V T n
    let K_n : ℝ := max (max (n : ℝ) C₀) (R + 1)
    have hτ_st : IsStoppingTime 𝓕 τ_n := isStoppingTime_lifeLoc hWc hVc hWa hVa hT_st n
    have hτ_le_n : ∀ x, τ_n x ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := lifeLoc_le_n W V T n
    have hbd_n : ∀ x (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ_n x → |W t x| ≤ K_n ∧ ∀ j, |V j t x| ≤ K_n := fun x t ht => by
      by_cases hx : x ∈ initEvent W V n
      · have hb := abs_le_of_le_lifeLoc hWc hVc hx ht
        exact ⟨hb.1.trans ((le_max_left _ _).trans (le_max_left _ _)),
          fun j => (hb.2 j).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
      · dsimp only [τ_n] at ht; rw [lifeLoc_of_notMem hx] at ht
        have ht0 : t = 0 := le_antisymm (WithTop.coe_le_coe.1 ht) bot_le
        subst ht0
        refine ⟨?_, fun j => (hV0_le x j).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
        rw [hW0 x, abs_zero]
        exact (by linarith : (0 : ℝ) ≤ R + 1).trans (le_max_right _ _)
    have hset_n : ∀ z ∈ QuantumZipper.H, laurentRadius K_n (n : ℝ≥0) ≤ ‖z‖ →
        (∀ t, Integrable (stoppedProcess (coupProc q o.word.ρL o.word.ρR W VL VR z) τ_n t) Q) ∧
        ∀ s t : ℝ≥0, s ≤ t → ∀ A, MeasurableSet[𝓕 s] A →
          ∫ x in A, stoppedProcess (coupProc q o.word.ρL o.word.ρR W VL VR z) τ_n t x ∂Q =
          ∫ x in A, stoppedProcess (coupProc q o.word.ρL o.word.ρR W VL VR z) τ_n s x ∂Q := by
      intro z hzH hzR
      have hK_le : K_n ≤ laurentRadius K_n (n : ℝ≥0) := by
        have h1 : K_n + 3 * Real.sqrt (n : ℝ≥0) + 1 ≤ laurentRadius K_n (n : ℝ≥0) :=
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        linarith [Real.sqrt_nonneg ((n : ℝ≥0) : ℝ)]
      have hoR_lt : R < ‖z‖ := by
        have : R + 1 ≤ K_n := le_max_right _ _
        linarith
      obtain ⟨Y, hYc, hYm, hYae⟩ := hFar_mart z hzH hoR_lt
      have hY_stop : Martingale (stoppedProcess Y τ_n) 𝓕 Q :=
        Martingale.stoppedProcess_of_rightContinuous hYm (fun x t => (hYc x).continuousAt.continuousWithinAt) hτ_st
      have hEq_stop : ∀ t, stoppedProcess Y τ_n t =ᵐ[Q]
          stoppedProcess (coupProc q o.word.ρL o.word.ρR W VL VR z) τ_n t := by
        intro t
        have hτT : ∀ x, (min (t : WithTop ℝ≥0) (τ_n x)).untopA ≤ cap x := fun x => by
          have h1 : (((min (t : WithTop ℝ≥0) (τ_n x)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ T x := by
            rw [coe_untopA_of_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))]
            exact (min_le_right _ _).trans (lifeLoc_le_T W V T n x)
          exact WithTop.coe_le_coe.1 h1
        filter_upwards [hYae] with x hx
        simp only [stoppedProcess]
        rw [hx ((min (t : WithTop ℝ≥0) (τ_n x)).untopA), min_eq_left (hτT x)]
      refine ⟨fun t => (hY_stop.integrable t).congr (hEq_stop t), fun s t hst A hA => ?_⟩
      rw [← integral_congr_ae (ae_restrict_of_ae (hEq_stop t)),
        ← integral_congr_ae (ae_restrict_of_ae (hEq_stop s))]
      exact (hY_stop.setIntegral_eq hst hA).symm
    have hNQ := InteractingSLE.Sec7.PhaseSelFull.martingale_driftProc_quadProc_of_setIntegral hq hW0 hWc hVLc hVRc
      hWa hVLa hVRa hordL hordR hτ_st hτ_le_n hbd_n hset_n
    exact ⟨martingale_stoppedProcess_martProc (ρ := ρ) (W := W) (V := V) hτ_le_n hNQ.1,
      martingale_stoppedProcess_martProc_sq_sub (κ := q) (ρ := ρ) hτ_st hτ_le_n hbd_n hWc hWa hVa
        hpathV hNQ.1 hNQ.2⟩
  -- Build the continued Brownian motion `B` on `DiskPair × Ω₀` via `PhaseSelFull.martingale_exp_lifeLoc`!
  set S : ℕ → DiskPair → ℝ≥0 := lifeLocN W V T
  set Bv : ℝ≥0 → DiskPair → ℝ := fun t x => martProc ρ W V t x / Real.sqrt q
  have hSmono : ∀ x, Monotone fun m => S m x := fun x m m' hmm' => by
    have h := lifeLoc_mono (T := T) hWc hVc x hmm'
    simp only at h; rw [← coe_lifeLocN, ← coe_lifeLocN] at h; exact WithTop.coe_le_coe.1 h
  have hSm : ∀ (m : ℕ) (u : ℝ≥0), Measurable[𝓕 u] fun x => min u (S m x) := by
    intro m u
    have hσ := isStoppingTime_lifeLoc hWc hVc hWa hVa hT_st m
    refine measurable_of_Iic (mδ := 𝓕 u) fun c => ?_
    by_cases hc : u ≤ c
    · have : (fun x => min u (S m x)) ⁻¹' Iic c = univ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]; exact (min_le_left _ _).trans hc
      rw [this]; exact @MeasurableSet.univ _ (𝓕 u)
    · push_neg at hc
      have : (fun x => min u (S m x)) ⁻¹' Iic c = {x | lifeLoc W V T m x ≤ c} := by
        ext x; simp only [mem_preimage, mem_Iic, min_le_iff, mem_setOf_eq, S, ← coe_lifeLocN W V T m x, WithTop.coe_le_coe]
        exact ⟨fun h => h.resolve_left (not_le.2 hc), Or.inr⟩
      rw [this]; exact 𝓕.mono hc.le _ (hσ c)
  have hTC := WholeField.isTCExpMartingale_annClock (𝒢 := fun _ : ℕ => 𝓕) (fun _ => monotone_const)
    hSmono hSm (fun x => (continuous_martProc hWc hVc x).div_const _)
    (fun x => by simp [Bv, martProc, martValue])
    (fun m a => martingale_exp_lifeLoc hq hWc hVc (hMM_n m).1 (hMM_n m).2 a)
  rw [iSupFiltration_const] at hTC
  obtain ⟨Ω₀, m₀, P₀, hP₀, 𝓦, β, hβ, hβc, hβ0⟩ := OneForce.exists_filteredBrownian
  obtain ⟨hB, hBc⟩ := WholeField.IsTCExpMartingale.isFilteredBrownianReal_complNoise hTC
    (LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hβ) hβc hβ0
  let B : ℝ≥0 → DiskPair × Ω₀ → ℝ :=
    WholeField.complNoise (fun u ω => martProc ρ W V (WholeField.annClock S u ω) ω / Real.sqrt q) (WholeField.annClock S) β
  have hB_eq : ∀ (p : DiskPair × Ω₀) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ T p.1 →
      B t p = martProc ρ W V t p.1 / Real.sqrt q := fun p t ht => by
    have hc : WholeField.annClock S t p.1 = t := annClock_lifeLocN_eq hWc hVc ht
    dsimp only [B]; rw [WholeField.complNoise_of_eq hc, hc]
  -- Assemble `Sec2.IsSLEEvolutionUpTo` on `(DiskPair × Ω₀, Q.prod P₀, prodFiltration 𝓕 𝓦)`!
  refine ⟨Ω₀, m₀, P₀, hP₀, 𝓦, B, ?_⟩
  let 𝓖 := WholeField.prodFiltration 𝓕 𝓦
  have hT_fst_st : IsStoppingTime 𝓖 (fun p : DiskPair × Ω₀ => T p.1) := isStoppingTime_fst hT_st
  have hT_le_m : ∀ t : ℝ≥0, MeasurableSet[𝓖 t] {p : DiskPair × Ω₀ | (cap p.1 : ℝ≥0∞) ≤ t} := fun t => by
    have heq : {p : DiskPair × Ω₀ | (cap p.1 : ℝ≥0∞) ≤ t} = {p : DiskPair × Ω₀ | T p.1 ≤ t} := by
      ext p; simp only [mem_setOf_eq, T, WithTop.coe_le_coe, ENNReal.coe_le_coe]
    rw [heq]; exact hT_fst_st t
  have hantiL : ∀ x i, Antitone fun t => VL i t x := fun x i a b hab => by
    dsimp only [VL, limg]; exact neg_le_neg (rightImg_mono_time (hDc x).neg _ a.2 hab)
  have hmonoR : ∀ x j, Monotone fun t => VR j t x := fun x j a b hab =>
    rightImg_mono_time (hDc x) _ a.2 hab
  have hidxL : ∀ x t, Antitone fun i => VL i t x := fun x t i j hij => by
    dsimp only [VL, limg]; exact neg_le_neg (rightImg_mono_index (hDc x).neg t.2 (neg_le_neg (hword_ord.1 hij)))
  have hidxR : ∀ x t, Monotone fun j => VR j t x := fun x t i j hij =>
    rightImg_mono_index (hDc x) t.2 (hword_ord.2.2.1 hij)
  have hmergeL : ∀ x i j s t, s ≤ t → VL i s x = VL j s x → VL i t x = VL j t x := fun x i j s t hst h => by
    dsimp only [VL, limg] at h ⊢; rw [neg_inj] at h ⊢
    exact rightImg_eq_of_eq' (hDc x).neg s.2 hst h
  have hmergeR : ∀ x i j s t, s ≤ t → VR i s x = VR j s x → VR i t x = VR j t x := fun x i j s t hst h =>
    rightImg_eq_of_eq' (hDc x) s.2 hst h
  have hsep : ∀ x t, 0 < t → ∀ i j, VL i t x = W t x → VR j t x ≠ W t x := fun x t ht i j hL hR' => by
    have hsum := rightImg_add_rightImg_neg_ge (hDc x) (o.word.xR j) (-o.word.xL i) t.2
    dsimp only [VL, VR, W, limg] at hL hR'
    have hpos : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 ht)
    have hsum' : 4 * Real.sqrt (t : ℝ) ≤ D x (t : ℝ) + (-D x (t : ℝ)) := by
      have h1 := hsum.trans_eq (congrArg₂ (· + ·) hR' (neg_eq_iff_eq_neg.1 hL))
      exact h1
    linarith
  -- Legal word `o.word` never triggers `ThresholdCondition`!
  have hnot_thr : ∀ x t, ¬ ForceWord.ThresholdCondition o.word.ρL o.word.ρR (W t x) (fun i => VL i t x) (fun j => VR j t x) := by
    intro x t
    have hleg := (opening_word_legal hv).2
    rintro (hL | hR')
    · let SL := Finset.univ.filter (fun i : Fin o.word.left.length => VL i t x = W t x)
      by_cases hne : SL.Nonempty
      · let iM := SL.max' hne
        have hiM : VL iM t x = W t x := (Finset.mem_filter.1 (Finset.max'_mem SL hne)).2
        have hSL_eq : SL = Finset.univ.filter (fun i : Fin o.word.left.length => |o.word.xL i| ≤ |o.word.xL iM|) := by
          ext i; simp only [SL, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [abs_of_nonpos (hword_ord.2.1 i), abs_of_nonpos (hword_ord.2.1 iM), neg_le_neg_iff]
          constructor
          · intro hi; exact hword_ord.1 (Finset.le_max' SL i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
          · intro hle
            have h1 : VL iM t x ≤ VL i t x := by
              dsimp only [VL, limg]
              exact neg_le_neg (rightImg_mono_index (hDc x).neg t.2 (neg_le_neg hle))
            exact le_antisymm (hordL x t i) (hiM ▸ h1)
        have hsum_eq : (∑ i ∈ SL, o.word.ρL i) = o.word.cum .left |o.word.xL iM| := by
          rw [hSL_eq, Word.cum, Finset.sum_filter]; rfl
        have hsum_eq' : (∑ i with (fun i => VL i t x) i = W t x, o.word.ρL i) = o.word.cum .left |o.word.xL iM| := hsum_eq
        linarith [hleg .left |o.word.xL iM| (abs_nonneg _), hsum_eq']
      · change (∑ i ∈ SL, o.word.ρL i) ≤ -2 at hL
        rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at hL; linarith
    · let SR := Finset.univ.filter (fun j : Fin o.word.right.length => VR j t x = W t x)
      by_cases hne : SR.Nonempty
      · let jM := SR.max' hne
        have hjM : VR jM t x = W t x := (Finset.mem_filter.1 (Finset.max'_mem SR hne)).2
        have hSR_eq : SR = Finset.univ.filter (fun j : Fin o.word.right.length => |o.word.xR j| ≤ |o.word.xR jM|) := by
          ext j; simp only [SR, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [abs_of_nonneg (hword_ord.2.2.2 j), abs_of_nonneg (hword_ord.2.2.2 jM)]
          constructor
          · intro hj; exact hword_ord.2.2.1 (Finset.le_max' SR j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))
          · intro hle
            have h1 : VR j t x ≤ VR jM t x := rightImg_mono_index (hDc x) t.2 hle
            exact le_antisymm (hjM ▸ h1) (hordR x t j)
        have hsum_eq : (∑ j ∈ SR, o.word.ρR j) = o.word.cum .right |o.word.xR jM| := by
          rw [hSR_eq, Word.cum, Finset.sum_filter]; rfl
        have hsum_eq' : (∑ j with (fun j => VR j t x) j = W t x, o.word.ρR j) = o.word.cum .right |o.word.xR jM| := hsum_eq
        linarith [hleg .right |o.word.xR jM| (abs_nonneg _), hsum_eq']
      · change (∑ j ∈ SR, o.word.ρR j) ≤ -2 at hR'
        rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty] at hR'; linarith
  -- Vanishing singular defects up to `T` via `PhaseSelFull.ae_forceDefect_{left,right}_eq_zero_before`!
  have hsk : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hW_dec : ∀ (t : ℝ≥0) (p : DiskPair × Ω₀), (t : WithTop ℝ≥0) ≤ T p.1 →
      W t p.1 = Real.sqrt q * B t p -
        (1 / 2) * ((∑ i, o.word.ρL i * (VL i t p.1 - o.word.xL i)) +
          ∑ j, o.word.ρR j * (VR j t p.1 - o.word.xR j)) := fun t p ht => by
    rw [hB_eq p t ht]; exact driver_eq_sqrt_mul_sub hq hW0 hVL0 hVR0 t p.1
  have hdefL := ae_forceDefect_left_eq_zero_before (P := Q.prod P₀) (𝓕 := 𝓖) (ρL := o.word.ρL) (ρR := o.word.ρR)
    (xL := fun _ => o.word.xL) (xR := fun _ => o.word.xR) (W := fun t p => W t p.1)
    (VL := fun i t p => VL i t p.1) (VR := fun j t p => VR j t p.1) hsk
    (LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hB) hT_fst_st hW_dec
    (fun p => hWc p.1) (stronglyAdapted_fst hWa) (fun i => stronglyAdapted_fst (hVLa i))
    (fun j => stronglyAdapted_fst (hVRa j)) (fun p => hpathL p.1) (fun p => hpathR p.1)
    (fun p => hordL p.1) (fun p => hantiL p.1) (fun p => hmonoR p.1) (fun p => hmergeL p.1)
    (fun p => hidxL p.1) (fun p => hsep p.1)
  have hdefR := ae_forceDefect_right_eq_zero_before (P := Q.prod P₀) (𝓕 := 𝓖) (ρL := o.word.ρL) (ρR := o.word.ρR)
    (xL := fun _ => o.word.xL) (xR := fun _ => o.word.xR) (W := fun t p => W t p.1)
    (VL := fun i t p => VL i t p.1) (VR := fun j t p => VR j t p.1) hsk
    (LocalTime.isFilteredPreBrownian_of_isFilteredBrownianReal hB) hT_fst_st hW_dec
    (fun p => hWc p.1) (stronglyAdapted_fst hWa) (fun i => stronglyAdapted_fst (hVLa i))
    (fun j => stronglyAdapted_fst (hVRa j)) (fun p => hpathL p.1) (fun p => hpathR p.1)
    (fun p => hordR p.1) (fun p => hantiL p.1) (fun p => hmonoR p.1) (fun p => hmergeR p.1)
    (fun p => hidxR p.1) (fun p => hsep p.1)
  refine ⟨hB, adaptedBefore_of_stronglyAdapted hT_le_m (stronglyAdapted_fst hWa),
    fun i => adaptedBefore_of_stronglyAdapted hT_le_m (stronglyAdapted_fst (hVLa i)),
    fun j => adaptedBefore_of_stronglyAdapted hT_le_m (stronglyAdapted_fst (hVRa j)), ?_⟩
  filter_upwards [hdefL, hdefR] with p hLp hRp
  have hdL : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < cap p.1 → ∀ i, forceDefect (fun s => W s p.1) (fun s => VL i s p.1) t = 0 :=
    fun {t} ht i => hLp t (WithTop.coe_le_coe.2 (ENNReal.coe_lt_coe.1 ht).le)
      (fun u _ _ => (InteractingSLE.Sec7.Aux117.colliderNe_of_not_thresholdCondition
        (ρR := o.word.ρR) (vR := fun j s => VR j s p.1) (hnot_thr p.1 u)).1) i
  have hdR : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < cap p.1 → ∀ j, forceDefect (fun s => W s p.1) (fun s => VR j s p.1) t = 0 :=
    fun {t} ht j => hRp t (WithTop.coe_le_coe.2 (ENNReal.coe_lt_coe.1 ht).le)
      (fun u _ _ => (InteractingSLE.Sec7.Aux117.colliderNe_of_not_thresholdCondition
        (ρL := o.word.ρL) (vL := fun i s => VL i s p.1) (hnot_thr p.1 u)).2) j
  refine ⟨hW0 p.1, fun i => hVL0 i p.1, fun j => hVR0 j p.1,
    (hWc p.1).continuousOn, fun i => (hVLc i p.1).continuousOn, fun j => (hVRc j p.1).continuousOn,
    fun _ => hidxL p.1 _, fun _ i => hordL p.1 _ i, fun _ j => hordR p.1 _ j, fun _ => hidxR p.1 _,
    fun _ i => (hpathL p.1 i).intervalIntegrable_inv_sub _,
    fun _ j => (hpathR p.1 j).intervalIntegrable_inv_sub _,
    fun {t} ht => ?_, fun {t} ht i => ?_, fun {t} ht j => ?_,
    fun i => by
      change volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < (cap p.1 : ℝ≥0∞) ∧ W s.toNNReal p.1 = VL i s.toNNReal p.1} = 0
      exact measure_mono_null (by intro s hs; exact ⟨hs.1, hs.2.2.symm⟩) (hpathL p.1 i).2.2.2,
    fun j => by
      change volume {s : ℝ | 0 ≤ s ∧ (s.toNNReal : ℝ≥0∞) < (cap p.1 : ℝ≥0∞) ∧ W s.toNNReal p.1 = VR j s.toNNReal p.1} = 0
      exact measure_mono_null (by intro s hs; exact ⟨hs.1, hs.2.2.symm⟩) (hpathR p.1 j).2.2.2,
    fun _ => hnot_thr p.1 _⟩
  · have hdec := hW_dec t p (WithTop.coe_le_coe.2 (ENNReal.coe_lt_coe.1 ht).le)
    dsimp only [W] at hdec
    rw [Finset.sum_congr rfl fun i _ => integral_weight_div_eq (o.word.ρL i) (o.word.xL i) (hVL0 i p.1) (hdL ht i),
      Finset.sum_congr rfl fun j _ => integral_weight_div_eq (o.word.ρR j) (o.word.xR j) (hVR0 j p.1) (hdR ht j),
      ← Finset.mul_sum, ← Finset.mul_sum, hdec]
    ring
  · have h := hdL ht i; simp only [forceDefect, hVL0 i p.1] at h; linarith
  · have h := hdR ht j; simp only [forceDefect, hVR0 j p.1] at h; linarith

end IGBlueprint.Lib.N24_1
end
