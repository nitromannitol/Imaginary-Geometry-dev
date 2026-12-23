import IGBlueprint.Lib.N24_1FinCoreA

/-!
# Node 24.1: the converse at the clock

Second half of the converse: the reference kernel at every stop, locality through the clock, and
`ExitFibre.exists_stoppedHullCoupling`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_1Fin

open QuantumZipper (H fwdHull)
open LQGMetric (TestOn DistOn IsZeroBoundaryGFF)
open InteractingSLE.LocalExt (cfVal)
open InteractingSLE.Restart InteractingSLE.Restart.DomainMarkov
open InteractingSLE.Restart.FlowStopIdentCMI (CMCut)
open SupercriticalConformalCovariance.GM24 (smoothDist)
open InteractingSLE.Sec5
open InteractingSLE.Sec5.Aux61Win (meanF IsCutoffOn)
open InteractingSLE.Sec5.Aux61Act (shiftField)
open InteractingSLE.Sec7.PocketTraversal

namespace ExitFibre

variable {S : Type} [mS : MeasurableSpace S] {nL nR : ℕ} {xL : Fin nL → ℝ}
  {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (D : ExitFibre S xL xR ρL ρR)


/-- **The reference kernel at every stop under the tilt.** -/
theorem isCouplingCharFun_tilt : Coupling.MartMeans.IsCouplingCharFun D.κ ρL ρR D.tilt
    (drivingFiltration D.tilt D.killed) D.W D.VL D.VR D.e D.field :=
  Restart.StoppedK2.isCouplingCharFun_of_dyadic_reg D.killed _
    (fun ψ => (LQGMetric.measurable_distOn_apply ψ).comp D.measurable_field)
    D.isDyadicSampled_tilt (ae_of_all _ D.isForceReg)

theorem driving_eq_tilt : drivingFiltration D.P D.killed = drivingFiltration D.tilt D.killed :=
  Aux61R2.drivingFiltration_congr D.ac_tilt D.tilt_ac D.killed

theorem harmonic_u0 : InnerProductSpace.HarmonicOnNhd D.u0 H := D.u0_ext.1

theorem centred_eq (ω : S) : WholeField.centredField D.field D.u0 ω =
    D.field0 ω + smoothDist upperHalfPlaneOpens fun z => (fun _ => (0 : ℝ)) z - D.F.neg.f z := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [WholeField.centredField_apply D.field D.harmonic_u0 ω φ, D.field_eq]
  have hc : ContinuousOn (fun z => (fun _ => (0 : ℝ)) z - D.F.neg.f z) H :=
    continuousOn_const.sub D.F.neg.smooth.continuous.continuousOn
  have e : smoothDist upperHalfPlaneOpens (fun z => (fun _ => (0 : ℝ)) z - D.F.neg.f z) φ =
      ∫ z, D.F.f z * φ z := by
    rw [SupercriticalConformalCovariance.GM24.smoothDist_apply hc]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show φ z * (0 - D.F.neg.f z) = _
    rw [CMCut.neg_f]; ring
  show _ = D.field0 ω φ + smoothDist upperHalfPlaneOpens _ φ
  rw [e]
  have i1 : Integrable fun z => D.u0 z * φ z :=
    (Sec7.PocketCoupling.continuous_mul_of_tsupport_subset QuantumZipper.isOpen_H D.continuousOn_u0 φ
      φ.tsupport_subset).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have i2 : Integrable fun z => D.F.f z * φ z :=
    (D.F.smooth.continuous.mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have e2 : ∫ z, (D.u0 z + D.F.f z) * φ z = (∫ z, D.u0 z * φ z) + ∫ z, D.F.f z * φ z := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (ae_of_all _ fun z => add_mul _ _ _)
  rw [e2]; ring

/-- Locality under the tilt at the strict stops. -/
theorem locality_centred {τ : S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (drivingFiltration D.P D.killed) τ)
    (hτe : ∀ᵐ ω ∂D.P, (τ ω : ℝ≥0∞) < D.e ω) :
    IsLocalSet (fun ω => fwdHull (Ito.rpath (D.W · ω)) ((τ ω).untopD 0 : ℝ≥0))
      (WholeField.centredField D.field D.u0) D.tilt := by
  have hpath : ∀ᵐ ω ∂D.P, ContinuousOn (fun t => D.W t ω) {t | (t : ℝ≥0∞) < D.e ω} ∧
      D.W 0 ω = 0 := ae_of_all _ fun ω => ⟨(D.continuous ω).continuousOn, D.zero ω⟩
  have hl := Restart.DomainMarkov.isLocalSet_hull_of_members D.gff
    (Coupling.adaptedBefore_killedDriving_W D.killed) hpath D.members hτ hτe
  have h := Restart.FlowStopIdentCMI.isLocalSet_withDensity_cmiCut hl D.measurable_field0 D.F.neg
    (fun n z => D.F.neg.abs_testSeq_le n z) (fun z => D.F.neg.tendsto_testSeq z) D.ae_tendsto_Λ
    D.kc_pos D.isProbabilityMeasure_tilt (q := fun _ => 0)
    (fun z _ => InnerProductSpace.harmonicAt_const 0)
  have e : WholeField.centredField D.field D.u0 = fun ω => D.field0 ω +
      smoothDist upperHalfPlaneOpens fun z => (fun _ => (0 : ℝ)) z - D.F.neg.f z :=
    funext D.centred_eq
  rw [e]
  exact h

theorem gaussian (u₀ : ℂ → ℝ) (hu₀ : IsBoundedHarmonicExtension
    (forceBoundaryData D.κ ρL ρR xL xR) (forceJumpSet xL xR) u₀) :
    LQGMetric.IsZBGFFProcess upperHalfPlaneOpens (fun φ ω => D.field ω φ - ∫ z, u₀ z * φ z) D.tilt := by
  apply Sec7.Lemma71J.isZBGFFProcess_of_isCouplingCharFun D.isCouplingCharFun_tilt D.measurable_field _ hu₀
  filter_upwards [D.tilt_ac.ae_le D.ae_e_pos] with ω hω
  exact ⟨hω, (D.continuous ω).continuousOn, D.zero ω,
    fun i => geomLW_zero D.continuous D.zero (D.ordered.2.1 i),
    fun j => geomRW_zero D.continuous D.zero (D.ordered.2.2.2 j)⟩

/-- Locality through the clock, by increasing filled hulls. -/
theorem locality_le {τ : S → WithTop ℝ≥0}
    (hτ : IsStoppingTime (drivingFiltration D.P D.killed) τ)
    (hτe : ∀ᵐ ω ∂D.tilt, (τ ω : ℝ≥0∞) ≤ D.e ω ∧ τ ω ≠ ⊤) :
    IsLocalSet (fun ω => fwdHull (Ito.rpath (D.W · ω)) ((τ ω).untopD 0 : ℝ≥0)) D.field D.tilt := by
  have hτeP : ∀ᵐ ω ∂D.P, (τ ω : ℝ≥0∞) ≤ D.e ω ∧ τ ω ≠ ⊤ := D.ac_tilt.ae_le hτe
  have hs₀ := Coupling.isStoppingTime_untopD hτ (hτeP.mono fun _ h => h.2)
  let s : ℕ → S → ℝ≥0 := fun n ω => min ((τ ω).untopD 0) (D.T n ω)
  have hH : IsHarmonicDistOn (smoothDist upperHalfPlaneOpens D.u0) H :=
    WholeField.isHarmonicDistOn_smoothDist D.harmonic_u0
  have hg : IsZeroBoundaryGFF upperHalfPlaneOpens (WholeField.centredField D.field D.u0) D.tilt := by
    refine ⟨WholeField.measurable_centredField D.measurable_field D.u0, ?_⟩
    have he : (fun φ ω => WholeField.centredField D.field D.u0 ω φ) =
        fun φ ω => D.field ω φ - ∫ z, D.u0 z * φ z := by
      funext φ ω
      exact WholeField.centredField_apply D.field D.harmonic_u0 ω φ
    rw [he]
    exact D.gaussian D.u0 D.u0_ext
  have hloc : ∀ n, IsLocalSet (fun ω => fwdHull (Ito.rpath (D.W · ω)) (s n ω))
      (WholeField.centredField D.field D.u0) D.tilt := by
    intro n
    have hsn : IsStoppingTime (drivingFiltration D.P D.killed) fun ω => (s n ω : WithTop ℝ≥0) := by
      exact hs₀.min (D.announcing.1 n)
    have hlt : ∀ᵐ ω ∂D.P, (s n ω : ℝ≥0∞) < D.e ω :=
      (D.announcing.2.2.1 n).mono fun ω h => (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt h
    have hl := D.locality_centred hsn hlt
    simpa only [WithTop.untopD_coe] using hl
  have hlim : ∀ᵐ ω ∂D.tilt, Tendsto (fun n => (s n ω : ℝ≥0∞)) atTop
      (𝓝 (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞)) := by
    refine D.tilt_ac.ae_le ?_
    filter_upwards [RetAux79.ae_tendsto_of_isAnnouncingSeq D.announcing, hτeP] with ω ht hτω
    have hle : (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ≤ D.e ω := by
      change (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ (D.e ω : WithTop ℝ≥0)
      rw [Coupling.coe_untopD_of_ne_top hτω.2]
      exact hτω.1
    simpa only [s, ENNReal.coe_min, min_eq_left hle] using
      (tendsto_const_nhds (x := (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞))).min ht
  have hl := FlowStopIdentCMI.cmiXHullLocalityLimitStatement D.tilt _ hg D.W D.zero D.continuous
    s (fun ω => (τ ω).untopD 0) (fun ω => monotone_const.min (D.announcing.2.1 ω))
    (fun _ _ => min_le_left _ _) hlim hloc
  have hadd := Coupling.IsLocalSet.add_dist hl hH
  simpa only [WholeField.centredField, sub_add_cancel] using hadd

/-- The frozen driver is adapted. -/
theorem adapted : StronglyAdapted (drivingFiltration D.tilt D.killed) D.W := by
  have e : D.W = RLC.OrdModel.frzDrv D.e D.W := by
    funext t ω
    by_cases h0 : 0 < D.e ω
    · by_cases ht : (t : ℝ≥0∞) ≤ D.e ω
      · exact (RLC.OrdModel.frzDrv_eq (D.continuous ω) h0 ht).symm
      · have hfin : D.e ω ≠ ⊤ := fun h => ht (by rw [h]; exact le_top)
        have hle : D.e ω ≤ t := (not_le.1 ht).le
        have hle' : (D.e ω).toNNReal ≤ t := by
          have := ENNReal.toNNReal_mono ENNReal.coe_ne_top hle
          simpa using this
        rw [RLC.OrdModel.frzDrv, if_pos h0, StoppedK2.frz_eq_min h0 hfin (D.continuous ω).continuousOn t,
          min_eq_right hle', D.frozen ω t hle]
    · have h1 : D.e ω = 0 := le_antisymm (not_lt.1 h0) zero_le
      rw [RLC.OrdModel.frzDrv, if_neg h0, D.frozen ω t (by rw [h1]; exact zero_le), h1,
        ENNReal.toNNReal_zero, D.zero]
  have h := RLC.OrdModel.stronglyAdapted_frzDrv D.killed
  rw [← e] at h
  exact fun t => (h t).mono (Ito.le_usualAugmentation _ _ t)

/-- **The converse.** Under the tilt the pair is the reference coupling stopped at the clock. -/
theorem exists_stoppedHullCoupling :
    ∃ (ν : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure ν)
      (𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (S × (ℕ → ℝ))))
      (B : ℝ≥0 → S × (ℕ → ℝ) → ℝ),
      StoppedExtend.IsStoppedHullCoupling D.κ xL xR ρL ρR (D.tilt.prod ν) 𝓕 (fun t p => D.W t p.1)
        (fun i t p => geomLW D.W (fun _ => xL) i t p.1)
        (fun j t p => geomRW D.W (fun _ => xR) j t p.1) B (fun p => D.e p.1) (fun p => D.field p.1) := by
  have hF := D.ordered
  have hinit : ∀ᵐ ω ∂D.tilt, 0 < D.e ω ∧
      ContinuousOn (D.W · ω) {t | (t : ℝ≥0∞) < D.e ω} ∧ D.W 0 ω = 0 ∧
      (∀ i, D.VL i 0 ω = xL i) ∧ ∀ j, D.VR j 0 ω = xR j := by
    filter_upwards [D.tilt_ac.ae_le D.ae_e_pos] with ω hω
    exact ⟨hω, (D.continuous ω).continuousOn, D.zero ω,
      fun i => geomLW_zero D.continuous D.zero (hF.2.1 i),
      fun j => geomRW_zero D.continuous D.zero (hF.2.2.2 j)⟩
  have hint := fun φ => Coupling.MartMeans2.integrable_apply_of_isCouplingCharFun D.isCouplingCharFun_tilt
    hinit φ ((LQGMetric.measurable_distOn_apply φ).comp D.measurable_field)
  have hrc : (drivingFiltration D.tilt D.killed).IsRightContinuous := by
    unfold drivingFiltration; infer_instance
  have hann : Coupling.IsAnnouncingSeq (drivingFiltration D.tilt D.killed) D.tilt D.e D.T := by
    rw [← D.driving_eq_tilt]
    exact Aux61R2.isAnnouncingSeq_of_ac D.announcing D.tilt_ac
  exact FlowStopIdentCMI.exists_stoppedHullCoupling_prod_of_clock D.κ_pos
    hF.2.1 hF.2.2.2 hF.1 hF.2.2.1 D.zero D.continuous D.adapted
    (Aux54.isStoppingTime_lifetime_driving D.killed)
    (fun A hA h0 => Ito.measurableSet_usualAugmentation_of_null hA h0 0) hann
    D.measurable_field hint D.gaussian D.isCouplingCharFun_tilt (D.tilt_ac.ae_le D.threshold) D.killed le_rfl
    hann.1
    (fun ω n m hnm => WithTop.coe_le_coe.2 (hann.2.1 ω hnm))
    (ae_all_iff.2 hann.2.2.1)
    (RetAux79.ae_tendsto_of_isAnnouncingSeq hann)
    (fun τ hτ => D.locality_le (D.driving_eq_tilt ▸ hτ))

end ExitFibre

end IGBlueprint.Lib.N24_1Fin
