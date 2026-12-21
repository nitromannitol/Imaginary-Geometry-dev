import InteractingSLE.Spec.Supplement.GW2KM2StopLaw

/-! The closed active-field law for an arbitrary indexed force word.
The upstream stopping theorem is phrased for a word constructed from
boundary jumps. Here the same announcing-sequence kernel retains each
labelled force mark, including coincident marks, as required by `Stage.reword`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_1ActiveAnnounced

open InteractingSLE InteractingSLE.Exist InteractingSLE.Exist.StagedLaw
open InteractingSLE.Exist.Staged InteractingSLE.Restart LQGMetric QuantumZipper
open InteractingSLE.Theorem14 InteractingSLE.Theorem14.GW2KM2

/-- Actual closed active Gaussian characters under the announced history
for every admissible indexed word. The natural-end flag and full stopped
driver record have measurable versions in the same history. -/
theorem exists_closed_active_character {κ : ℝ} (hκ : 0 < κ) {nL nR : ℕ}
    {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} (θ : ℝ)
    {Ω : Type} [mΩ : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (g : Ω → DistOn upperHalfPlaneOpens) (E : Ω → (ℝ≥0 → ℝ) × ℝ≥0∞) (hE : Measurable E)
    (hreg : ∀ ω, IsRegularDriver (E ω)) {h' : Ω → DistOn upperHalfPlaneOpens} {𝓕 : Filtration ℝ≥0 mΩ}
    {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} (htr : ∀ ω, IsTranslateAddConst 0 (θ * chiC κ) (g ω) (h' ω))
    (hC : IsOptionalHullCoupling κ xL xR ρL ρR Q 𝓕 (fun s ω => (E ω).1 s) VL VR B (fun ω => (E ω).2) h')
    (hseed : ¬ ForceWord.ThresholdCondition ρL ρR 0 xL xR)
    (hX : IsMeasurableKilledDriving (fun s ω => (E ω).1 s) VL VR fun ω => (E ω).2)
    {T : Ω → ℝ≥0∞} (hTm : Measurable T) (hT : IsStoppingTime (drivingFiltration Q hX) (T : Ω → WithTop ℝ≥0))
    {ρLp ρRp xLp xRp : ℕ → ℝ} (hρL : ∀ i : Fin nL, ρLp i = ρL i) (hρR : ∀ j : Fin nR, ρRp j = ρR j)
    (hxL : ∀ i : Fin nL, xLp i = xL i) (hxR : ∀ j : Fin nR, xRp j = xR j) :
    ∃ (σ : ℕ → Ω → ℝ≥0) (hσ : Coupling.IsAnnouncingSeq (drivingFiltration Q hX) Q (fun ω => (E ω).2) σ),
      ∃ R' : Ω → RecData, Measurable[annSigmaR hT hσ.1] R' ∧
        (∀ᵐ ω ∂Q, (⨆ n, (stopSeqR T σ n ω : ℝ≥0∞)) = min (T ω) (E ω).2) ∧
        (∀ᵐ ω ∂Q, min (T ω) (E ω).2 ≠ ⊤ → R' ω = recOf (T ω) (E ω)) ∧
        ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂Q, min (T ω) (E ω).2 ≠ ⊤ →
          Q[fun ω' => Complex.exp (Complex.I * (recField κ (recOf (T ω') (E ω')) (g ω') φ : ℂ)) |
              annSigmaR hT hσ.1] ω =
            gaussCF (forceWord κ nL nR (fun i => markPosL (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xLp i))
              (fun j => markPos (rdrv (recOf (T ω) (E ω))) (rtime (recOf (T ω) (E ω))) (xRp j)) ρLp ρRp (θ * chiC κ)) φ := by
  classical
  set R : Ω → RecData := fun ω => recOf (T ω) (E ω) with hRdef
  have hRm : Measurable R := GW2Schedule.measurable_recOf_joint hE hreg hTm
  -- the announcing sequence and the stops
  have : (drivingFiltration Q hX).IsRightContinuous := Ito.isRightContinuous_usualAugmentation _ _
  obtain ⟨σ, hσ, -⟩ := WholeField.exists_isAnnouncingSeq_of_adapted (𝓖 := drivingFiltration Q hX) (B := B)
    (κ := κ) (xL := xL) (xR := xR)
    (fun s hs h0 => Ito.measurableSet_usualAugmentation_of_null hs h0 0)
    (Ito.adaptedBefore_mono (Ito.le_usualAugmentation _ _) (Coupling.adaptedBefore_killedDriving_W hX))
    (fun i => Ito.adaptedBefore_mono (Ito.le_usualAugmentation _ _) (Coupling.adaptedBefore_killedDriving_VL hX i))
    (fun i => Ito.adaptedBefore_mono (Ito.le_usualAugmentation _ _) (Coupling.adaptedBefore_killedDriving_VR hX i))
    hC.1.2.2.2.2 (hC.1.ae_tendsto_threshold hκ) hseed
  have hρ := isStoppingTime_stopSeqR hT hσ.1
  have h𝓗 : annSigmaR hT hσ.1 ≤ mΩ := annSigmaR_le hT hσ.1
  -- the version of the record
  have hKex : ∀ n, ∃ K : Ω → LocalExt.DrivingHist (nL) (nR),
      Measurable[(hρ n).measurableSpace] K ∧
      ∀ ω, IsIntegratedSLEPath κ (xL) (xR)
          (ρL) (ρR) (fun s => (E ω).1 s)
          (fun i s => VL i s ω) (fun j s => VR j s ω) (fun s => B s ω) (E ω).2 →
        (stopSeqR T σ n ω : ℝ≥0∞) < (E ω).2 →
        K ω = Sec7.stoppedHistory (Sec7.completedState (fun s ω => (E ω).1 s) VL VR fun ω => (E ω).2)
          (fun ω => (stopSeqR T σ n ω : WithTop ℝ≥0)) ω := fun n =>
    LocalExt.exists_measurable_stoppedHistory_version hX (hρ n)
  choose K hKm hKeq using hKex
  set R' : Ω → RecData := recVersionR T (stopSeqR T σ) K with hR'def
  have hR' : Measurable[annSigmaR hT hσ.1] R' :=
    @measurable_recVersionR Ω _ _ (annSigmaR hT hσ.1) T _ _
      (fun n => (measurable_stopSeqR hT hσ.1 n).mono (le_annSigmaR hT hσ.1 n) le_rfl)
      (fun n => (hKm n).mono (le_annSigmaR hT hσ.1 n) le_rfl) (measurableSet_forall_stopSeqR_lt hT hσ.1)
  set F : Set Ω := {ω | min (T ω) (E ω).2 ≠ ⊤} with hFdef
  set F' : Set Ω := {ω | (⨆ n, (stopSeqR T σ n ω : ℝ≥0∞)) ≠ ⊤} with hF'def
  have hF' : MeasurableSet[annSigmaR hT hσ.1] F' := by
    have hm : Measurable[annSigmaR hT hσ.1] fun ω => (⨆ n, (stopSeqR T σ n ω : ℝ≥0∞)) :=
      Measurable.iSup fun n => measurable_coe_nnreal_ennreal.comp
        ((measurable_stopSeqR hT hσ.1 n).mono (le_annSigmaR hT hσ.1 n) le_rfl)
    exact (hm (measurableSet_singleton ⊤)).compl
  have hFF' : ∀ᵐ ω ∂Q, ω ∈ F' ↔ ω ∈ F := by
    filter_upwards [hσ.2.2.2, ae_all_iff.2 hσ.2.2.1] with ω hann hlt
    have := iSup_coe_stopSeq (t := T ω) (σ := fun n => σ n ω) hlt hann
    change (⨆ n, ((min (T ω) (σ n ω : ℝ≥0∞)).toNNReal : ℝ≥0∞)) ≠ ⊤ ↔ min (T ω) (E ω).2 ≠ ⊤
    rw [this]
  have hRR' : ∀ᵐ ω ∂Q, ω ∈ F → R' ω = R ω := by
    filter_upwards [ae_isGoodStopPath_all hκ hreg hC.1 hseed, hσ.2.2.2, ae_all_iff.2 hσ.2.2.1, hC.1.2.2.2.2]
      with ω hgood hann hlt hp hωF
    exact recVersion_eq (T ω) (hgood (T ω) hωF) (hσ.2.1 ω) hlt hann fun n => hKeq n ω hp
      (lt_of_le_of_lt (ENNReal.coe_le_coe.2 (stopSeq_le (T ω) σ n ω)) (hlt n))
  have hcap : ∀ᵐ ω ∂Q, (⨆ n, (stopSeqR T σ n ω : ℝ≥0∞)) = min (T ω) (E ω).2 := by
    filter_upwards [hσ.2.2.2, ae_all_iff.2 hσ.2.2.1] with ω hann hlt
    exact iSup_coe_stopSeq (t := T ω) (σ := fun n => σ n ω) hlt hann
  refine ⟨σ,hσ,R',hR',hcap,hRR',?_⟩
  intro φ
  have hker := fun ψ => ae_condExp_cexp_stopR hκ hreg hC hseed hX hσ hT hρL hρR hxL hxR (θ * chiC κ) ψ
  have hM : ∀ r, ContinuousOn (stopMean κ nL nR xLp xRp ρLp ρRp (θ * chiC κ) r) (H \ stopHull r) := by
    intro r
    refine LocalExt.continuousOn_couplingMean_alive (continuous_rdrv r) (rtime_nonneg r) ?_
    exact (LocalExt.continuousOn_of_isBoundedHarmonicExtension
      (BoundaryWord.isBoundedHarmonicExtension_mean _ (isSorted_forceWord _ _ _ _ _ _ _ _))).add continuousOn_const
  have hpush := ae_condExp_cexp_pushTest (Q := Q) h𝓗 hC.2.1 hR' hFF' hRR' hM (fun ψ => hker ψ) φ
  -- the field read in the record chart, through the version
  set X : Ω → ℂ := fun ω => Complex.exp (Complex.I * (recField κ (R ω) (g ω) φ : ℂ)) with hXdef
  set Y : Ω → ℂ := fun ω => Complex.exp (Complex.I * (h' ω (Chart.pushTest (isConformal_recChart (R' ω)) φ) : ℂ))
    with hYdef
  set S : Ω → ℂ := fun ω => Complex.exp (Complex.I * (chartShift κ θ (R' ω) φ : ℂ)) with hSdef
  have hYi : Integrable Y Q := GFF.integrable_exp_I_mul
    (RandomTest.measurable_apply_of_forall_measurable hC.2.1 fun z =>
      ((measurable_pushTest_recChart φ z).comp hR').mono h𝓗 le_rfl)
  have hSm : StronglyMeasurable[annSigmaR hT hσ.1] S :=
    (@GFF.measurable_exp_I_mul Ω (annSigmaR hT hσ.1) _ ((measurable_chartShift κ θ φ).comp hR')).stronglyMeasurable
  have hSY : Integrable (fun ω => S ω * Y ω) Q :=
    hYi.bdd_mul (hSm.mono h𝓗).aestronglyMeasurable
      (Eventually.of_forall fun ω => (Complex.norm_exp_I_mul_ofReal _).le)
  have hpull : Q[fun ω => S ω * Y ω | annSigmaR hT hσ.1] =ᵐ[Q]
      fun ω => S ω * Q[Y | annSigmaR hT hσ.1] ω := by
    have hp := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hSm
      (by simpa [ContinuousLinearMap.mul_apply'] using hSY) hYi
    simpa [ContinuousLinearMap.mul_apply'] using hp
  have hg : Measurable g := by
    refine LQGMetric.measurable_distOn_iff.2 fun ψ => ?_
    have e : (fun ω => g ω ψ) = fun ω => h' ω ψ - θ * chiC κ * ∫ z, ψ z := by
      funext ω
      have := htr ω ψ ψ (fun z => by rw [Complex.ofReal_zero, add_zero])
      linarith
    rw [e]
    exact ((measurable_distOn_apply ψ).comp hC.2.1).sub_const _
  have hXr : Measurable fun ω => recField κ (R ω) (g ω) φ := by
    have h1 := (measurable_recField κ).comp (hRm.prodMk hg)
    have h2 := (measurable_distOn_apply φ).comp h1
    exact h2
  have hXi : Integrable X Q := by
    have h3 := GFF.integrable_exp_I_mul (P := Q) hXr
    exact h3
  have hXSY : ∀ᵐ ω ∂Q, ω ∈ F → X ω = S ω * Y ω := by
    filter_upwards [hRR'] with ω hR hωF
    show Complex.exp (Complex.I * (recField κ (R ω) (g ω) φ : ℂ)) =
      Complex.exp (Complex.I * (chartShift κ θ (R' ω) φ : ℂ)) *
        Complex.exp (Complex.I * (h' ω (Chart.pushTest (isConformal_recChart (R' ω)) φ) : ℂ))
    rw [hR hωF, recField_apply_eq (htr ω) (R ω) φ, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  -- the conditional law given the announced history
  have hcond : ∀ᵐ ω ∂Q, ω ∈ F → Q[X|annSigmaR hT hσ.1] ω = gaussCF (forceWord κ nL nR (fun i => markPosL (rdrv (R ω)) (rtime (R ω)) (xLp i)) (fun j => markPos (rdrv (R ω)) (rtime (R ω)) (xRp j)) ρLp ρRp (θ * chiC κ)) φ := by
    have hind : F'.indicator X =ᵐ[Q] F'.indicator (fun ω => S ω * Y ω) := by
      filter_upwards [hXSY, hFF'] with ω h1 h2
      by_cases hω : ω ∈ F'
      · rw [indicator_of_mem hω, indicator_of_mem hω, h1 (h2.1 hω)]
      · rw [indicator_of_notMem hω, indicator_of_notMem hω]
    have hc1 : Q[F'.indicator X|annSigmaR hT hσ.1] =ᵐ[Q] F'.indicator (Q[X|annSigmaR hT hσ.1]) :=
      condExp_indicator hXi hF'
    have hc2 : Q[F'.indicator (fun ω => S ω * Y ω)|annSigmaR hT hσ.1] =ᵐ[Q]
        F'.indicator (Q[fun ω => S ω * Y ω|annSigmaR hT hσ.1]) :=
      condExp_indicator hSY hF'
    have hc3 : Q[F'.indicator X|annSigmaR hT hσ.1] =ᵐ[Q]
        Q[F'.indicator (fun ω => S ω * Y ω)|annSigmaR hT hσ.1] := condExp_congr_ae hind
    filter_upwards [hc1, hc2, hc3, hpull, hpush, hFF', hRR'] with ω h1 h2 h3 h4 h5 h6 h7 hωF
    have hω : ω ∈ F' := h6.2 hωF
    have e1 : Q[X|annSigmaR hT hσ.1] ω = Q[fun ω => S ω * Y ω|annSigmaR hT hσ.1] ω := by
      have := h1.symm.trans (h3.trans h2)
      simpa only [indicator_of_mem hω] using this
    rw [e1, h4, h5 hωF]
    simp only [hSdef, h7 hωF]
    exact cexp_chartShift_mul_eq_gaussCF κ θ nL nR xLp xRp ρLp ρRp (R ω) φ
  exact hcond

end IGBlueprint.Lib.N42_1ActiveAnnounced

#print axioms IGBlueprint.Lib.N42_1ActiveAnnounced.exists_closed_active_character
