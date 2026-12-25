import IGBlueprint.Lib.PrintedR4AGoStop
import IGBlueprint.Lib.PrintedR4AGoSingCap

/-!
# The ordinary field given the drive, at capped times

As `exists_sigma_stopped_field`, for any increasing family of stopping times of the drive, in particular for the
localising times capped at a fixed time.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open QuantumZipper (H fwdHull fwdMap logDerivFwd)
open InteractingSLE InteractingSLE.StoppedPath InteractingSLE.Coupling LQGMetric

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {nL nR : ℕ}
  {X : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
  {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {a : ℝ≥0} {T : ℕ → Ω → ℝ≥0} {z : ℂ}

/-- **The field given the drive at any increasing family of stopping times of the drive.** -/
theorem exists_sigma_stopped_field_of_isST {κ : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    {Br : ℝ≥0 → Ω → ℝ} {h : Ω → DistOn upperHalfPlaneOpens}
    (hD : CfDrive P 𝓕 X VL VR ζ) (hX : IsMeasurableKilledDriving X VL VR ζ)
    (hk : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime (drivingFiltration P hX) τ),
      (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) →
      ∀ u : Ω → ℂ → ℝ,
        (∀ ω, IsBoundedHarmonicExtension
            (forceBoundaryData κ ρL ρR (fun i => VL i ((τ ω).untopD 0) ω - X ((τ ω).untopD 0) ω)
              (fun i => VR i ((τ ω).untopD 0) ω - X ((τ ω).untopD 0) ω))
            (forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - X ((τ ω).untopD 0) ω)
              (fun i => VR i ((τ ω).untopD 0) ω - X ((τ ω).untopD 0) ω))
            (u ω)) →
        ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P,
          Disjoint (tsupport φ) (fwdHull (fun s : ℝ => X s.toNNReal ω)
              ((τ ω).untopD 0 : ℝ≥0)) →
            condExp hτ.measurableSpace P
                (fun ω' => Complex.exp (Complex.I * (h ω' φ : ℂ))) ω =
              Complex.exp (Complex.I * ((∫ w, couplingMean κ (fun s : ℝ => X s.toNNReal ω)
                  ((τ ω).untopD 0 : ℝ≥0) (u ω) w * φ w : ℝ) : ℂ) -
                (((1 / 2 : ℝ) * loewnerGreenEnergy (fun s : ℝ => X s.toNNReal ω)
                  ((τ ω).untopD 0 : ℝ≥0) φ : ℝ) : ℂ)))
    (hvL : ∀ᵐ o ∂P, ∀ i, VL i 0 o = vL₀ i) (hvR : ∀ᵐ o ∂P, ∀ i, VR i 0 o = vR₀ i)
    (hgauge : (∑ i, |vL₀ i|) + ∑ i, |vR₀ i| ≤ (a : ℝ))
    {σ : ℕ → Ω → ℝ≥0} (hst : ∀ k, IsST (drivingFiltration P hX) (σ k))
    (hmono : ∀ n k o, σ (min k n) o ≤ σ n o) (mσ : ∀ n, Measurable (σ n))
    {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)} (mY : ∀ n, Measurable (Y n))
    (stopped : ∀ n, ∀ᵐ o ∂P, ∀ t, Y n o t
      = (X (min t (σ n o)) o, fun i => VL i (min t (σ n o)) o, fun i => VR i (min t (σ n o)) o))
    (before : ∀ᵐ o ∂P, ∀ n, (σ n o : ℝ≥0∞) < ζ o) (n : ℕ) :
    ∃ 𝒢 : {m : MeasurableSpace Ω // m ≤ mΩ},
      (∀ G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)), MeasurableSet G →
        MeasurableSet[𝒢.1] ((fun o => (Y n o, fun k => σ (min k n) o)) ⁻¹' G)) ∧
      ∀ χ : TestOn upperHalfPlaneOpens, ∀ᵐ o ∂P,
        Disjoint (tsupport χ) (fwdHull (drvC (Y n o) (σ n o)) (σ n o)) →
        (P[fun o' => Complex.exp (Complex.I * (h o' χ : ℂ)) | 𝒢.1]) o
          = Complex.exp (Complex.I * ((∫ y, couplingMean κ (drvC (Y n o) (σ n o)) (σ n o)
                (stateExt κ ρL ρR (Y n o (σ n o))) y * χ y : ℝ) : ℂ)
              - (((1 / 2 : ℝ) * loewnerGreenEnergy (drvC (Y n o) (σ n o)) (σ n o) χ : ℝ) : ℂ)) := by
  have hD' : CfDrive P (killedDrivingFiltration hX) X VL VR ζ :=
    ⟨adaptedBefore_killedDriving_W hX, adaptedBefore_killedDriving_VL hX,
      adaptedBefore_killedDriving_VR hX, hD.path⟩
  have hτ : IsStoppingTime (drivingFiltration P hX) fun o => (σ n o : WithTop ℝ≥0) := hst n
  refine ⟨⟨hτ.measurableSpace, hτ.measurableSpace_le⟩, fun G hG => ?_, fun χ => ?_⟩
  · have hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[hτ.measurableSpace] s :=
      fun s hs h0 => measurableSet_of_zero hτ
        (InteractingSLE.Ito.measurableSet_usualAugmentation_of_null
          (𝓕 := killedDrivingFiltration hX) hs h0 0)
    have hE : ExitData P (killedDrivingFiltration hX) X VL VR ζ vL₀ vR₀ a (σ n) :=
      ⟨hst n, before.mono fun o h => h n, hvL, hvR, hgauge⟩
    set V : Ω → C(ℝ≥0, DState nL nR) := stPath hD' hE (σ n) with hV
    have hVm : Measurable[hτ.measurableSpace] V := measurable_stPath hD' hE (hst n)
    have hck : ∀ k, Measurable[hτ.measurableSpace] (σ (min k n)) := fun k => by
      have h1 : IsStoppingTime (drivingFiltration P hX) fun o => (σ (min k n) o : WithTop ℝ≥0) :=
        hst _
      have h2 : Measurable[h1.measurableSpace] (σ (min k n)) :=
        WithTop.measurable_untopA.comp h1.measurable
      exact h2.mono (h1.measurableSpace_mono hτ fun o => WithTop.coe_le_coe.2 (hmono n k o)) le_rfl
    have hS' : MeasurableSet[hτ.measurableSpace]
        ((fun o => (V o, fun k => σ (min k n) o)) ⁻¹' G) := by
      let _ : MeasurableSpace Ω := hτ.measurableSpace
      exact (hVm.prodMk (measurable_pi_iff.2 hck)) hG
    have hSm : MeasurableSet ((fun o => (Y n o, fun k => σ (min k n) o)) ⁻¹' G) :=
      ((mY n).prodMk (measurable_pi_iff.2 fun k => mσ _)) hG
    have hYV : ∀ᵐ o ∂P, Y n o = V o := by
      filter_upwards [stopped n, goodSet_ae hD' hE] with o h1 h2
      refine ContinuousMap.ext fun t => ?_
      have h3 : min (min t (σ n o)) (σ n o) = min t (σ n o) := min_eq_left (min_le_right _ _)
      rw [h1 t]
      show _ = stS (goodSet P X VL VR ζ vL₀ vR₀ (σ n)) (σ n) X VL VR (min t (σ n o)) o
      simp only [stS, stp_of_le h2 (min_le_right t (σ n o))]
    set A := (fun o => (Y n o, fun k => σ (min k n) o)) ⁻¹' G with hA
    set B := (fun o => (V o, fun k => σ (min k n) o)) ⁻¹' G with hB
    have hBm : MeasurableSet B := hτ.measurableSpace_le _ hS'
    have hAB : ∀ᵐ o ∂P, (o ∈ A ↔ o ∈ B) := hYV.mono fun o ho => by
      simp only [hA, hB, mem_preimage, ho]
    have h1 : MeasurableSet[hτ.measurableSpace] (A \ B) :=
      hnull _ (hSm.diff hBm) (measure_eq_zero_iff_ae_notMem.2
        (hAB.mono fun o ho h => h.2 (ho.1 h.1)))
    have h2 : MeasurableSet[hτ.measurableSpace] (B \ A) :=
      hnull _ (hBm.diff hSm) (measure_eq_zero_iff_ae_notMem.2
        (hAB.mono fun o ho h => h.2 (ho.2 h.1)))
    have e1 : A = (B \ (B \ A)) ∪ (A \ B) := by
      ext o
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    rw [e1]
    exact @MeasurableSet.union Ω hτ.measurableSpace _ _
      (@MeasurableSet.diff Ω hτ.measurableSpace _ _ hS' h2) h1
  · set u : Ω → ℂ → ℝ := fun o => stateExt κ ρL ρR
      (X (σ n o) o, fun i => VL i (σ n o) o, fun i => VR i (σ n o) o) with hu
    have hu' := hk (fun o => (σ n o : WithTop ℝ≥0)) hτ (before.mono fun o h => h n) u
      (fun o => extension_stateExt (κ := κ) (ρL := ρL) (ρR := ρR)
        (X (σ n o) o, fun i => VL i (σ n o) o, fun i => VR i (σ n o) o)) χ
    filter_upwards [hu', stopped n, before, hD.path] with o h1 h2 h3 h4 hdis
    set r : ℝ≥0 := σ n o with hr
    set f := Y n o with hf
    have hfr : f r = (X r o, fun i => VL i r o, fun i => VR i r o) := by
      rw [h2 r, min_self]
    have hf0 : (f 0).1 = 0 := by
      rw [h2 0, min_eq_left zero_le]
      exact h4.1
    have heq : EqOn (fun s : ℝ => X s.toNNReal o) (drvC f r) (Icc 0 (r : ℝ)) := by
      intro s hs
      have hsr : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hs.2
      simp only [drvC, hf0, sub_zero, min_eq_left hsr, h2 s.toNNReal]
    obtain ⟨t', hrt', ht'ζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (h3 n)
    have hrt : (r : ℝ) < t' := by exact_mod_cast ENNReal.coe_lt_coe.1 hrt'
    have hWc : ContinuousOn (fun s : ℝ => X s.toNNReal o) (Icc 0 (t' : ℝ)) :=
      h4.2.1.comp continuous_real_toNNReal.continuousOn fun s hs =>
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht'ζ
    have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
    have hK : fwdHull (fun s : ℝ => X s.toNNReal o) r = fwdHull (drvC f r) r :=
      InteractingSLE.LocalExt.fwdHull_congr_of_continuousOn hWc (continuous_drvC f r).continuousOn
        hr0 hrt heq
    have hfm : fwdMap (fun s : ℝ => X s.toNNReal o) r = fwdMap (drvC f r) r :=
      funext fun w => InteractingSLE.Ito.fwdMap_congr_of_eqOn heq
    have hld : ∀ x, logDerivFwd (fun s : ℝ => X s.toNNReal o) r x = logDerivFwd (drvC f r) r x :=
      fun x => congrFun (QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn hr0 fun s hs => heq hs) x
    have hm : (fun w => couplingMean κ (fun s : ℝ => X s.toNNReal o) r (u o) w * χ w)
        = fun w => couplingMean κ (drvC f r) r (stateExt κ ρL ρR (f r)) w * χ w := by
      funext w
      simp only [InteractingSLE.couplingMean, hfm, hld, hu, ← hr, hfr]
    have hen : loewnerGreenEnergy (fun s : ℝ => X s.toNNReal o) r χ
        = loewnerGreenEnergy (drvC f r) r χ := by
      simp only [loewnerGreenEnergy, hfm]
    have h5 := h1 (show Disjoint (tsupport χ) (fwdHull (fun s : ℝ => X s.toNNReal o) r) from
      hK ▸ hdis)
    rw [h5]
    show Complex.exp (Complex.I * ((∫ w, couplingMean κ (fun s : ℝ => X s.toNNReal o) r (u o) w
        * χ w : ℝ) : ℂ) - (((1 / 2 : ℝ) * loewnerGreenEnergy (fun s : ℝ => X s.toNNReal o) r χ
        : ℝ) : ℂ)) = _
    rw [hm, hen]

/-- **The field given the drive at the localising times capped at `r`.** -/
theorem exists_sigma_stopped_field_cap {κ : ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
    {Br : ℝ≥0 → Ω → ℝ} {h : Ω → DistOn upperHalfPlaneOpens}
    (hD : CfDrive P 𝓕 X VL VR ζ) (hX : IsMeasurableKilledDriving X VL VR ζ)
    (hk : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime (drivingFiltration P hX) τ),
      (∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω) →
      ∀ u : Ω → ℂ → ℝ,
        (∀ ω, IsBoundedHarmonicExtension
            (forceBoundaryData κ ρL ρR (fun i => VL i ((τ ω).untopD 0) ω - X ((τ ω).untopD 0) ω)
              (fun i => VR i ((τ ω).untopD 0) ω - X ((τ ω).untopD 0) ω))
            (forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - X ((τ ω).untopD 0) ω)
              (fun i => VR i ((τ ω).untopD 0) ω - X ((τ ω).untopD 0) ω))
            (u ω)) →
        ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P,
          Disjoint (tsupport φ) (fwdHull (fun s : ℝ => X s.toNNReal ω)
              ((τ ω).untopD 0 : ℝ≥0)) →
            condExp hτ.measurableSpace P
                (fun ω' => Complex.exp (Complex.I * (h ω' φ : ℂ))) ω =
              Complex.exp (Complex.I * ((∫ w, couplingMean κ (fun s : ℝ => X s.toNNReal ω)
                  ((τ ω).untopD 0 : ℝ≥0) (u ω) w * φ w : ℝ) : ℂ) -
                (((1 / 2 : ℝ) * loewnerGreenEnergy (fun s : ℝ => X s.toNNReal ω)
                  ((τ ω).untopD 0 : ℝ≥0) φ : ℝ) : ℂ)))
    (hS : SeqData P (killedDrivingFiltration hX) VL VR ζ vL₀ vR₀ a T) (e : ℕ → Win z a)
    {σ : ℕ → Ω → ℝ≥0} (hσ : σ = winSeq P X VL VR ζ vL₀ vR₀ T e) (mσ : ∀ n, Measurable (σ n))
    {Y : ℕ → Ω → C(ℝ≥0, DState nL nR)} (mY : ∀ n, Measurable (Y n))
    (stopped : ∀ n, ∀ᵐ o ∂P, ∀ t, Y n o t
      = (X (min t (σ n o)) o, fun i => VL i (min t (σ n o)) o, fun i => VR i (min t (σ n o)) o))
    (before : ∀ᵐ o ∂P, ∀ n, (σ n o : ℝ≥0∞) < ζ o) (r : ℝ≥0) (n : ℕ) :
    ∃ 𝒢 : {m : MeasurableSpace Ω // m ≤ mΩ},
      (∀ G : Set (C(ℝ≥0, DState nL nR) × (ℕ → ℝ≥0)), MeasurableSet G →
        MeasurableSet[𝒢.1]
          ((fun o => (capC (Y n o) r, fun k => min (σ (min k n) o) r)) ⁻¹' G)) ∧
      ∀ χ : TestOn upperHalfPlaneOpens, ∀ᵐ o ∂P,
        Disjoint (tsupport χ)
            (fwdHull (drvC (capC (Y n o) r) (min (σ n o) r)) (min (σ n o) r)) →
        (P[fun o' => Complex.exp (Complex.I * (h o' χ : ℂ)) | 𝒢.1]) o
          = Complex.exp (Complex.I * ((∫ y, couplingMean κ (drvC (capC (Y n o) r) (min (σ n o) r))
                  (min (σ n o) r) (stateExt κ ρL ρR (capC (Y n o) r (min (σ n o) r))) y
                    * χ y : ℝ) : ℂ)
              - (((1 / 2 : ℝ) * loewnerGreenEnergy (drvC (capC (Y n o) r) (min (σ n o) r))
                  (min (σ n o) r) χ : ℝ) : ℂ)) := by
  have hD' : CfDrive P (killedDrivingFiltration hX) X VL VR ζ :=
    ⟨adaptedBefore_killedDriving_W hX, adaptedBefore_killedDriving_VL hX,
      adaptedBefore_killedDriving_VR hX, hD.path⟩
  have hst : ∀ k, IsST (drivingFiltration P hX) (σ k) := fun k => by
    rw [hσ]
    exact isST_winSeq hD' hS e k
  have hmono : ∀ n k o, σ (min k n) o ≤ σ n o := fun n k o => by
    rw [hσ]
    exact winSeq_mono _ (min_le_right _ _)
  refine exists_sigma_stopped_field_of_isST (Br := Br) (σ := fun k o => min (σ k o) r)
    (Y := fun k o => capC (Y k o) r) hD hX hk hS.startL hS.startR hS.gauge
    (fun k => ?_) (fun n k o => min_le_min_right _ (hmono n k o))
    (fun k => (mσ k).min measurable_const) (fun k => (measurable_capC r).comp (mY k))
    (fun k => ?_) (before.mono fun o ho k =>
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) (ho k)) n
  · exact IsStoppingTime.min_const (hst k) r
  · filter_upwards [stopped k] with o ho t
    have e : min (min t r) (σ k o) = min t (min (σ k o) r) := by rw [min_assoc, min_comm r]
    rw [capC_apply, ho (min t r), e]

end IGBlueprint.PrintedIV.R4A
