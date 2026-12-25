import IGBlueprint.Lib.PrintedR4AQCoupling
import IGBlueprint.Lib.PrintedR4APInt

/-!
The field given the singular line at the stopping times of the driving filtration, for a drive, a
field and a sampled process with the properties of `CfDrive`, `CfFacts` and sampling: the
conditional characteristic function has the mean `singularMean` and the zero boundary covariance off
the hull, and the hull is a local set.
-/

set_option autoImplicit false

noncomputable section

open scoped Classical NNReal ENNReal RealInnerProductSpace ComplexConjugate

namespace IGBlueprint.PrintedIV.R4A

open InteractingSLE InteractingSLE.Coupling
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace LQGMetric QuantumZipper
open GFF Ito LocalSets

universe v

variable {Ω : Type v} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {nL nR : ℕ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}
  {ζ : Ω → ℝ≥0∞} {κ α β : ℝ} {z : ℂ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ}
  {vL₀ : Fin nL → ℝ} {vR₀ : Fin nR → ℝ} {u : Ω → ℝ≥0 → ℂ → ℝ} {u₀ : ℂ → ℝ}

theorem CfDrive.isMeasurableKilledDriving (hD : CfDrive P 𝓕 W VL VR ζ) :
    IsMeasurableKilledDriving W VL VR ζ := by
  intro r A hA
  have hlive : MeasurableSet {ω | (r : ℝ≥0∞) < ζ ω} := by
    have h := 𝓕.le r _ (hD.adW r univ MeasurableSet.univ)
    simpa using h
  have hk : ∀ X : ℝ≥0 → Ω → ℝ, AdaptedBefore 𝓕 ζ X →
      Measurable fun ω => if (r : ℝ≥0∞) < ζ ω then X r ω else 0 := by
    intro X hX B hB
    have e : (fun ω => if (r : ℝ≥0∞) < ζ ω then X r ω else 0) ⁻¹' B
        = {ω | (r : ℝ≥0∞) < ζ ω ∧ X r ω ∈ B}
          ∪ ({ω | (r : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ B}) := by
      ext ω
      by_cases h : (r : ℝ≥0∞) < ζ ω <;> simp [h]
    rw [e]
    exact (𝓕.le r _ (hX r B hB)).union (hlive.compl.inter (MeasurableSet.const _))
  have hm : Measurable fun ω =>
      ((if (r : ℝ≥0∞) < ζ ω then W r ω else 0),
        (fun i => if (r : ℝ≥0∞) < ζ ω then VL i r ω else 0),
        fun i => if (r : ℝ≥0∞) < ζ ω then VR i r ω else 0) :=
    (hk W hD.adW).prodMk ((measurable_pi_iff.2 fun i => hk _ (hD.adL i)).prodMk
      (measurable_pi_iff.2 fun i => hk _ (hD.adR i)))
  have e : {ω | (r : ℝ≥0∞) < ζ ω ∧ (W r ω, fun i => VL i r ω, fun i => VR i r ω) ∈ A}
      = {ω | (r : ℝ≥0∞) < ζ ω} ∩ (fun ω =>
        ((if (r : ℝ≥0∞) < ζ ω then W r ω else 0),
          (fun i => if (r : ℝ≥0∞) < ζ ω then VL i r ω else 0),
          fun i => if (r : ℝ≥0∞) < ζ ω then VR i r ω else 0)) ⁻¹' A := by
    ext ω
    by_cases h : (r : ℝ≥0∞) < ζ ω <;> simp [h]
  rw [e]
  exact hlive.inter (hm hA)

theorem measurableSet_of_zero {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {s : Set Ω}
    (hs : MeasurableSet[𝓕 0] s) : MeasurableSet[hτ.measurableSpace] s := by
  rw [IsStoppingTime.measurableSet]
  exact ⟨le_iSup (fun i => 𝓕 i) 0 _ hs, fun i => (𝓕.mono zero_le _ hs).inter (hτ i)⟩

/-- The singular mean depends on the driver only through the map and the hull at time `t`, and on
the harmonic function only through its values in the half plane. -/
theorem singularMean_congr {W V : ℝ → ℝ} {t : ℝ} {u v : ℂ → ℝ} {z w : ℂ}
    (hf : fwdMap W t = fwdMap V t) (hK : fwdHull W t = fwdHull V t)
    (hl : logDerivFwd W t w = logDerivFwd V t w) (huv : u (fwdMap V t w) = v (fwdMap V t w)) :
    singularMean κ α β W t u z w = singularMean κ α β V t v z w := by
  have hq : quotLog W t z = quotLog V t z := by
    unfold quotLog
    rw [hf, hK]
  simp only [singularMean, InteractingSLE.couplingMean, hq, hf, hl, huv]

/-- On the hull complement, the mean read off a state path is the singular mean of its driver. -/
theorem singularMean_drvC {f : C(ℝ≥0, DState nL nR)} {r : ℝ≥0} {w : ℂ}
    (hz : z ∈ H \ fwdHull (drvC f r) r) (hw : w ∈ H \ fwdHull (drvC f r) r) :
    singularMean κ α β (drvC f r) r (stateExt κ ρL ρR (f r)) z w
      = canonMean κ α β ρL ρR z (f, r) w := by
  have hr : (0 : ℝ) ≤ r := r.coe_nonneg
  have hcont := continuous_drvC f r
  have h0 := drvC_zero f r
  have hld : logDerivFwd (drvC f r) r w = -quotInt (drvC f r) r w w := by
    rw [quotInt_eq _ hr, logDerivFwd]
    simp only [sq]
  have hq : quotLog (drvC f r) r z w = -quotInt (drvC f r) r z w := by
    rw [quotInt_eq _ hr, quotLog_eq hcont h0 hr hz hw]
  simp only [singularMean, InteractingSLE.couplingMean, canonMean, hq, hld]

/-- **The field given the line**, at a stopping time of the driving filtration. -/
theorem condExp_singularLine
    (hD : CfDrive P 𝓕 W VL VR ζ) (hF : CfFacts κ P 𝓕 W ζ u u₀) (hκ : 0 < κ)
    (h : Ω → DistOn upperHalfPlaneOpens) (hh : ∀ ψ, Measurable fun ω => h ω ψ)
    {ι : Type*} [Countable ι] (U : ι → Set ℂ) (s : ι → Ω → ℝ≥0)
    (hs : ∀ i, IsStoppingTime (usualAugmentation 𝓕 P) fun ω => (s i ω : WithTop ℝ≥0))
    (hsafe : ∀ i, ∀ᵐ ω ∂P, (s i ω : ℝ≥0∞) < ζ ω ∧
      Disjoint (U i) (fwdHull (fun r : ℝ => W r.toNNReal ω) (s i ω)))
    (hsamp : ∀ i, IsSampledAt κ W u P h (U i) (hs i))
    (hexh : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → ∀ K : Set ℂ, IsCompact K → K ⊆ H →
      Disjoint K (fwdHull (fun r : ℝ => W r.toNNReal ω) t) → ∃ i, K ⊆ U i ∧ t ≤ s i ω)
    (hstartL : ∀ᵐ ω ∂P, ∀ i, VL i 0 ω = vL₀ i) (hstartR : ∀ᵐ ω ∂P, ∀ i, VR i 0 ω = vR₀ i)
    (hform : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      z ∈ H \ fwdHull (fun r : ℝ => W r.toNNReal ω) t ∧
      ∀ w ∈ H \ fwdHull (fun r : ℝ => W r.toNNReal ω) t,
        u ω t (fwdMap (fun r : ℝ => W r.toNNReal ω) t w)
          = stateExt κ ρL ρR (W t ω, fun i => VL i t ω, fun i => VR i t ω)
              (fwdMap (fun r : ℝ => W r.toNNReal ω) t w)
            + flowShift α β (fun r : ℝ => W r.toNNReal ω) t z w + mirrorPart α β z w)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime (drivingFiltration P hX) τ) (hτζ : ∀ᵐ ω ∂P, (τ ω : ℝ≥0∞) < ζ ω)
    (u' : Ω → ℂ → ℝ)
    (hu' : ∀ ω, IsBoundedHarmonicExtension
      (forceBoundaryData κ ρL ρR (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω))
      (forceJumpSet (fun i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)
        (fun i => VR i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω)) (u' ω))
    (φ : TestOn upperHalfPlaneOpens) :
    ∀ᵐ ω ∂P, Disjoint (tsupport φ)
        (fwdHull (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0)) →
      condExp hτ.measurableSpace P (fun ω' => Complex.exp (Complex.I * (h ω' φ : ℂ))) ω =
        Complex.exp (Complex.I * ((∫ w, singularMean κ α β
            (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) (u' ω) z w * φ w : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * loewnerGreenEnergy (fun s : ℝ => W s.toNNReal ω)
            ((τ ω).untopD 0 : ℝ≥0) φ : ℝ) : ℂ)) := by
  have := hF.prob
  set 𝓗 := killedDrivingFiltration hX with h𝓗
  set 𝓓 := drivingFiltration P hX with h𝓓
  set τ' : Ω → ℝ≥0 := fun ω => (τ ω).untopD 0 with hτ'def
  have hτf : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := hτζ.mono fun _ h => ne_top_of_lt_zeta h
  have hτ' : IsStoppingTime 𝓓 fun ω => (τ' ω : WithTop ℝ≥0) := isStoppingTime_untopD (𝓕 := 𝓗) hτ hτf
  have hnull : ∀ s : Set Ω, MeasurableSet s → P s = 0 → MeasurableSet[𝓓 0] s := fun s hs h0 =>
    measurableSet_usualAugmentation_of_null (𝓕 := 𝓗) hs h0 0
  have hσeq : hτ.measurableSpace = hτ'.measurableSpace := measurableSpace_untopD_eq hnull hτ hτf hτ'
  have hτζ' : ∀ᵐ ω ∂P, (τ' ω : ℝ≥0∞) < ζ ω := hτζ.mono fun ω h => coe_untopD_lt_zeta h
  have hD' : CfDrive P 𝓗 W VL VR ζ :=
    ⟨adaptedBefore_killedDriving_W hX, adaptedBefore_killedDriving_VL hX,
      adaptedBefore_killedDriving_VR hX, hD.path⟩
  set a : ℝ≥0 := ((∑ i, |vL₀ i|) + ∑ i, |vR₀ i|).toNNReal with ha
  have hE : ExitData P 𝓗 W VL VR ζ vL₀ vR₀ a τ' :=
    ⟨hτ', hτζ', hstartL, hstartR, Real.le_coe_toNNReal _⟩
  set g : Ω → ℂ := fun ω =>
    canonVal κ α β 1 ρL ρR z φ (stPath hD' hE τ' ω, τ' ω) with hg
  have hgm : StronglyMeasurable[hτ.measurableSpace] g := by
    rw [hσeq]
    let _ : MeasurableSpace Ω := IsStoppingTime.measurableSpace hτ'
    have hτm : Measurable[IsStoppingTime.measurableSpace hτ'] τ' :=
      WithTop.measurable_untopA.comp hτ'.measurable
    exact (measurable_canonVal (measurable_stPath hD' hE hτ') hτm
      φ.contDiff.continuous.measurable).stronglyMeasurable
  -- the good paths, as a set known at time zero
  set Q : Ω → Prop := fun ω => ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
    z ∈ H \ fwdHull (fun r : ℝ => W r.toNNReal ω) t ∧
    ∀ w ∈ H \ fwdHull (fun r : ℝ => W r.toNNReal ω) t,
      u ω t (fwdMap (fun r : ℝ => W r.toNNReal ω) t w)
        = stateExt κ ρL ρR (W t ω, fun i => VL i t ω, fun i => VR i t ω)
            (fwdMap (fun r : ℝ => W r.toNNReal ω) t w)
          + flowShift α β (fun r : ℝ => W r.toNNReal ω) t z w + mirrorPart α β z w with hQ
  set N : Set Ω := toMeasurable P {ω | ¬ Q ω} with hN
  have hN0 : P N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 hform
  have hNm : MeasurableSet[hτ.measurableSpace] N :=
    measurableSet_of_zero hτ (hnull N (measurableSet_toMeasurable _ _) hN0)
  set G := goodSet P W VL VR ζ vL₀ vR₀ τ' with hG
  have hGm : MeasurableSet[hτ.measurableSpace] G :=
    measurableSet_of_zero hτ (measurableSet_goodSet hD' hE 0)
  obtain ⟨E', hE'm, hE'sub, hE'ae, -, hE'path, -⟩ :=
    exists_drivingStopped_measurable_s (κ := κ) (ρL := ρL) (ρR := ρR) hD hX φ hτ hτζ u' hu'
  set E'' : Set Ω := E' ∩ (G ∩ Nᶜ) with hE''
  have hE''m : MeasurableSet[hτ.measurableSpace] E'' :=
    MeasurableSet.inter (m := hτ.measurableSpace) hE'm
      (MeasurableSet.inter (m := hτ.measurableSpace) hGm
        (MeasurableSet.compl (m := hτ.measurableSpace) hNm))
  have hGNae : ∀ᵐ ω ∂P, ω ∈ G ∩ Nᶜ := by
    have h1 : ∀ᵐ ω ∂P, ω ∉ N := by
      rw [ae_iff]
      simpa using hN0
    filter_upwards [goodSet_ae hD' hE, h1] with ω h2 h3 using ⟨h2, h3⟩
  -- the value on the good set
  have main : ∀ ω ∈ E'',
      g ω = cfAt κ W u φ 1 τ' ω ∧
      g ω = Complex.exp (Complex.I * ((∫ w, singularMean κ α β
            (fun s : ℝ => W s.toNNReal ω) (τ' ω) (u' ω) z w * φ w : ℝ) : ℂ) -
          (((1 / 2 : ℝ) * loewnerGreenEnergy (fun s : ℝ => W s.toNNReal ω) (τ' ω) φ : ℝ) : ℂ)) := by
    rintro ω ⟨hω, hωG, hωN⟩
    have hQω : Q ω := by
      by_contra hc
      exact hωN (subset_toMeasurable P _ hc)
    have hgp := goodPath_of_mem hωG
    set r : ℝ≥0 := τ' ω with hr
    have hrζ : (r : ℝ≥0∞) < ζ ω := hgp.2.2.2
    set f := stPath hD' hE τ' ω with hf
    have hfval : ∀ t ≤ r, f t = (W t ω, fun i => VL i t ω, fun i => VR i t ω) := by
      intro t ht
      show stS G τ' W VL VR (min t (τ' ω)) ω = _
      simp only [stS, ← hr, min_eq_left ht, stp_of_le hωG (ht.trans hr.le)]
    have hf0 : (f 0).1 = 0 := by
      rw [hfval 0 zero_le]
      exact hgp.1.1
    have hr0 : (0 : ℝ) ≤ r := r.coe_nonneg
    have hVc := continuous_drvC f r
    have heq : EqOn (fun s : ℝ => W s.toNNReal ω) (drvC f r) (Icc 0 (r : ℝ)) := by
      intro s hs
      have hsr : s.toNNReal ≤ r := Real.toNNReal_le_iff_le_coe.2 hs.2
      simp only [drvC, hf0, sub_zero, min_eq_left hsr, hfval _ hsr]
    obtain ⟨t', hrt', ht'ζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hrζ
    have hrt : (r : ℝ) < t' := by exact_mod_cast ENNReal.coe_lt_coe.1 hrt'
    have hWc : ContinuousOn (fun s : ℝ => W s.toNNReal ω) (Icc 0 (t' : ℝ)) :=
      hgp.1.2.1.comp continuous_real_toNNReal.continuousOn fun s hs =>
        lt_of_le_of_lt (ENNReal.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 hs.2)) ht'ζ
    have hK : fwdHull (fun s : ℝ => W s.toNNReal ω) r = fwdHull (drvC f r) r :=
      LocalExt.fwdHull_congr_of_continuousOn hWc hVc.continuousOn hr0 hrt heq
    have hfm : fwdMap (fun s : ℝ => W s.toNNReal ω) r = fwdMap (drvC f r) r :=
      funext fun w => InteractingSLE.Ito.fwdMap_congr_of_eqOn heq
    have hld : ∀ x, logDerivFwd (fun s : ℝ => W s.toNNReal ω) r x = logDerivFwd (drvC f r) r x :=
      fun x => congrFun (QuantumZipper.CharFunRhs.logDerivFwd_eq_of_eqOn hr0 fun s hs => heq hs) x
    have hzK : z ∈ H \ fwdHull (drvC f r) r := hK ▸ (hQω r hrζ).1
    have hsub : tsupport φ ⊆ H \ fwdHull (drvC f r) r := fun w hw =>
      ⟨φ.tsupport_subset hw, hK ▸ disjoint_left.1 (hE'sub hω) hw⟩
    have huf : ∀ w ∈ tsupport φ, u ω r (fwdMap (drvC f r) r w)
        = stateExt κ ρL ρR (f r) (fwdMap (drvC f r) r w) + flowShift α β (drvC f r) r z w
          + mirrorPart α β z w := by
      intro w hw
      have h1 := (hQω r hrζ).2 w (hK.symm ▸ hsub hw)
      have hfs : flowShift α β (fun s : ℝ => W s.toNNReal ω) r z w
          = flowShift α β (drvC f r) r z w := by
        have hq : quotLog (fun s : ℝ => W s.toNNReal ω) r z = quotLog (drvC f r) r z := by
          unfold quotLog
          rw [hfm, hK]
        simp only [flowShift, hq, hfm]
      rw [hfm, hfs] at h1
      rw [h1, hfval r le_rfl]
    have hc := cfAt_eq_canonVal (κ := κ) (α := α) (β := β) (θ := 1) (ρL := ρL) (ρR := ρR) (z := z)
      (W := W) (u := u) (f := f) (r := r) (ω := ω) (ψ := φ)
      (fun t ht => by rw [hfval t ht]) hf0 huf hzK hsub
    refine ⟨hc.symm, ?_⟩
    have he : loewnerGreenEnergy (fun s : ℝ => W s.toNNReal ω) r φ = canonEnergy (f, r) φ := by
      simp only [loewnerGreenEnergy, canonEnergy, hfm]
    have huv : EqOn (u' ω) (stateExt κ ρL ρR (f r)) H := by
      have h1 := extension_stateExt (κ := κ) (ρL := ρL) (ρR := ρR) (f r)
      rw [hfval r le_rfl] at h1
      have h2 := Impl.eqOn_of_isBoundedHarmonicExtension
        (Impl.forceJumpSet_finite (InteractingSLE.Ito.weightWord ρL ρR) (fun i => VL i r ω - W r ω)
          (fun i => VR i r ω - W r ω)) (hu' ω) h1
      rw [hfval r le_rfl]
      exact h2.symm
    have hm : (∫ w, singularMean κ α β (fun s : ℝ => W s.toNNReal ω) r (u' ω) z w * φ w)
        = ∫ w, canonMean κ α β ρL ρR z (f, r) w * φ w := by
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      by_cases hw : w ∈ tsupport φ
      swap
      · simp only [image_eq_zero_of_notMem_tsupport hw, mul_zero]
      have hwa := hsub hw
      have hfw : fwdMap (drvC f r) r w ∈ H := InteractingSLE.Ito.im_fwdMap_pos hVc hr0 hwa ⟨hr0, le_rfl⟩
      refine congrArg (· * φ w) ?_
      rw [singularMean_congr (V := drvC f r) (v := stateExt κ ρL ρR (f r)) hfm hK (hld w)
        (huv hfw), singularMean_drvC hzK hwa]
    show canonVal κ α β 1 ρL ρR z φ (f, r) = _
    simp only [canonVal, hm, he]
    push_cast
    ring_nf
  have hcond := condExp_cexp_s hD hF hκ h hh U s hs hsafe hsamp hexh hX hτ hτζ φ E'' hE''m
    (inter_subset_left.trans hE'sub)
    (by
      filter_upwards [hE'ae, hGNae] with ω h1 h2 hd using ⟨h1 hd, h2⟩)
    (fun ω hω => hE'path ω hω.1) g (hgm.indicator hE''m) (fun ω hω => (main ω hω).1)
  filter_upwards [hcond, hE'ae, hGNae] with ω h1 h2 h3 hd
  rw [h1 hd]
  exact (main ω ⟨h2 hd, h3⟩).2

end IGBlueprint.PrintedIV.R4A
