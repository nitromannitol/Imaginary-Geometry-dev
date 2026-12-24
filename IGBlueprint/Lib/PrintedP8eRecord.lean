import IGBlueprint.Lib.PrintedP8eStage

/-!
# The coupling of a flow line at a stopping time of its path: the closed record

* `readSigma_spec`: an event of the path filtration is measurable and is known by the path.
* `path_stoppingTime`: a stopping time of the path, capped at the lifetime, is a stopping time of
  the usual driving filtration. The path may be anything after the lifetime.
* `stopped_record`: the stage stopped there, the conditional mean of the field given that stage,
  its Gaussian law with the Green function off the closed stopped trace, and the harmonicity of the
  mean there. This is `N42_1LaunchClosedLaw` for a stopping time which is not read off a test.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N42_1Announced IGBlueprint.Lib.N42_1ClosedCurveLaw
open IGBlueprint.Lib.N42_1ClosedHarmonic IGBlueprint.Lib.N42_1ClosedNoise
open IGBlueprint.Lib.N42_1StopVersion IGBlueprint.Lib.N42_1ClosedRead IGBlueprint.Lib.N2_2Integrand
open InteractingSLE InteractingSLE.LocalSets

theorem readSigma_spec {Ω H : Type} [MeasurableSpace Ω] [MeasurableSpace H] {P : Measure Ω}
    {F : Ω → H} {A : Set Ω} (hA : MeasurableSet[readSigma P F] A) :
    MeasurableSet A ∧ Known P (observed F) A := by
  induction hA with
  | basic u hu => exact hu
  | empty => exact ⟨MeasurableSet.empty, ∅, @MeasurableSet.empty _ (observed F), by simp⟩
  | compl t _ ih =>
    obtain ⟨h1, B, hB, he⟩ := ih
    exact ⟨h1.compl, Bᶜ, hB.compl, he.mono fun ω h => not_congr h⟩
  | iUnion f _ ih =>
    choose h1 B hB he using ih
    refine ⟨MeasurableSet.iUnion h1, ⋃ n, B n, MeasurableSet.iUnion hB, ?_⟩
    filter_upwards [ae_all_iff.2 he] with ω h
    simp only [mem_iUnion, h]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k : ℝ} {w : Word}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem path_stoppingTime (r : RecordedDrive w X) (hX : Measurable X)
    (hreg : ∀ᵐ ω ∂P, Lib.N2_3.Regular w (X ω) ∧ 0 < (X ω).life)
    {η : Ω → ℝ≥0 → ℂ} {x : ℝ}
    (htr : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ (X ω).life → (X ω).η t = η ω t - x)
    {τ : Ω → ℝ≥0∞}
    (hτ : ∀ t : ℝ≥0, MeasurableSet[readSigma P (fun ω => fun s : Iic t => η ω s)] {ω | τ ω ≤ t}) :
    IsStoppingTime (driveInfo P w X r) (fun ω => min (τ ω) (X ω).life) := by
  intro t
  obtain ⟨hm, A, ⟨D, hD, rfl⟩, he⟩ := readSigma_spec (hτ t)
  let E := {ω | (recovered w X t ω).2.2.2 ≤ (t : ℝ≥0∞)} ∪
    {ω | (fun s : Iic t => (recovered w X t ω).2.2.1 s + (x : ℂ)) ∈ D}
  have hE : MeasurableSet[killedDrivingFiltration r t] E := by
    have hr : Measurable[killedDrivingFiltration r t] (recovered w X t) := measurable_recovered r t
    have h4 : Measurable[killedDrivingFiltration r t] (fun ω => (recovered w X t ω).2.2.2) :=
      (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp hr
    have h3 : Measurable[killedDrivingFiltration r t]
        (fun ω (s : Iic t) => (recovered w X t ω).2.2.1 s + (x : ℂ)) :=
      (show Measurable fun p : Lib.N42_1PrefixRead.PrefixData => fun s : Iic t => p.2.2.1 s + (x : ℂ)
        from measurable_pi_iff.2 fun s => ((measurable_pi_apply (s : ℝ≥0)).comp
          (measurable_fst.comp (measurable_snd.comp measurable_snd))).add_const _).comp hr
    exact (measurableSet_le h4 measurable_const).union (hD.preimage h3)
  have hmeas : MeasurableSet {ω | min (τ ω) (X ω).life ≤ (t : ℝ≥0∞)} := by
    have e : {ω | min (τ ω) (X ω).life ≤ (t : ℝ≥0∞)} =
        {ω | τ ω ≤ t} ∪ {ω | (X ω).life ≤ t} := by
      ext ω
      simp only [mem_union, mem_ofPred_eq, min_le_iff]
    rw [e]
    exact hm.union (measurableSet_le (Lib.PathMeasurable.measurable_life.comp hX) measurable_const)
  apply Lib.N4_1Hit.measurableSet_aug_of_ae hmeas hE
  filter_upwards [hreg, htr, he] with ω ⟨h, p⟩ ht hω
  have hr := recovered_eq h p t
  change min (τ ω) (X ω).life ≤ (t : ℝ≥0∞) ↔
    (recovered w X t ω).2.2.2 ≤ (t : ℝ≥0∞) ∨
      (fun s : Iic t => (recovered w X t ω).2.2.1 s + (x : ℂ)) ∈ D
  rw [hr, min_le_iff]
  change τ ω ≤ (t : ℝ≥0∞) ∨ (X ω).life ≤ (t : ℝ≥0∞) ↔
    (if (X ω).life ≤ (t : ℝ≥0∞) then (X ω).life else ⊤) ≤ (t : ℝ≥0∞) ∨
      (fun s : Iic t => (X ω).η (min t s) + (x : ℂ)) ∈ D
  by_cases hl : (X ω).life ≤ (t : ℝ≥0∞)
  · simp [hl]
  · have hpath : (fun s : Iic t => (X ω).η (min t s) + (x : ℂ)) = fun s : Iic t => η ω s := by
      funext s
      have hs : (s : ℝ≥0) ≤ t := s.2
      rw [min_eq_right hs,
        ht s ((ENNReal.coe_le_coe.2 hs).trans (not_le.1 hl).le)]
      ring
    rw [ite_eq_right hl, hpath]
    simp only [hl, or_false, top_le_iff, ENNReal.coe_ne_top, false_or]
    exact hω

theorem stopped_record (hk : 0 < k) (hw : w.ready) (hC : SignedCoupling k w P F X B h)
    [IsProbabilityMeasure P] (hX : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    (r : RecordedDrive w X) {σ : Ω → ℝ≥0∞} (hσ : IsStoppingTime (driveInfo P w X r) σ)
    (hs : ∀ ω, σ ω ≤ (X ω).life)
    (hreg : ∀ᵐ ω ∂P, Lib.N2_3.Regular w (X ω) ∧ 0 < (X ω).life) :
    ∃ Z : Ω → Stage, Measurable Z ∧
      (∀ ω, Continuous (Z ω).W ∧ (∀ s i, Continuous ((Z ω).V s i)) ∧ Continuous (Z ω).η) ∧
      (∀ᵐ ω ∂P, (Z ω).life = σ ω ∧ (∀ t, (Z ω).W t = (X ω).W (min (t : ℝ≥0∞) (σ ω)).toNNReal) ∧
        (∀ s i t, (Z ω).V s i t = (X ω).V s i (min (t : ℝ≥0∞) (σ ω)).toNNReal) ∧
        (∀ t, (Z ω).η t = (X ω).η (min (t : ℝ≥0∞) (σ ω)).toNNReal)) ∧
      ∃ M : Ω → HField, Measurable[observed Z] M ∧
        (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
          fun ω => meanD w k φ - ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
        (∀ φ : HTest, P[fun ω => cis (h ω φ) | observed Z] =ᵐ[P]
          fun ω => charGaussian (M ω φ) (greenCov (stoppedDomain (X ω) (σ ω)) φ φ)) ∧
        ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (stoppedDomain (X ω) (σ ω)) := by
  have e : (fun ω => min (σ ω) (X ω).life) = σ := funext fun ω => min_eq_left (hs ω)
  obtain ⟨τ, hτ, hτζ, hmono, hle, hlim, -⟩ := announce_capped_stop hk hw hC r hσ
  have hle' : ∀ n, τ n ≤ σ := fun n ω => (hle n ω).trans (min_le_left _ _)
  have hlim' : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω)) := by
    filter_upwards [hlim] with ω hl
    rwa [min_eq_left (hs ω)] at hl
  have hGσ : (⨆ n, (hτ n).measurableSpace) ≤ hσ.measurableSpace :=
    iSup_le fun n => (hτ n).measurableSpace_mono hσ (hle' n)
  obtain ⟨Z, hZ, hZcont, hread⟩ := exists_closed_stage_version r hX hreg hτ hlim' hmono
  have hobs : observed Z ≤ hσ.measurableSpace := hZ.comap_le.trans hGσ
  have hZm : Measurable Z := fun s hs' => hσ.measurableSpace_le _ (hobs _ ⟨s, hs', rfl⟩)
  have hD : ∀ᵐ ω ∂P, (Lib.N4_5K.offTr (recordedCurve (Z ω)) : Set ℂ) =
      stoppedDomain (X ω) (σ ω) := by
    filter_upwards [hfg, hread] with ω hg hr
    exact recorded_domain_eq hg.2 (hZcont ω).2.2 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2 (hs ω)
  have hV (φ : HTest) := vcov_stoppedDomain hC (hfg.mono fun _ hg => hg.2) hτζ
    (ae_of_all _ hs) hmono hle' hlim' φ
  have hp : ∀ᵐ ω ∂P, IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR (X ω).W
      (fun i t => (X ω).toDrive.left w i t) (fun i t => (X ω).toDrive.right w i t) (B · ω)
        (X ω).life ∧
      Continuous (X ω).W ∧ (∀ i, Continuous ((X ω).toDrive.left w i)) ∧
      (∀ i, Continuous ((X ω).toDrive.right w i)) ∧ 0 < (X ω).life ∧ σ ω ≤ (X ω).life := by
    filter_upwards [hreg, hC.2.1.1.2.2.2.2] with ω hg hp
    exact ⟨hp, hg.1.1.1, fun i => hg.1.1.2.1 _ _, fun i => hg.1.1.2.1 _ _, hg.2, hs ω⟩
  have hI (φ : HTest) (n : ℕ) := closed_sum_read hk hC hp
    (hread.mono fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩) φ n
  obtain ⟨M, hM, hm, hχ⟩ := exists_mean_from_closed_stage hk hw.1 hC r hσ hobs
    (comap_measurable Z) (fun ω => (hZcont ω).1) hD hV hI
  have hh := ae_harmonic_closed hk hw.1 hC r hτ hτζ hmono hσ hle' hlim'
    (ae_of_all _ hs) (hfg.mono fun _ hg => hg.2) hm
  exact ⟨Z, hZm, hZcont, hread, M, hM, hm, hχ, hh⟩

end IGBlueprint.PrintedIV.Segment
