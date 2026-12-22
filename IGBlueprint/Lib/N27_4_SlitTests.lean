import IGBlueprint.Lib.N27_4TwoSlitConstruct
import IGBlueprint.Lib.N4_5ZN

/-!
# The mean of a cut slit on a fixed test

The local mean of a word cut at a fixed time, with its value on each fixed test off the hull and
the driving path of the stage. These are the statements of `N27_4SingleSlitSplit` and
`N27_4TwoSlitConstruct` with the two readings added.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem splitMean_of_const_stop_tested {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {q : ℝ} {w : Word} (hq : 0 < q) (hw : w.ordered)
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hC : SignedCoupling q w P F X B h)
    (r : RecordedDrive w X) (t : ℝ≥0)
    (htζ : ∀ᵐ ω ∂P, (t : ℝ≥0∞) < (X ω).life) :
    let hτ := isStoppingTime_const (driveInfo P w X r) t
    let b : Background := Background.proper hWin (w.mean q)
    ∃ (A : Ω → Window) (M : Ω → HField),
      Measurable[hτ.measurableSpace] A ∧
      Measurable[hτ.measurableSpace] M ∧
      (∀ ω, points (A ω) ⊆ IGBlueprint.H) ∧
      (∀ᵐ ω ∂P, points (A ω) = IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track t)) ∧
      SplitMean b P hτ.measurableSpace h A M ∧
      (∀ φ : HTest, ∀ᵐ ω ∂P, Disjoint (tsupport φ)
        (QuantumZipper.fwdHull (fun s : ℝ => (X ω).W s.toNNReal) (t : ℝ)) →
        M ω φ = ∫ z, N4_5W.stageMean q w (X ω) t z * φ z) ∧
      LocalMean b P h A M := by
  intro hτ b
  let τ : Ω → ℝ≥0∞ := fun _ => (t : ℝ≥0∞)
  haveI : IsProbabilityMeasure P := hC.1
  have hτ_le : hτ.measurableSpace ≤ mΩ := N2_2Integrand.stop_le hτ
  obtain ⟨A_set, hA_set_m, hA_set_ae, hA_set_open⟩ :=
    N2_2Integrand.exists_trace_version hC r hτ htζ
  let A : Ω → Window := fun ω => ⟨QuantumZipper.H \ A_set ω, (hA_set_open ω).2⟩
  have hA_meas : Measurable[hτ.measurableSpace] A :=
    measurable_window_of_hitting hA_set_m hA_set_open
  have hA_sub : ∀ ω, points (A ω) ⊆ IGBlueprint.H := fun ω => diff_subset
  have hA_eq : ∀ᵐ ω ∂P, points (A ω) = IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track t) := by
    filter_upwards [hA_set_ae] with ω hω
    change QuantumZipper.H \ A_set ω = IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track t)
    rw [hω]
    ext z; simp only [mem_diff, mem_inter_iff]; tauto
  obtain ⟨M, hM, hmean, hcf⟩ := N2_2Integrand.exists_master hC hq hw r hτ htζ
  have hharm := N2_2Integrand.ae_isHarmonicDistOn_master hC hq hw r hτ htζ hmean
  have hGG := N2_2Integrand.greenGiven_of hC r hτ htζ hM hcf
  have hGG_sub : GreenGiven P hτ.measurableSpace (fun ω => h ω - M ω) (fun _ => 0)
      (fun ω => points (A ω)) := by
    have h1 := greenGiven_sub_self hτ.measurableSpace hτ_le hC.2.1.2.1.aemeasurable hM hGG
    refine ⟨h1.1, h1.2.1, fun φ => ?_⟩
    filter_upwards [h1.2.2 φ, hA_eq] with ω h1ω hAω
    simpa [τ, hAω] using h1ω
  have hrecA : Recorded P hτ.measurableSpace A :=
    ⟨(hA_meas.mono hτ_le le_rfl).aemeasurable, fun S hS =>
      ⟨A ⁻¹' S, hA_meas hS, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hrecM : Recorded P hτ.measurableSpace (b.gauge.pin ∘ M) :=
    ⟨(hM.mono hτ_le le_rfl).aemeasurable, fun S hS =>
      ⟨M ⁻¹' S, hM hS, ae_of_all _ fun _ => Iff.rfl⟩⟩
  have hHarm_A : ∀ᵐ ω ∂P, HarmonicDist (M ω) (points (A ω)) := by
    filter_upwards [hharm, hA_eq] with ω hhω hAω
    rw [hAω]
    exact hhω
  have hSplit : SplitMean b P hτ.measurableSpace h A M :=
    ⟨hrecA, (hM.mono hτ_le le_rfl).aemeasurable, hrecM, hHarm_A, hGG_sub⟩
  have hLocal : LocalMean b P h A M :=
    localMean_of_splitMean hτ.measurableSpace hτ_le hC.2.1.2.1.aemeasurable
      (hA_meas.mono hτ_le le_rfl) (hM.mono hτ_le le_rfl)
      (ae_of_all _ hA_sub) hSplit
  refine ⟨A, M, hA_meas, hM, hA_sub, hA_eq, hSplit, ?_, hLocal⟩
  intro φ
  have hcm := N4_5T.condExp_master hC hτ htζ hM (fun ψ => by
    filter_upwards [hcf ψ, N2_2Integrand.vcov_eq_greenCov hC htζ ψ ψ] with ω he hv
    exact he.trans (congrArg (charGaussian (M ω ψ)) hv)) φ
  have hstop := N4_5ZN.condExp_stop hC hq hw r hτ htζ φ
  filter_upwards [hcm, hstop] with ω h₁ h₂
  exact fun hd => h₁.symm.trans (h₂ hd)

theorem singleSlit_localExperiment_of_legal_tested {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    (t : ℝ≥0) :
    let b : Background := Background.proper hWin (w.mean k)
    let P : Measure HField := w.field k
    let S : HField → Stage := fun g => N62_4.uniformStageGraph ((k, w), g)
    ∃ (A : HField → Window) (M : HField → HField),
      Measurable A ∧ Measurable M ∧
      (∀ g, points (A g) ⊆ IGBlueprint.H) ∧
      (∀ᵐ g ∂P, points (A g) = IGBlueprint.H \ (IGBlueprint.H ∩ (S g).track t)) ∧
      (∀ φ : HTest, ∀ᵐ ω ∂P, Disjoint (tsupport φ)
        (QuantumZipper.fwdHull (fun s : ℝ => (S ω).W s.toNNReal) (t : ℝ)) →
        M ω φ = ∫ z, N4_5W.stageMean k w (S ω) t z * φ z) ∧
      (∀ᵐ ω ∂P, ∃ B : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath k w.xL w.xR w.ρL w.ρR
        (S ω).W (fun i => (S ω).toDrive.left w i) (fun j => (S ω).toDrive.right w j) B (S ω).life) ∧
      LocalMean b P id A M ∧ LocalExperiment b P id A := by
  intro b P S
  obtain ⟨e, X, h, hstd, ⟨hXm, ⟨F, B, hC⟩, hgood⟩, -, hlaw⟩ := exists_standard_coupling hk hw.1
  haveI : IsProbabilityMeasure e.law := hC.1
  haveI : StandardBorelSpace e.space := hstd
  have hh_m : Measurable h := hC.2.1.2.1
  have hS_m : Measurable S :=
    N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have hmap_h : e.law.map h = P := by
    have h1 := congrArg (Measure.map Prod.snd) hlaw
    rw [Measure.map_map measurable_snd (hXm.prodMk hh_m)] at h1
    simpa only [Function.comp_def, N4_1.coupled_snd' hk hw.1] using h1
  have hXS : ∀ᵐ ω ∂e.law, X ω = S (h ω) := by
    have hspec := N62_4.uniformStageGraph_spec hk hw.1
    rw [← hlaw] at hspec
    exact (ae_of_ae_map (hXm.prodMk hh_m).aemeasurable hspec).mono fun ω hω => hω.symm
  have hlife : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
    have h1 := ae_coupled_life hk hw
    rw [← hlaw] at h1
    exact ae_of_ae_map (hXm.prodMk hh_m).aemeasurable h1
  have htζ : ∀ᵐ ω ∂e.law, (t : ℝ≥0∞) < (X ω).life := by
    filter_upwards [hlife] with ω hω
    rw [hω]; exact ENNReal.coe_lt_top
  let r := N2_2.recordedDrive_of_coupling hC
  let hτ := isStoppingTime_const (driveInfo e.law w X r) t
  obtain ⟨A_Ω, M_Ω, hA_τ, hM_τ, hA_sub_Ω, hA_eq_Ω, -, htest, hLM_Ω⟩ :=
    splitMean_of_const_stop_tested hk hw.1 hC r t htζ
  have hτ_le_read : hτ.measurableSpace ≤ readSigma e.law h :=
    const_stop_driveInfo_le_readSigma r hXm hh_m hS_m hXS t
  -- Factor `M_Ω` through `h` via `N22_1.factor_known`.
  have hM_known : ∀ E : Set HField, MeasurableSet E → Known e.law (readSigma e.law h) (M_Ω ⁻¹' E) :=
    fun E hE => ⟨M_Ω ⁻¹' E, hτ_le_read _ (hM_τ hE), ae_of_all _ fun _ => Iff.rfl⟩
  have hM_amb : Measurable M_Ω := hM_τ.mono (N2_2Integrand.stop_le hτ) le_rfl
  obtain ⟨M, hM_m, hM_ae⟩ := N22_1.factor_known hh_m.aemeasurable hM_amb.aemeasurable hM_known
  -- Construct measurable `A : HField → Window` directly on the Borel set `E_gen` of generated stages.
  have hgood_P : ∀ᵐ g ∂P, (S g).generated ∧ (t : ℝ≥0∞) < (S g).life := by
    rw [← hmap_h]
    refine AeFactor.ae_map_of_ae hh_m ?_
    filter_upwards [hXS, hgood, htζ] with ω hω hgen hlt
    rw [← hω]
    exact ⟨hgen.2, hlt⟩
  let Z : Set HField := toMeasurable P {g | ¬ ((S g).generated ∧ (t : ℝ≥0∞) < (S g).life)}
  have hZ_m : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : P Z = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hgood_P
  let A_set : HField → Set ℂ := fun g => if g ∈ Z then ∅ else IGBlueprint.H ∩ (S g).track t
  have hA_set_open : ∀ g, A_set g ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ A_set g) := by
    intro g
    by_cases hgZ : g ∈ Z
    · simp [A_set, hgZ, QuantumZipper.isOpen_H]
    · have hgd : (S g).generated ∧ (t : ℝ≥0∞) < (S g).life := by
        by_contra hnot; exact hgZ (subset_toMeasurable _ _ hnot)
      refine ⟨by simp [A_set, hgZ]; exact inter_subset_left, ?_⟩
      simp only [A_set, hgZ, if_false]
      have hcpt : IsCompact ((S g).track t) :=
        isCompact_Icc.image_of_continuousOn (N2_5.continuous_eta_of_generated hgd.1).continuousOn
      have heq : QuantumZipper.H \ (IGBlueprint.H ∩ (S g).track t) =
          QuantumZipper.H \ (S g).track t := by ext z; simp [IGBlueprint.H]
      rw [heq]
      exact QuantumZipper.isOpen_H.sdiff hcpt.isClosed
  have hA_set_m : Measurable[_, InteractingSLE.hittingSigma] A_set := by
    refine measurable_generateFrom ?_
    rintro _ ⟨U, hU, hUH, rfl⟩
    have heq : A_set ⁻¹' {T : Set ℂ | (T ∩ U).Nonempty} =
        Zᶜ ∩ ⋃ q : {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)},
          (fun g => (S g).η (q.1 : ℝ).toNNReal) ⁻¹' U := by
      ext g
      simp only [mem_preimage, mem_setOf_eq, mem_inter_iff, mem_compl_iff, mem_iUnion]
      by_cases hgZ : g ∈ Z
      · simp [A_set, hgZ]
      · have hgd : (S g).generated ∧ (t : ℝ≥0∞) < (S g).life := by
          by_contra hnot; exact hgZ (subset_toMeasurable _ _ hnot)
        simp only [A_set, hgZ, if_false, not_false_eq_true, true_and]
        have hinter : (IGBlueprint.H ∩ (S g).track t) ∩ U = (S g).track t ∩ U := by
          ext z; simp only [mem_inter_iff]; exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hUH h.2, h.1⟩, h.2⟩⟩
        rw [hinter, stage_track_inter_nonempty_iff hgd.1 hgd.2 hU]
        exact ⟨fun ⟨q, h1, h2, h3⟩ => ⟨⟨q, h1, h2⟩, h3⟩, fun ⟨⟨q, h1, h2⟩, h3⟩ => ⟨q, h1, h2, h3⟩⟩
    rw [heq]
    exact hZ_m.compl.inter (MeasurableSet.iUnion fun q =>
      ((PathMeasurable.measurable_eta_at (q.1 : ℝ).toNNReal).comp hS_m) hU.measurableSet)
  let A : HField → Window := fun g => ⟨QuantumZipper.H \ A_set g, (hA_set_open g).2⟩
  have hA_m : Measurable A := measurable_window_of_hitting hA_set_m hA_set_open
  have hA_sub : ∀ g, points (A g) ⊆ IGBlueprint.H := fun g => diff_subset
  have hA_eq_P : ∀ᵐ g ∂P, points (A g) = IGBlueprint.H \ (IGBlueprint.H ∩ (S g).track t) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hZ0] with g hgZ
    change QuantumZipper.H \ A_set g = _
    simp [A_set, hgZ, IGBlueprint.H]
  have hA_ae_Ω : A_Ω =ᵐ[e.law] A ∘ h := by
    have hZ_Ω : ∀ᵐ ω ∂e.law, h ω ∉ Z := by
      have := measure_eq_zero_iff_ae_notMem.1 hZ0
      rw [← hmap_h] at this
      exact ae_of_ae_map hh_m.aemeasurable this
    filter_upwards [hA_eq_Ω, hXS, hZ_Ω] with ω h1 h2 h3
    ext z
    change z ∈ points (A_Ω ω) ↔ z ∈ QuantumZipper.H \ A_set (h ω)
    rw [h1, h2]
    simp [A_set, h3, IGBlueprint.H]
  -- Congruence of `LocalMean` on `e.law` from `(A_Ω, M_Ω)` to `(A ∘ h, M ∘ h)`.
  have hLM_comp : LocalMean b e.law h (A ∘ h) (M ∘ h) :=
    localMean_congr (b := b) hA_ae_Ω hM_ae hLM_Ω
  have hHarm_P : ∀ᵐ g ∂P, HarmonicDist (M g) (points (A g)) := by
    rw [← hmap_h]
    exact AeFactor.ae_map_of_ae hh_m hLM_comp.2.2.2.1
  have hLM_P : LocalMean b P id A M := by
    rw [← hmap_h]
    exact localMean_pushforward hh_m hA_m hM_m (ae_of_all _ hA_sub) (by rwa [hmap_h]) hLM_comp
  refine ⟨A, M, hA_m, hM_m, hA_sub, hA_eq_P, ?_, ?_, hLM_P,
    ⟨⟨HField, inferInstance, P⟩, id, M, A, ⟨(measurable_id.prodMk hA_m).aemeasurable, rfl⟩, hLM_P⟩⟩
  · intro φ
    rw [← hmap_h]
    refine AeFactor.ae_map_of_ae hh_m ?_
    filter_upwards [htest φ, hXS, hM_ae] with ω ht hx hm
    rw [Function.comp_apply] at hm
    rw [hx, hm] at ht
    exact ht
  · rw [← hmap_h]
    refine AeFactor.ae_map_of_ae hh_m ?_
    filter_upwards [hC.2.1.1.2.2.2.2, hXS] with ω hp hx
    rw [← hx]
    exact ⟨fun s => B s ω, hp⟩

end IGBlueprint.Lib.N27_4
