import IGBlueprint.Lib.N27_4StdCoupling
import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.S27OrderData
import IGBlueprint.S05
import IGBlueprint.S25FieldsData
import IGBlueprint.Lib.N62_4StageGraph
import IGBlueprint.Lib.N4_1Mk
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.N2_2Clause
import IGBlueprint.Lib.N22_1Factor
import IGBlueprint.Lib.AeFactor
import IGBlueprint.Lib.N4_6LandingDensity
import IGBlueprint.Lib.StrongMarkovPrefix
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N4_5ZF
import IGBlueprint.Lib.PathMeasurable
import IGBlueprint.Lib.N27_4SingleSlitSplit
import IGBlueprint.Lib.N27_4TwoSlitMarkov
import IGBlueprint.Lib.N27_4TwoSlitFiber
import IGBlueprint.Lib.N27_4CutEvent
import IGBlueprint.Lib.N27_4TwoSlit

/-!
# Node 27.4, part 19: concrete construction of the two-slit union `LocalExperiment` and positive cut event

Directly constructs (with zero assumed witnesses) on `P_ref = (refWordL k d).field k`:
* `driveInfo_le_readSigma`: for any `X =ᵐ[P] S ∘ h` (with `S : HField → Stage` measurable),
  every constant-time stopped σ-algebra `(IsStoppingTime.const (driveInfo P w X r) t).measurableSpace`
  is contained in `readSigma P h`.
* `measurable_stage_track_window`: on any measurable carrier of generated stages with `t < life`,
  `a ↦ H \ (H ∩ a.track t)` is a measurable `Window`-valued map (via rational-time hitting).
* `singleSlit_localExperiment_of_legal`: for ANY `0 < k`, legal `w`, and deterministic capacity
  time `t : ℝ≥0`, constructs measurable `A : HField → Window` and `M : HField → HField` on
  `(HField, w.field k)` satisfying `LocalMean (Background.proper hWin (w.mean k)) (w.field k) id A M`
  (directly from `N4_1.coupled_spec`, `N61_1.life_eq_top_of_legal`, `splitMean_of_const_stop`,
  `N22_1.factor_known`, `AeFactor.ae_map_of_ae`, and `localMean_pushforward`).
* `twoSlit_union_localMean`: combines `singleSlit_localExperiment_of_legal` for `refWordL k d` (at `t₁`)
  and `refWordR k d` (at `t₂`, shifted by `+d`) to construct
  the concrete two-slit union window `A_u(h) = leaveOpen hWin ![A₁ h, A₂ h]` and its conditional mean
  `M_u` satisfying `LocalMean (Background.proper hWin ((refWordL k d).mean k)) P_ref id A_u M_u`!
* `exists_pos_prob_capacity_cut`: proves there exists a deterministic pair of positive rational
  capacity times `(t₁, t₂) : ℚ × ℚ` (`0 < t₁`, `0 < t₂`) such that the two-slit tip-separation
  event has strictly positive probability under `P_ref`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

/-! ### `driveInfo` factors into `readSigma P h` when `X =ᵐ[P] S ∘ h` -/

theorem killedDrivingSigma_le_comap_stage {Ω : Type} [mΩ : MeasurableSpace Ω]
    {w : Word} {X : Ω → Stage} (hX : Measurable X) (s : ℝ≥0) :
    InteractingSLE.killedDrivingSigma
      (fun t ω => (X ω).W t)
      (fun i t ω => (X ω).toDrive.left w i t)
      (fun i t ω => (X ω).toDrive.right w i t)
      (fun ω => (X ω).life) s ≤ MeasurableSpace.comap X inferInstance := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro E ⟨r, -, A, hA, rfl⟩
  have hD : Measurable fun d : Drive =>
      (d.W, d.V, d.life, decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i))) :=
    comap_measurable _
  have htoD : Measurable fun a : Stage => a.toDrive :=
    measurable_fst.comp PathMeasurable.measurable_obs
  have hlife : Measurable (fun a : Stage => a.life) := PathMeasurable.measurable_life
  have hW : Measurable (fun a : Stage => a.W r) :=
    (measurable_pi_apply r).comp ((measurable_fst.comp hD).comp htoD)
  have hVL : Measurable (fun a : Stage => fun i : Fin w.left.length => a.toDrive.left w i r) := by
    rw [measurable_pi_iff]
    intro i
    exact (measurable_pi_apply r).comp ((measurable_pi_apply (i : ℕ)).comp
      ((measurable_pi_apply Side.left).comp ((measurable_fst.comp (measurable_snd.comp hD)).comp htoD)))
  have hVR : Measurable (fun a : Stage => fun i : Fin w.right.length => a.toDrive.right w i r) := by
    rw [measurable_pi_iff]
    intro i
    exact (measurable_pi_apply r).comp ((measurable_pi_apply (i : ℕ)).comp
      ((measurable_pi_apply Side.right).comp ((measurable_fst.comp (measurable_snd.comp hD)).comp htoD)))
  let D : Set Stage := {a | (r : ℝ≥0∞) < a.life ∧ (a.W r, fun i => a.toDrive.left w i r,
    fun i => a.toDrive.right w i r) ∈ A}
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const hlife).inter
      ((hW.prodMk (hVL.prodMk hVR)) hA)
  exact ⟨D, hD, rfl⟩

theorem comap_stage_le_readSigma {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Stage} {h : Ω → HField} {S : HField → Stage}
    (hX : Measurable X) (hh : Measurable h) (hS : Measurable S)
    (hXS : ∀ᵐ ω ∂P, X ω = S (h ω)) :
    MeasurableSpace.comap X inferInstance ≤ readSigma P h := by
  rintro E ⟨D, hD, rfl⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨hX hD, ?_⟩
  refine ⟨h ⁻¹' (S ⁻¹' D), ⟨S ⁻¹' D, hS hD, rfl⟩, ?_⟩
  filter_upwards [hXS] with ω hω
  simp only [mem_preimage, hω]

theorem nullSigma_le_readSigma {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → HField} :
    InteractingSLE.nullSigma P ≤ readSigma P h := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro E ⟨hEm, hE0⟩
  refine MeasurableSpace.measurableSet_generateFrom ⟨hEm, ?_⟩
  refine ⟨∅, ⟨∅, MeasurableSet.empty, rfl⟩, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with ω hω
  simp [hω]

theorem const_stop_driveInfo_le_readSigma {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {w : Word} {X : Ω → Stage} {h : Ω → HField} {S : HField → Stage}
    (r : RecordedDrive w X) (hX : Measurable X) (hh : Measurable h) (hS : Measurable S)
    (hXS : ∀ᵐ ω ∂P, X ω = S (h ω)) (t : ℝ≥0) :
    (isStoppingTime_const (driveInfo P w X r) t).measurableSpace ≤ readSigma P h := by
  rw [IsStoppingTime.measurableSpace_const]
  have hle_sup : ∀ s : ℝ≥0,
      (InteractingSLE.killedDrivingFiltration r ⊔
        Filtration.const ℝ≥0 (InteractingSLE.nullSigma P)
          (MeasurableSpace.generateFrom_le fun _ hs => hs.1)) s ≤ readSigma P h := fun s =>
    sup_le ((killedDrivingSigma_le_comap_stage hX s).trans (comap_stage_le_readSigma hX hh hS hXS))
      nullSigma_le_readSigma
  -- `rightCont` at `t` is `⨅ s > t, ... ≤ ... (t + 1) ≤ readSigma P h`.
  change InteractingSLE.usualAugmentation (InteractingSLE.killedDrivingFiltration r) P t ≤ _
  unfold InteractingSLE.usualAugmentation
  rw [Filtration.rightCont_eq]
  refine (iInf₂_le (t + 1) (lt_add_one t)).trans ?_
  exact hle_sup (t + 1)

/-! ### Measurable `Window`-valued track complement on `Stage` -/

theorem stage_track_inter_nonempty_iff {a : Stage} {t : ℝ≥0}
    (hg : a.generated) (ht : (t : ℝ≥0∞) < a.life) {U : Set ℂ} (hU : IsOpen U) :
    (a.track t ∩ U).Nonempty ↔
      ∃ q : ℚ, 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ) ∧ a.η (q : ℝ).toNNReal ∈ U := by
  constructor
  · rintro ⟨z, ⟨s, hs, rfl⟩, hzU⟩
    have hcont : Continuous (fun r : ℝ => a.η r.toNNReal) :=
      (N2_5.continuous_eta_of_generated hg).comp continuous_real_toNNReal
    have hop : IsOpen ((fun r : ℝ => a.η r.toNNReal) ⁻¹' U) := hU.preimage hcont
    have hs_mem : (s : ℝ) ∈ (fun r : ℝ => a.η r.toNNReal) ⁻¹' U := by
      simpa [Real.toNNReal_coe] using hzU
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (t : ℝ) from t.coe_nonneg) with ht0 | htpos
    · have hst : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 hs.2
      have hs0 : (s : ℝ) = 0 := le_antisymm (hst.trans ht0.ge) s.coe_nonneg
      have h0 : a.η (s : ℝ).toNNReal ∈ U := hs_mem
      refine ⟨0, by simp, by simp, ?_⟩
      rw [hs0] at h0
      simpa using h0
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hop (s : ℝ) hs_mem
      -- Pick a rational `q ∈ Icc 0 t` within `ε` of `s`.
      have hlo : max (0 : ℝ) ((s : ℝ) - ε) < min (t : ℝ) ((s : ℝ) + ε) := by
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨htpos, by linarith [hs.2]⟩, ⟨by linarith [s.coe_nonneg], by linarith⟩⟩
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
      have hq_ge : 0 ≤ (q : ℝ) := (le_max_left _ _).trans hq1.le
      have hq_le : (q : ℝ) ≤ (t : ℝ) := hq2.le.trans (min_le_left _ _)
      have hq_dist : dist (q : ℝ) (s : ℝ) < ε := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right _ _).trans_lt hq1],
          by linarith [hq2.trans_le (min_le_right _ _)]⟩
      exact ⟨q, hq_ge, hq_le, hball hq_dist⟩
  · rintro ⟨q, hq0, hqt, hmem⟩
    have hq_le : (q : ℝ).toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hqt
    exact ⟨a.η (q : ℝ).toNNReal, ⟨(q : ℝ).toNNReal, ⟨bot_le, hq_le⟩, rfl⟩, hmem⟩

/-- Concrete single-slit `LocalExperiment` on `(HField, w.field k)` for ANY legal word `w`
and ANY deterministic capacity time `t : ℝ≥0`. -/
theorem singleSlit_localExperiment_of_legal {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal)
    (t : ℝ≥0) :
    let b : Background := Background.proper hWin (w.mean k)
    let P : Measure HField := w.field k
    let S : HField → Stage := fun g => N62_4.uniformStageGraph ((k, w), g)
    ∃ (A : HField → Window) (M : HField → HField),
      Measurable A ∧ Measurable M ∧
      (∀ g, points (A g) ⊆ IGBlueprint.H) ∧
      (∀ᵐ g ∂P, points (A g) = IGBlueprint.H \ (IGBlueprint.H ∩ (S g).track t)) ∧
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
  obtain ⟨A_Ω, M_Ω, hA_τ, hM_τ, hA_sub_Ω, hA_eq_Ω, -, hLM_Ω⟩ :=
    splitMean_of_const_stop hk hw.1 hC r t htζ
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
  exact ⟨A, M, hA_m, hM_m, hA_sub, hA_eq_P, hLM_P,
    ⟨⟨HField, inferInstance, P⟩, id, M, A, ⟨(measurable_id.prodMk hA_m).aemeasurable, rfl⟩, hLM_P⟩⟩

/-! ### The clock reading of a stage with infinite lifetime -/

theorem run_cl_eq_pt_eta {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (s : ℝ≥0) :
    a.path.run (StrongMarkov.cl a s) = pt (a.η s) := by
  exact N4_6ClockAlive.run_cl_eq hg
    (StrongMarkov.clock_raw_pos (PathMeasurable.good_of_generated hg) hl hg.1.1) s

end IGBlueprint.Lib.N27_4
