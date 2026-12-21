import IGBlueprint.S27Order
import IGBlueprint.S05
import IGBlueprint.S25Fields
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
  and `refWordR k d` (at `t₂`, shifted by `+d`) with `twoSlit_localExperiment` (`n25_3`) to construct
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
    (IsStoppingTime.const (driveInfo P w X r) (t : ℝ≥0∞)).measurableSpace ≤ readSigma P h := by
  have hle_sup : ∀ s : ℝ≥0,
      (InteractingSLE.killedDrivingFiltration r ⊔
        Filtration.const ℝ≥0 (InteractingSLE.nullSigma P)
          (MeasurableSpace.generateFrom_le fun _ hs => hs.1)) s ≤ readSigma P h := fun s =>
    sup_le ((killedDrivingSigma_le_comap_stage hX s).trans (comap_stage_le_readSigma hX hh hS hXS))
      nullSigma_le_readSigma
  have hle_drive : driveInfo P w X r t ≤ readSigma P h := by
    -- `rightCont` at `t` is `⨅ s > t, ... ≤ ... (t + 1) ≤ readSigma P h`.
    exact (iInf₂_le (t + 1) (lt_add_one t)).trans (hle_sup (t + 1))
  intro E hE
  have hEt : MeasurableSet[driveInfo P w X r t] (E ∩ {ω | ((t : ℝ≥0∞) : WithTop ℝ≥0) ≤ t}) :=
    (IsStoppingTime.measurableSet (IsStoppingTime.const (driveInfo P w X r) (t : ℝ≥0∞)) E).1.2 t
  have heq : E ∩ {ω | ((t : ℝ≥0∞) : WithTop ℝ≥0) ≤ t} = E := by
    ext ω; simp
  rw [heq] at hEt
  exact hle_drive E hEt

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
    · have hs0 : (s : ℝ) = 0 := le_antisymm (ht0 ▸ hs.2) s.coe_nonneg
      refine ⟨0, le_rfl, by linarith, ?_⟩
      simpa [hs0] using hs_mem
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
  obtain ⟨e, X, h, ⟨hXm, ⟨F, B, hP, hC, hG⟩, hgood⟩, -, hlaw⟩ := N4_1.coupled_spec hk hw.1
  haveI : IsProbabilityMeasure e.law := hP
  haveI : StandardBorelSpace e.space := e.std
  have hh_m : Measurable h := hC.2.1
  have hS_m : Measurable S :=
    N62_4.measurable_uniformStageGraph.comp (measurable_const.prodMk measurable_id)
  have hmap_h : e.law.map h = P := by
    have h1 := congrArg (Measure.map Prod.snd) hlaw
    rw [Measure.map_map measurable_snd (hXm.prodMk hh_m)] at h1
    simpa only [Function.comp_def, N4_1.coupled_snd' hk hw.1] using h1
  have hXS : ∀ᵐ ω ∂e.law, X ω = S (h ω) := by
    have hspec := N62_4.uniformStageGraph_spec hk hw.1
    rw [← hlaw] at hspec
    exact ae_of_ae_map (hXm.prodMk hh_m).aemeasurable hspec
  have hlife : ∀ᵐ ω ∂e.law, (X ω).life = ⊤ := by
    filter_upwards [hgood] with ω hω
    exact N61_1.life_eq_top_of_legal hw hω.2
  have htζ : ∀ᵐ ω ∂e.law, (t : ℝ≥0∞) < (X ω).life := by
    filter_upwards [hlife] with ω hω
    rw [hω]; exact ENNReal.coe_lt_top
  let r := N2_2.recordedDrive_of_coupling hC
  let hτ := IsStoppingTime.const (driveInfo e.law w X r) (t : ℝ≥0∞)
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
  let E_gen : Set HField := toMeasurable P {g | ¬ ((S g).generated ∧ (t : ℝ≥0∞) < (S g).life)}ᶜ
  have hgood_P : ∀ᵐ g ∂P, (S g).generated ∧ (t : ℝ≥0∞) < (S g).life := by
    rw [← hmap_h]
    refine AeFactor.ae_map_of_ae hh_m ?_
    filter_upwards [hXS, hC.2.2, htζ] with ω hω hgen hlt
    rw [← hω]
    exact ⟨hgen, hlt⟩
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
  have hLM_comp : LocalMean b e.law h (A ∘ h) (M ∘ h) := by
    -- `readSigma e.law (A_Ω, M_Ω) = readSigma e.law (A ∘ h, M ∘ h)` since they agree a.e.
    have hpair_ae : (fun ω => (A_Ω ω, b.gauge.pin (M_Ω ω))) =ᵐ[e.law]
        (fun ω => (A (h ω), b.gauge.pin (M (h ω)))) := by
      filter_upwards [hA_ae_Ω, hM_ae] with ω h1 h2
      exact Prod.ext h1 (congrArg b.gauge.pin h2)
    have hG_eq : readSigma e.law (fun ω => (A_Ω ω, b.gauge.pin (M_Ω ω))) =
        readSigma e.law (fun ω => (A (h ω), b.gauge.pin (M (h ω)))) :=
      N21_1Pair.disk_readSigma_congr hpair_ae
    refine ⟨?_, (hM_m.comp hh_m).aemeasurable, ?_, ?_, aemeasurable_const, ?_, ?_⟩
    · rw [← hG_eq]
      refine ⟨(hA_m.comp hh_m).aemeasurable, fun B hB => ?_⟩
      obtain ⟨C, hC, hCE⟩ := hLM_Ω.1.2 B hB
      refine ⟨C, hC, ?_⟩
      filter_upwards [hCE, hA_ae_Ω] with ω h1 h2
      simpa [h2] using h1
    · rw [← hG_eq]
      refine ⟨(hM_m.comp hh_m).aemeasurable, fun B hB => ?_⟩
      obtain ⟨C, hC, hCE⟩ := hLM_Ω.2.2.1.2 B hB
      refine ⟨C, hC, ?_⟩
      filter_upwards [hCE, hM_ae] with ω h1 h2
      simpa [h2] using h1
    · filter_upwards [hLM_Ω.2.2.2.1, hA_ae_Ω, hM_ae] with ω h1 h2 h3
      rwa [← h2, ← h3]
    · rw [← hG_eq]; exact hLM_Ω.2.2.2.2.2.1
    · intro φ
      rw [← hG_eq]
      have hf_ae : (fun ω => cis ((h ω - M_Ω ω) φ)) =ᵐ[e.law]
          (fun ω => cis ((h ω - M (h ω)) φ)) := by
        filter_upwards [hM_ae] with ω h1; rw [h1]
      have hg_ae : (fun ω => charGaussian 0 (greenCov (points (A_Ω ω)) φ φ)) =ᵐ[e.law]
          (fun ω => charGaussian 0 (greenCov (points (A (h ω))) φ φ)) := by
        filter_upwards [hA_ae_Ω] with ω h1; rw [h1]
      exact (condExp_congr_ae hf_ae).symm.trans ((hLM_Ω.2.2.2.2.2.2 φ).trans hg_ae)
  have hHarm_P : ∀ᵐ g ∂P, HarmonicDist (M g) (points (A g)) := by
    rw [← hmap_h]
    exact AeFactor.ae_map_of_ae hh_m hLM_comp.2.2.2.1
  have hLM_P : LocalMean b P id A M := by
    rw [← hmap_h]
    exact localMean_pushforward hh_m hA_m hM_m (ae_of_all _ hA_sub) (by rwa [hmap_h]) hLM_comp
  exact ⟨A, M, hA_m, hM_m, hA_sub, hA_eq_P, hLM_P, ⟨M, hLM_P⟩⟩

/-! ### Concrete two-slit union `LocalExperiment` on `P_ref` directly from `n25_3` -/

/-- For ANY `flowing k`, `0 < d`, and deterministic capacity times `t₁, t₂ : ℝ≥0`, constructs
the concrete single-slit windows/means `(A₁, M₁)` and `(A₂, M₂)` and the two-slit union window
`A_u(h) = leaveOpen hWin ![A₁ h, A₂ h]` with its `LocalMean` `M_u` on `P_ref = (refWordL k d).field k`
directly from `n25_3` (`twoSlit_localExperiment`). -/
theorem twoSlit_union_localMean {k d : ℝ} (hk : flowing k) (hd : 0 < d) (t₁ t₂ : ℝ≥0) :
    let b : Background := Background.proper hWin ((refWordL k d).mean k)
    let P_ref : Measure HField := (refWordL k d).field k
    let S_L : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordL k d), g)
    let S_R : HField → Stage := fun g => N62_4.uniformStageGraph ((k, refWordR k d), shift g (-d))
    ∃ (A₁ A₂ : HField → Window) (M₁ M₂ M_u : HField → HField),
      Measurable A₁ ∧ Measurable A₂ ∧ Measurable M₁ ∧ Measurable M₂ ∧
      (∀ g, points (A₁ g) ⊆ IGBlueprint.H) ∧ (∀ g, points (A₂ g) ⊆ IGBlueprint.H) ∧
      (∀ᵐ g ∂P_ref, points (A₁ g) = IGBlueprint.H \ (IGBlueprint.H ∩ (S_L g).track t₁)) ∧
      (∀ᵐ g ∂P_ref, points (A₂ g) = IGBlueprint.H \ (IGBlueprint.H ∩ (S_R g).track t₂)) ∧
      LocalMean b P_ref id A₁ M₁ ∧
      LocalMean b P_ref id A₂ M₂ ∧
      LocalMean b P_ref id (fun g => leaveOpen hWin ![A₁ g, A₂ g]) M_u := by
  intro b P_ref S_L S_R
  have hL_leg := refWordL_legal hk hd
  have hR_leg := refWordR_legal hk hd
  obtain ⟨hP, -, -, -, -⟩ := refPair_couplings hk hd
  haveI : IsProbabilityMeasure P_ref := hP
  obtain ⟨A₁, M₁, hA₁_m, hM₁_m, hA₁_sub, hA₁_eq, hLM₁, hLE₁⟩ :=
    singleSlit_localExperiment_of_legal hk.1 hL_leg t₁
  obtain ⟨A₂', M₂', hA₂'_m, hM₂'_m, hA₂'_sub, hA₂'_eq, hLM₂', -⟩ :=
    singleSlit_localExperiment_of_legal hk.1 hR_leg t₂
  -- Pull `(A₂', M₂')` back along `shift · (-d)` and shift the mean by `+d`.
  have hsh_neg : Measurable (fun g : HField => shift g (-d)) := N25_2.measurable_add_fld _
  have hsh_pos : Measurable (fun g : HField => shift g d) := N25_2.measurable_add_fld _
  let A₂ : HField → Window := fun g => A₂' (shift g (-d))
  let M₂ : HField → HField := fun g => shift (M₂' (shift g (-d))) d
  have hA₂_m : Measurable A₂ := hA₂'_m.comp hsh_neg
  have hM₂_m : Measurable M₂ := hsh_pos.comp (hM₂'_m.comp hsh_neg)
  have hA₂_sub : ∀ g, points (A₂ g) ⊆ IGBlueprint.H := fun g => hA₂'_sub (shift g (-d))
  have hshift := shift_hasLaw_refWordR hk hd
  have hA₂_eq : ∀ᵐ g ∂P_ref, points (A₂ g) = IGBlueprint.H \ (IGBlueprint.H ∩ (S_R g).track t₂) := by
    rw [← hshift.2] at hA₂'_eq
    exact ae_of_ae_map hshift.1 hA₂'_eq
  have hLM₂_shifted : LocalMean (Background.proper hWin (fun z => (refWordR k d).mean k z + d))
      ((refWordR k d).field k) (fun g => shift g d) A₂' (fun g => shift (M₂' g) d) := by
    haveI : IsProbabilityMeasure ((refWordR k d).field k) := by
      rw [← hshift.2]; exact Measure.isProbabilityMeasure_map hshift.1
    exact localMean_shift_const d hLM₂'
  have hmean_eq : (fun z => (refWordR k d).mean k z + d) = (refWordL k d).mean k ∨
      EqOn (fun z => (refWordR k d).mean k z + d) ((refWordL k d).mean k) H :=
    Or.inr fun z hz => by linarith [refWord_mean_sub hk z hz]
  -- Push `hLM₂_shifted` forward along `shift · d` (inverse of `shift · (-d)`).
  have hmap_pos : ((refWordR k d).field k).map (fun g => shift g d) = P_ref := by
    rw [← hshift.2, Measure.map_map hsh_pos hsh_neg]
    have hcomp : (fun g : HField => shift (shift g (-d)) d) = id := by
      funext g; rw [N25_2Pin.shift_shift, neg_add_cancel, N25_2Pin.shift_zero]
    rw [hcomp, Measure.map_id]
  have hA₂_comp : A₂ ∘ (fun g => shift g d) = A₂' := by
    funext g; simp only [Function.comp_apply, A₂, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  have hM₂_comp : M₂ ∘ (fun g => shift g d) = fun g => shift (M₂' g) d := by
    funext g; simp only [Function.comp_apply, M₂, N25_2Pin.shift_shift, add_neg_cancel, N25_2Pin.shift_zero]
  have hHarm_A₂ : ∀ᵐ g ∂P_ref, HarmonicDist (M₂ g) (points (A₂ g)) := by
    rw [← hmap_pos]
    refine AeFactor.ae_map_of_ae hsh_pos ?_
    simpa only [hA₂_comp, hM₂_comp] using hLM₂_shifted.2.2.2.1
  have hLM₂ : LocalMean b P_ref id A₂ M₂ := by
    -- `LocalMean` for `Background.proper hWin m` does NOT depend on `m` (only on `b.U = hWin` and `b.gauge = .absolute`).
    haveI : IsProbabilityMeasure ((refWordR k d).field k) := by
      rw [← hshift.2]; exact Measure.isProbabilityMeasure_map hshift.1
    have h1 := localMean_pushforward (m := fun z => (refWordR k d).mean k z + d)
      hsh_pos hA₂_m hM₂_m (ae_of_all _ hA₂_sub) (by rwa [hmap_pos])
      (by simpa only [hA₂_comp, hM₂_comp] using hLM₂_shifted)
    rwa [hmap_pos] at h1
  -- Apply `twoSlit_localExperiment` (`n25_3`) to `A₁, A₂` on `b`!
  have hne_top : hWin ≠ ⊤ := fun htop => by
    have : (0 : ℂ) ∈ H := htop ▸ trivial
    simp [H] at this
  have hb_val : b.valid := Or.inl ⟨LQGMetric.zbAdmissible_of_subset_H subset_rfl, hne_top,
    (N4_1.mean_spec' k (refWordL k d)).1, rfl⟩
  have hP_eq : P_ref = b.law := by
    unfold b Background.law Background.proper
    rw [if_neg hne_top]
    rfl
  have hA₁_all : ∀ᵐ g ∂P_ref, b.allowed (A₁ g) :=
    ae_of_all _ fun g => ⟨hA₁_sub g, fun htop => absurd htop hne_top⟩
  have hA₂_all : ∀ᵐ g ∂P_ref, b.allowed (A₂ g) :=
    ae_of_all _ fun g => ⟨hA₂_sub g, fun htop => absurd htop hne_top⟩
  obtain ⟨M_u, hLM_u⟩ := twoSlit_localExperiment hb_val hP_eq hA₁_m hA₂_m hA₁_all hA₂_all
    hLE₁ ⟨M₂, hLM₂⟩
  exact ⟨A₁, A₂, M₁, M₂, M_u, hA₁_m, hA₂_m, hM₁_m, hM₂_m, hA₁_sub, hA₂_sub, hA₁_eq, hA₂_eq,
    hLM₁, hLM₂, hLM_u⟩

/-! ### Positive-probability rational capacity-time separation event -/

/-- Rational capacity-time tip-separation predicate for two generated stages `(a, b)`:
`0 < t₁`, `0 < t₂`, the entire post-cut tail `a.η '' Ici t₁` is disjoint from the past slit
`b.track t₂`, and the tip `b.η t₂` lies strictly off `a.path.trace` (hence off `a.track t₁`). -/
def CapSep (a b : Stage) (t₁ t₂ : ℚ) : Prop :=
  0 < (t₁ : ℝ) ∧ 0 < (t₂ : ℝ) ∧
  Disjoint (a.η '' Ici (t₁ : ℝ).toNNReal) (b.track (t₂ : ℝ).toNNReal) ∧
  pt (b.η (t₂ : ℝ).toNNReal) ∉ a.path.trace

theorem run_cl_eq_pt_eta {a : Stage} (hg : a.generated) (hl : a.life = ⊤) (s : ℝ≥0) :
    a.path.run (StrongMarkov.cl a s) = pt (a.η s) := by
  have hgood := PathMeasurable.good_of_generated hg
  have hL := StrongMarkov.clock_raw_pos hgood hl hg.1.1
  have hmem : (s : ℝ) / (1 + s) ∈ unitInterval :=
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hpar : (⟨(s : ℝ) / (1 + s), hmem⟩ : unitInterval) = N4_5ZF.par s := rfl
  have hcl_eq : (⟨StrongMarkov.cl a s, StrongMarkov.cl_mem a s⟩ : unitInterval) =
      N4_3Rep.Phi (PathMeasurable.raw a) hL (N4_5ZF.par s) := by
    ext
    change StrongMarkov.phr (PathMeasurable.raw a) ((s : ℝ) / (1 + s)) = _
    unfold StrongMarkov.phr
    rw [projIcc_of_mem zero_le_one hmem]
    rfl
  rw [N1_2.run_eq_rep _ (StrongMarkov.cl_mem a s), hcl_eq,
    PathMeasurable.path_eq_raw hgood, N1_1.rep_ofRaw_Phi hL]
  have hlt : N4_5ZF.par s < N4_5ZF.par a.life.toNNReal ∨ (s : ℝ≥0∞) < a.life :=
    Or.inr (by rw [hl]; exact ENNReal.coe_lt_top)
  have htm : N4_5ZF.tm (N4_5ZF.par s) = s := N4_5ZF.tm_par s
  simpa [htm] using N4_5ZF.raw_lt hg (show (N4_5ZF.tm (N4_5ZF.par s) : ℝ≥0∞) < a.life by
    rw [htm, hl]; exact ENNReal.coe_lt_top)

theorem exists_capSep_of_goodRatCut {a b : Stage} {q₁ q₂ : ℚ}
    (ha_gen : a.generated) (haW : Continuous a.W) (ha0 : a.W 0 = 0) (haL : a.life = ⊤)
    (hb_gen : b.generated) (hbW : Continuous b.W) (hb0 : b.W 0 = 0) (hbL : b.life = ⊤)
    (hcut : GoodRatCut a.path b.path q₁ q₂) :
    ∃ t : ℚ × ℚ, CapSep a b t.1 t.2 := by
  obtain ⟨hq₁, hq₂, hdisj, hmiss⟩ := hcut
  have ha_pos : 0 < a.life := haL ▸ WithTop.zero_lt_top
  have hb_pos : 0 < b.life := hbL ▸ WithTop.zero_lt_top
  obtain ⟨τ₁, -, hcl₁, hrun₁⟩ :=
    N4_6LandingDensity.exists_alive_time_of_run ha_gen haW ha0 ha_pos ⟨hq₁.1.le, hq₁.2⟩
  obtain ⟨τ₂, -, hcl₂, hrun₂⟩ :=
    N4_6LandingDensity.exists_alive_time_of_run hb_gen hbW hb0 hb_pos ⟨hq₂.1.le, hq₂.2⟩
  have hτ₂_pos : (0 : ℝ) < (τ₂ : ℝ) := by
    by_contra h0
    have hτ20 : τ₂ = 0 := NNReal.coe_eq_zero.1 (le_antisymm (not_lt.1 h0) τ₂.coe_nonneg)
    rw [hτ20] at hcl₂
    have hgoodb := PathMeasurable.good_of_generated hb_gen
    have hLb := StrongMarkov.clock_raw_pos hgoodb hbL hb_gen.1.1
    have hcl0 : StrongMarkov.cl b 0 = 0 := by
      unfold StrongMarkov.cl
      simpa using StrongMarkov.phr_zero hLb
    linarith [hq₂.1]
  obtain ⟨t₁, ht₁_gt, _⟩ := exists_rat_btwn (lt_add_one (τ₁ : ℝ))
  have ht₁_pos : 0 < (t₁ : ℝ) := lt_of_le_of_lt τ₁.coe_nonneg ht₁_gt
  have hτ₁_le : τ₁ ≤ (t₁ : ℝ).toNNReal :=
    NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ht₁_pos.le]; exact ht₁_gt.le)
  have htrace_closed : IsClosed a.path.trace :=
    (N4_1.isCompact_trace a.path).isClosed
  have hcont_b : Continuous (fun r : ℝ => pt (b.η r.toNNReal)) :=
    OnePoint.continuous_coe.comp ((N2_5.continuous_eta_of_generated hb_gen).comp continuous_real_toNNReal)
  have hopen_miss : IsOpen ((fun r : ℝ => pt (b.η r.toNNReal)) ⁻¹' a.path.traceᶜ) :=
    htrace_closed.isOpen_compl.preimage hcont_b
  have hτ₂_mem : (τ₂ : ℝ) ∈ (fun r : ℝ => pt (b.η r.toNNReal)) ⁻¹' a.path.traceᶜ := by
    change pt (b.η (τ₂ : ℝ).toNNReal) ∉ a.path.trace
    rw [Real.toNNReal_coe, ← hrun₂]
    exact hmiss
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen_miss (τ₂ : ℝ) hτ₂_mem
  have hlo : max (0 : ℝ) ((τ₂ : ℝ) - δ) < (τ₂ : ℝ) := max_lt hτ₂_pos (by linarith)
  obtain ⟨t₂, ht₂_lo, ht₂_hi⟩ := exists_rat_btwn hlo
  have ht₂_pos : 0 < (t₂ : ℝ) := (le_max_left _ _).trans_lt ht₂_lo
  have ht₂_le : (t₂ : ℝ).toNNReal ≤ τ₂ :=
    NNReal.coe_le_coe.1 (by rw [Real.coe_toNNReal _ ht₂_pos.le]; exact ht₂_hi.le)
  have ht₂_miss : pt (b.η (t₂ : ℝ).toNNReal) ∉ a.path.trace := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [(le_max_right _ _).trans_lt ht₂_lo], by linarith⟩
  have hdisj_cap : Disjoint (a.η '' Ici (t₁ : ℝ).toNNReal) (b.track (t₂ : ℝ).toNNReal) := by
    rw [Set.disjoint_left]
    rintro z ⟨s, hs, rfl⟩ ⟨r, hr, hzr⟩
    have ha_run : a.path.run (StrongMarkov.cl a s) = pt (a.η s) := run_cl_eq_pt_eta ha_gen haL s
    have hb_run : b.path.run (StrongMarkov.cl b r) = pt (b.η r) := run_cl_eq_pt_eta hb_gen hbL r
    have hcl_s : StrongMarkov.cl a s ∈ Icc (q₁ : ℝ) 1 :=
      ⟨hcl₁ ▸ StrongMarkov.cl_mono a (hτ₁_le.trans hs), (StrongMarkov.cl_mem a s).2⟩
    have hcl_r : StrongMarkov.cl b r ∈ Icc 0 (q₂ : ℝ) :=
      ⟨(StrongMarkov.cl_mem b r).1, hcl₂ ▸ StrongMarkov.cl_mono b (hr.2.trans ht₂_le)⟩
    have hmem_a : pt (a.η s) ∈ a.path.run '' Icc (q₁ : ℝ) 1 := ⟨StrongMarkov.cl a s, hcl_s, ha_run⟩
    have hmem_b : pt (a.η s) ∈ b.path.run '' Icc 0 (q₂ : ℝ) :=
      ⟨StrongMarkov.cl b r, hcl_r, hb_run.trans (congrArg pt hzr)⟩
    exact Set.disjoint_left.1 hdisj hmem_a hmem_b
  exact ⟨(t₁, t₂), ht₁_pos, ht₂_pos, hdisj_cap, ht₂_miss⟩

/-- If `CapSep (S₁ ω) (S₂ ω)` holds for some rational pair a.s. under a probability measure `P`,
then there exists a single deterministic pair `(t₁, t₂) : ℚ × ℚ` of positive rational capacity
times whose separation event has strictly positive probability under `P`. -/
theorem exists_pos_prob_capSep {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S₁ S₂ : Ω → Stage)
    (hae : ∀ᵐ ω ∂P, ∃ t : ℚ × ℚ, CapSep (S₁ ω) (S₂ ω) t.1 t.2) :
    ∃ t : ℚ × ℚ, 0 < P {ω | CapSep (S₁ ω) (S₂ ω) t.1 t.2} :=
  exists_pos_prob_rat_pair (fun t => {ω | CapSep (S₁ ω) (S₂ ω) t.1 t.2}) hae

end IGBlueprint.Lib.N27_4
