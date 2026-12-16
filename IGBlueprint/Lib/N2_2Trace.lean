import IGBlueprint.Lib.N2_2Harm
import InteractingSLE.Spec.Supplement.LPTrace
import InteractingSLE.Spec.Sec7.Lemma72CLocal
import InteractingSLE.WangWu.ReverseContactLocal

/-!
# Node 2.2, item 5: the trace at a driving stop is a local set

For a stop `τ < ζ` of the driving filtration, with `G` the stopped σ-algebra and `K = ℍ ∩ η[0, τ]`:

* the trace hits an open `U ⊆ ℍ` iff some rational time `s < τ` has `η(s) ∈ U` (`hit_iff`), and `η(s)` is the
  measurable evaluation `LP.traceAt s` of the driver frozen at `s` (`LP.traceAt_eq_of_isGeneratingTrace`), known at
  time `s`; so the trace has a version `A` that is measurable from `G` to the hitting σ-algebra
  (`exists_trace_version`);
* given `G` the field minus the master field is a zero-boundary GFF in `ℍ \ K` (`isCondZBGFF_master`);
* with Leo's `isLocalSet_of_isCondZeroBoundaryGFF` this gives `HLocal P G h K` (`hLocal_trace`).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito LQGMetric

theorem measurable_pi_of {Ω' : Type*} (m : MeasurableSpace Ω') {g : Ω' → ℝ≥0 → ℝ}
    (hg : ∀ u, Measurable[m] fun ω => g ω u) : Measurable[m] g := by
  letI := m
  exact measurable_pi_iff.2 hg

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- An event known at a fixed time, intersected with "before the stop", is known at the stop. -/
theorem measurableSet_lt_inter {𝓓 : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓓 τ)
    {t : ℝ≥0} {E : Set Ω} (hE : MeasurableSet[𝓓 t] E) :
    MeasurableSet[hτ.measurableSpace] ({ω | (t : WithTop ℝ≥0) < τ ω} ∩ E) := by
  have hlt : MeasurableSet[𝓓 t] {ω | (t : WithTop ℝ≥0) < τ ω} := by
    have h1 := (hτ t).compl
    simp only [compl_setOf, not_le] at h1
    exact h1
  have hE' := hlt.inter hE
  rw [IsStoppingTime.measurableSet]
  refine ⟨(le_iSup (fun i => 𝓓 i) t) _ hE', fun i => ?_⟩
  by_cases hti : t ≤ i
  · exact (𝓓.mono hti _ hE').inter (hτ i)
  · have : {ω | (t : WithTop ℝ≥0) < τ ω} ∩ E ∩ {ω | τ ω ≤ (i : WithTop ℝ≥0)} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => hti ?_
      have h1 : (t : WithTop ℝ≥0) < τ ω := hω.1.1
      have h2 : τ ω ≤ (i : WithTop ℝ≥0) := hω.2
      exact (WithTop.coe_lt_coe.1 (lt_of_lt_of_le h1 h2)).le
    rw [this]
    exact @MeasurableSet.empty _ (𝓓 i)

/-- The driver frozen at `s`, killed at the lifetime. -/
def kpath (X : Ω → Stage) (s : ℝ≥0) (ω : Ω) : ℝ≥0 → ℝ :=
  fun u => if (s : ℝ≥0∞) < drvζ X ω then drvW X (min u s) ω else 0

theorem measurableSet_live_drive (r : RecordedDrive w X) (s : ℝ≥0) :
    MeasurableSet[driveInfo P w X r s] {ω | (s : ℝ≥0∞) < drvζ X ω} := by
  have h1 := adaptedBefore_drive (P := P) r s univ MeasurableSet.univ
  simp only [mem_univ, and_true] at h1
  exact h1

theorem measurable_kpath (r : RecordedDrive w X) (s : ℝ≥0) :
    Measurable[driveInfo P w X r s] (kpath X s) := by
  refine measurable_pi_of _ fun u => ?_
  intro C hCm
  have hlive := measurableSet_live_drive (P := P) r s
  have hW : MeasurableSet[driveInfo P w X r s]
      {ω | ((min u s : ℝ≥0) : ℝ≥0∞) < drvζ X ω ∧ drvW X (min u s) ω ∈ C} :=
    (driveInfo P w X r).mono (min_le_right u s) _ (adaptedBefore_drive r (min u s) C hCm)
  have e : (fun ω => kpath X s ω u) ⁻¹' C =
      ({ω | (s : ℝ≥0∞) < drvζ X ω} ∩
          {ω | ((min u s : ℝ≥0) : ℝ≥0∞) < drvζ X ω ∧ drvW X (min u s) ω ∈ C}) ∪
        ({ω | (s : ℝ≥0∞) < drvζ X ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ C}) := by
    ext ω
    by_cases hlt : (s : ℝ≥0∞) < drvζ X ω
    · have h' : ((min u s : ℝ≥0) : ℝ≥0∞) < drvζ X ω :=
        lt_of_le_of_lt (by exact_mod_cast min_le_right u s) hlt
      simp only [kpath, mem_preimage, hlt, ↓reduceIte, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_compl_iff, h', true_and, not_true_eq_false, false_and, or_false]
    · simp only [kpath, mem_preimage, hlt, ↓reduceIte, mem_union, mem_inter_iff, mem_ofPred_eq,
        mem_compl_iff, false_and, not_false_eq_true, true_and, false_or]
  rw [e]
  exact (hlive.inter hW).union (hlive.compl.inter (MeasurableSet.const _))

/-- The trace hits `U` at the rational time `s` before the stop. -/
def hitE (X : Ω → Stage) (τ : Ω → ℝ≥0∞) (U : Set ℂ) (s : ℝ≥0) : Set Ω :=
  {ω | ((s : ℝ≥0) : WithTop ℝ≥0) < (τ ω : WithTop ℝ≥0)} ∩
    ({ω | (s : ℝ≥0∞) < drvζ X ω} ∩ {ω | LP.traceAt s (kpath X s ω) ∈ U})

theorem measurableSet_hitE (r : RecordedDrive w X) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (driveInfo P w X r) τ) {U : Set ℂ} (hU : IsOpen U) (s : ℝ≥0) :
    MeasurableSet[hτ.measurableSpace] (hitE X τ U s) :=
  measurableSet_lt_inter hτ ((measurableSet_live_drive r s).inter
    ((LP.measurable_traceAt s).comp (measurable_kpath r s) hU.measurableSet))

theorem traceAt_kpath {ω : Ω} (hgen : IsGeneratingTrace (X ω).W (X ω).life (X ω).η)
    (hw : ContinuousOn (X ω).W {s | (s : ℝ≥0∞) < (X ω).life}) (hw0 : (X ω).W 0 = 0) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < (X ω).life) : LP.traceAt s (kpath X s ω) = (X ω).η s := by
  have hs' : (s : ℝ≥0∞) < drvζ X ω := hs
  rw [← LP.traceAt_eq_of_isGeneratingTrace hgen hw hw0 hs]
  refine LP.traceAt_congr fun u hu => ?_
  simp only [kpath, if_pos hs', drvW, min_eq_left hu]

theorem zero_notMem_H : (0 : ℂ) ∉ QuantumZipper.H := by
  intro h0
  have : (0 : ℝ) < (0 : ℂ).im := h0
  simp at this

/-- **Hitting by the trace through rational times.** -/
theorem hit_iff {ω : Ω} (hgen : IsGeneratingTrace (X ω).W (X ω).life (X ω).η)
    (hw : ContinuousOn (X ω).W {s | (s : ℝ≥0∞) < (X ω).life}) (hw0 : (X ω).W 0 = 0)
    {τ : Ω → ℝ≥0∞} (hlt : τ ω < (X ω).life) {U : Set ℂ} (hU : IsOpen U) (hUH : U ⊆ QuantumZipper.H) :
    ((QuantumZipper.H ∩ (X ω).track (τ ω).toNNReal) ∩ U).Nonempty ↔
      ∃ p : ℚ, ω ∈ hitE X τ U (p : ℝ).toNNReal := by
  have hne : τ ω ≠ ⊤ := ne_top_of_lt hlt
  set t := (τ ω).toNNReal with ht
  have htτ : ((t : ℝ≥0) : ℝ≥0∞) = τ ω := ENNReal.coe_toNNReal hne
  constructor
  · rintro ⟨z, ⟨-, s, hs, rfl⟩, hzU⟩
    -- continuity of the trace at `s` within `[0, t]`
    have hcont : ContinuousOn (X ω).η (Icc 0 t) := hgen.2.1.mono fun u hu =>
      le_trans (ENNReal.coe_le_coe.2 hu.2) (htτ ▸ hlt.le)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hcont s hs).preimage_mem_nhdsWithin (hU.mem_nhds hzU))
    have hs0 : (0 : ℝ) < s := by
      rcases (zero_le : (0 : ℝ≥0) ≤ s).lt_or_eq with h0 | h0
      · exact_mod_cast h0
      · exfalso
        rw [← h0, hgen.1] at hzU
        exact zero_notMem_H (hUH hzU)
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show max ((s : ℝ) - δ) 0 < s from
      max_lt (by linarith) hs0)
    have hp0 : (0 : ℝ) < p := lt_of_le_of_lt (le_max_right _ _) hp1
    set u : ℝ≥0 := (p : ℝ).toNNReal with hu
    have hu' : (u : ℝ) = p := Real.coe_toNNReal _ hp0.le
    have hus : u < s := by rw [← NNReal.coe_lt_coe, hu']; exact hp2
    have hut : u ≤ t := hus.le.trans hs.2
    have huτ : ((u : ℝ≥0) : ℝ≥0∞) < τ ω := by
      rw [← htτ]; exact ENNReal.coe_lt_coe.2 (lt_of_lt_of_le hus hs.2)
    have huζ : ((u : ℝ≥0) : ℝ≥0∞) < (X ω).life := huτ.trans hlt
    have hηu : (X ω).η u ∈ U := by
      refine hball ⟨?_, ⟨zero_le, hut⟩⟩
      rw [Metric.mem_ball, NNReal.dist_eq, hu', abs_sub_lt_iff]
      constructor
      · linarith
      · have := le_max_left ((s : ℝ) - δ) 0
        linarith
    refine ⟨p, huτ, huζ, ?_⟩
    show LP.traceAt u (kpath X u ω) ∈ U
    rw [traceAt_kpath hgen hw hw0 huζ]
    exact hηu
  · rintro ⟨p, h1, h2, h3⟩
    set u : ℝ≥0 := (p : ℝ).toNNReal
    have h1' : ((u : ℝ≥0) : ℝ≥0∞) < τ ω := h1
    have h2' : ((u : ℝ≥0) : ℝ≥0∞) < (X ω).life := h2
    have h3' : LP.traceAt u (kpath X u ω) ∈ U := h3
    rw [traceAt_kpath hgen hw hw0 h2'] at h3'
    have hut : u ≤ t := by
      rw [← ENNReal.coe_le_coe, htτ]; exact h1'.le
    exact ⟨(X ω).η u, ⟨hUH h3', u, ⟨zero_le, hut⟩, rfl⟩, h3'⟩

section Stop

variable (hC : SignedCoupling q w P F X B h) (r : RecordedDrive w X)
  {τ : Ω → ℝ≥0∞} (hτ : IsStoppingTime (driveInfo P w X r) τ) (hτζ : ∀ᵐ ω ∂P, τ ω < (X ω).life)

include hC hτζ

/-- **A version of the trace measurable at the stop.** -/
theorem exists_trace_version :
    ∃ A : Ω → Set ℂ, Measurable[hτ.measurableSpace, hittingSigma] A ∧
      (A =ᵐ[P] fun ω => IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal) ∧
      ∀ ω, A ω ⊆ QuantumZipper.H ∧ IsOpen (QuantumZipper.H \ A ω) := by
  classical
  set good : Ω → Prop := fun ω => (IsGeneratingTrace (X ω).W (X ω).life (X ω).η ∧
      ContinuousOn (X ω).W {s | (s : ℝ≥0∞) < (X ω).life} ∧ (X ω).W 0 = 0) ∧ τ ω < (X ω).life with hgood
  have hgae : ∀ᵐ ω ∂P, good ω := by
    filter_upwards [N2_2FieldB.ae_path hC, hτζ] with ω h1 h2 using ⟨h1, h2⟩
  set S : Set Ω := toMeasurable P {ω | ¬ good ω} with hS
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : P S = 0 := by rw [hS, measure_toMeasurable]; exact ae_iff.1 hgae
  have hSc : ∀ ω, ω ∉ S → good ω := fun ω hω => by
    by_contra hn; exact hω (subset_toMeasurable _ _ hn)
  have hSae : ∀ᵐ ω ∂P, ω ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
  have hSτ : MeasurableSet[hτ.measurableSpace] S := by
    refine (IsStoppingTime.measurableSet hτ S).2 ⟨(le_iSup (fun i => driveInfo P w X r i) 0) _
      (Ito.measurableSet_usualAugmentation_of_null (𝓕 := killedDrivingFiltration r) hSm hS0 0), fun i => ?_⟩
    have hτi : MeasurableSet {ω | τ ω ≤ (i : WithTop ℝ≥0)} := (driveInfo P w X r).le i _ (hτ i)
    exact Ito.measurableSet_usualAugmentation_of_null (𝓕 := killedDrivingFiltration r) (hSm.inter hτi)
      (measure_mono_null inter_subset_left hS0) i
  set A : Ω → Set ℂ := fun ω => if ω ∈ S then ∅ else QuantumZipper.H ∩ (X ω).track (τ ω).toNNReal with hA
  refine ⟨A, ?_, ?_, fun ω => ?_⟩
  · refine @measurable_generateFrom _ _ hτ.measurableSpace _ _ ?_
    rintro _ ⟨U, hU, hUH, rfl⟩
    have e : A ⁻¹' {T : Set ℂ | (T ∩ U).Nonempty} = Sᶜ ∩ ⋃ p : ℚ, hitE X τ U (p : ℝ).toNNReal := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion]
      by_cases hω : ω ∈ S
      · simp [hA, hω]
      · have hg := hSc ω hω
        simp only [hA, hω, if_false, not_false_eq_true, true_and]
        exact hit_iff hg.1.1 hg.1.2.1 hg.1.2.2 hg.2 hU hUH
    rw [e]
    exact hSτ.compl.inter (MeasurableSet.iUnion fun p => measurableSet_hitE r hτ hU _)
  · filter_upwards [hSae] with ω hω
    simp only [hA, hω, if_false]
    rfl
  · by_cases hω : ω ∈ S
    · simp only [hA, hω, if_true, empty_subset, diff_empty, true_and]
      exact isOpen_H
    · have hg := hSc ω hω
      simp only [hA, hω, if_false]
      refine ⟨inter_subset_left, ?_⟩
      have hne : τ ω ≠ ⊤ := ne_top_of_lt hg.2
      have hcpt : IsCompact ((X ω).track (τ ω).toNNReal) := by
        refine isCompact_Icc.image_of_continuousOn (hg.1.1.2.1.mono fun u hu => ?_)
        exact le_trans (ENNReal.coe_le_coe.2 hu.2) (by rw [ENNReal.coe_toNNReal hne]; exact hg.2.le)
      rw [sdiff_self_inter]
      exact isOpen_H.sdiff hcpt.isClosed

/-- **Given the stopped σ-algebra, the field minus the master field is a zero-boundary GFF off the trace.** -/
theorem isCondZBGFF_master (hq : 0 < q) {M : Ω → HField} (hM : Measurable[hτ.measurableSpace] M)
    (hcf : ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
      fun ω => charGaussian (M ω φ) (vcov P X τ φ φ ω)) :
    IsCondZeroBoundaryGFF P hτ.measurableSpace
      (fun ω => IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal)) (fun ω => h ω - M ω) := by
  have : IsProbabilityMeasure P := hC.1
  intro φ
  have hMφ : Measurable[hτ.measurableSpace] fun ω => M ω φ := (measurable_distOn_apply φ).comp hM
  have hcm : Continuous fun x : ℝ => cexp (-(I * (x : ℂ))) := by fun_prop
  have hf : StronglyMeasurable[hτ.measurableSpace] fun ω => cexp (-(I * (M ω φ : ℂ))) :=
    hcm.comp_stronglyMeasurable hMφ.stronglyMeasurable
  have hgm : AEStronglyMeasurable (fun ω => cexp (I * (h ω φ : ℂ))) P :=
    ((measurable_cexp_apply φ).comp hC.2.1.2.1).aestronglyMeasurable
  have hg : Integrable (fun ω => cexp (I * (h ω φ : ℂ))) P :=
    Integrable.of_bound hgm 1 (Eventually.of_forall fun ω => by rw [N2_2Mix.norm_cexp_I_mul])
  have hfg : Integrable (fun ω => ContinuousLinearMap.mul ℝ ℂ (cexp (-(I * (M ω φ : ℂ))))
      (cexp (I * (h ω φ : ℂ)))) P := by
    refine Integrable.of_bound ((hf.mono (stop_le hτ)).aestronglyMeasurable.mul hgm) 1
      (Eventually.of_forall fun ω => ?_)
    rw [ContinuousLinearMap.mul_apply', norm_mul, N2_2Mix.norm_cexp_I_mul]
    have : ‖cexp (-(I * (M ω φ : ℂ)))‖ = 1 := by
      rw [show -(I * (M ω φ : ℂ)) = I * ((-M ω φ : ℝ) : ℂ) by push_cast; ring, N2_2Mix.norm_cexp_I_mul]
    rw [this, one_mul]
  have e : (fun ω => cexp (I * ((h ω - M ω) φ : ℂ))) = fun ω =>
      ContinuousLinearMap.mul ℝ ℂ (cexp (-(I * (M ω φ : ℂ)))) (cexp (I * (h ω φ : ℂ))) := by
    funext ω
    rw [ContinuousLinearMap.mul_apply', ← Complex.exp_add, sub_apply]
    congr 1
    push_cast
    ring
  rw [e]
  filter_upwards [condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hf hfg hg, hcf φ,
    vcov_eq_greenCov hC hτζ φ φ] with ω h1 h2 h3
  rw [h1, h2, ContinuousLinearMap.mul_apply', charGaussian, h3, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- **The trace is a hitting-local set with the stopped σ-algebra as record.** -/
theorem hLocal_trace (hq : 0 < q) {M : Ω → HField} (hM : Measurable[hτ.measurableSpace] M)
    (hcf : ∀ φ : HTest, P[fun ω => cexp (I * (h ω φ : ℂ)) | hτ.measurableSpace] =ᵐ[P]
      fun ω => charGaussian (M ω φ) (vcov P X τ φ φ ω))
    (hharm : ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω)
      (IGBlueprint.H \ (IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal))) :
    HLocal P hτ.measurableSpace h (fun ω => IGBlueprint.H ∩ (X ω).track (τ ω).toNNReal) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨A, hAm, hAK, hAc⟩ := exists_trace_version hC r hτ hτζ
  have hcond := isCondZBGFF_master hC r hτ hτζ hq hM hcf
  have hle := stop_le hτ
  have hsup : hτ.measurableSpace ⊔ observed M = hτ.measurableSpace :=
    sup_eq_left.2 (Measurable.comap_le hM)
  refine ⟨?_, fun C hCm => ⟨A ⁻¹' C, hAm hCm, ?_⟩, M, hM.mono hle le_rfl, hharm, by rw [hsup]; exact hcond⟩
  · -- the local set property, through the version
    have hcondA : IsCondZeroBoundaryGFF P hτ.measurableSpace (fun ω => QuantumZipper.H \ A ω)
        (fun ω => h ω - M ω) := fun φ => by
      filter_upwards [hcond φ, hAK] with ω h1 h2
      rw [h1, h2]
      rfl
    have hharmA : ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (QuantumZipper.H \ A ω) := by
      filter_upwards [hharm, hAK] with ω h1 h2
      rw [h2]
      exact h1
    have hloc : IsLocalSet A h P := Sec7.Lemma72C.isLocalSet_of_isCondZeroBoundaryGFF hle hAm hC.2.1.2.1 hM
      (Eventually.of_forall hAc) hharmA hcondA
    let _ : MeasurableSpace (Set ℂ) := hittingSigma
    have hAm' : Measurable A := hAm.mono hle le_rfl
    refine WangWu.IsLocalSet.of_map_eq hloc ?_ ?_ ?_
    · exact ⟨fun ω => (A ω, h ω), hAm'.prodMk hC.2.1.2.1,
        hAK.mono fun ω hω => by simp only [hω]⟩
    · filter_upwards [hAK] with ω hω
      rw [← hω]
      exact hAc ω
    · refine Measure.map_congr ?_
      filter_upwards [hAK] with ω hω
      simp only [hω]
  · filter_upwards [hAK] with ω hω
    simp only [mem_preimage, hω]

end Stop

end IGBlueprint.Lib.N2_2Integrand
