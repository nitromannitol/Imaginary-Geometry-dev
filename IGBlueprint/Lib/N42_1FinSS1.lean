import IGBlueprint.Lib.N42_1FinStop
import IGBlueprint.Lib.N4_5Q

/-!
# Node 42.1: the field given the record of a stage at a stop

For a stop `S ≤ life` of the driving filtration of a coupling (`S` may be the lifetime, also when it is
infinite), the conditional character of the field given the record at `S` is Gaussian, with the
conditional mean and the Green covariance off the recorded trace (`record_char`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 InteractingSLE

/-! ### The trace of the retained stage -/

/-- The complement in `ℍ` of the trace of a stage. -/
def stageOff (b : Stage) : Set ℂ := H \ range b.η

theorem range_cutStage (a : Stage) (s : ℝ≥0∞) :
    range (cutStage a s).η = a.η '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨cutT t s, cutT_le t s, (cutStage_eta a s t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, by rw [cutStage_eta, cutT_of_lt ht]⟩

theorem offAt_eq (a : Stage) {s : ℝ≥0∞} (hs : s ≠ ⊤) :
    N4_5L.offAt a s = stageOff (cutStage a s) := by
  have e : a.track s.toNNReal = range (cutStage a s).η := by
    rw [range_cutStage]
    unfold Stage.track
    congr 1
    ext t
    simp only [mem_Icc, zero_le, true_and, mem_ofPred_eq]
    exact ⟨fun h => (ENNReal.coe_le_coe.2 h).trans (ENNReal.coe_toNNReal hs).le,
      fun h => by rw [← ENNReal.coe_toNNReal hs] at h; exact ENNReal.coe_le_coe.1 h⟩
  unfold N4_5L.offAt stageOff
  rw [e]
  ext z; simp only [Set.mem_sdiff, mem_inter_iff]; tauto

theorem finiteTrace_inter {a : Stage} (ha : a.generated) :
    H ∩ a.path.finiteTrace = H ∩ range (cutStage a a.life).η := by
  rw [range_cutStage]
  ext z
  constructor
  · intro hz
    exact ⟨hz.1, (N4_7Dim.finiteTrace_subset ha hz).1⟩
  · rintro ⟨hz, t, -, rfl⟩
    exact ⟨hz, N4_5Q.mem_finiteTrace ha t⟩

theorem offTr_eq {a : Stage} (ha : a.generated) :
    ((N4_5K.offTr a.path : TopologicalSpace.Opens ℂ) : Set ℂ) = stageOff (cutStage a a.life) := by
  rw [N4_5K.coe_offTr]
  have h := finiteTrace_inter ha
  ext z
  have hz := Set.ext_iff.1 h z
  simp only [mem_inter_iff] at hz
  unfold stageOff
  simp only [Set.mem_sdiff]
  tauto

/-- In `ℍ` the trace of a retained stage is relatively closed. -/
theorem exists_closed_range {a : Stage} (ha : a.generated) (hc : Continuous a.η) {s : ℝ≥0∞}
    (hs : s ≤ a.life) : ∃ C : Set ℂ, IsClosed C ∧ H ∩ range (cutStage a s).η = H ∩ C := by
  by_cases h : s = ⊤
  · have h1 : a.life = ⊤ := top_le_iff.1 (h ▸ hs)
    refine ⟨a.path.finiteTrace, N4_5K.isClosed_finiteTrace _, ?_⟩
    rw [finiteTrace_inter ha, h, h1]
  · refine ⟨range (cutStage a s).η, ?_, rfl⟩
    rw [range_cutStage]
    have e : {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} = Icc 0 s.toNNReal := by
      ext t
      simp only [mem_Icc, zero_le, true_and, mem_ofPred_eq]
      exact ⟨fun h1 => by rw [← ENNReal.coe_toNNReal h] at h1; exact ENNReal.coe_le_coe.1 h1,
        fun h1 => (ENNReal.coe_le_coe.2 h1).trans (ENNReal.coe_toNNReal h).le⟩
    rw [e]
    exact (isCompact_Icc.image hc).isClosed

/-- The rational points of the trace. -/
def ratTrace (b : Stage) : Set ℂ := range fun n : ℚ => b.η (Real.toNNReal n)

theorem measurable_ratTrace : Measurable[_, InteractingSLE.hittingSigma] ratTrace := by
  refine measurable_generateFrom ?_
  rintro _ ⟨U, hU, -, rfl⟩
  have e : ratTrace ⁻¹' {S : Set ℂ | (S ∩ U).Nonempty} =
      ⋃ n : ℚ, (fun b : Stage => b.η (Real.toNNReal n)) ⁻¹' U := by
    ext b
    simp only [mem_preimage, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, h⟩; exact ⟨n, h⟩
    · rintro ⟨n, h⟩; exact ⟨_, ⟨n, rfl⟩, h⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => PathMeasurable.measurable_eta_at _ hU.measurableSet

theorem diff_ratTrace {b : Stage} (hc : Continuous b.η) {C : Set ℂ} (hC : IsClosed C)
    (hbC : H ∩ range b.η = H ∩ C) :
    QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH (ratTrace b) = stageOff b := by
  have key : InteractingSLE.LocalSets.relClosureH (ratTrace b) = H ∩ range b.η := by
    ext z
    constructor
    · rintro ⟨hz, h2⟩
      have h3 : closure (ratTrace b ∩ QuantumZipper.H) ⊆ C := by
        refine closure_minimal ?_ hC
        rintro _ ⟨⟨n, rfl⟩, h4⟩
        have : b.η (Real.toNNReal n) ∈ H ∩ C := by rw [← hbC]; exact ⟨h4, _, rfl⟩
        exact this.2
      rw [hbC]; exact ⟨hz, h3 h2⟩
    · rintro ⟨hz, t, rfl⟩
      refine ⟨hz, ?_⟩
      rw [mem_closure_iff]
      intro O hO hOz
      have h1 : IsOpen {x : ℝ | b.η (Real.toNNReal x) ∈ O ∩ QuantumZipper.H} :=
        (hO.inter QuantumZipper.isOpen_H).preimage (hc.comp continuous_real_toNNReal)
      have h2 : (t : ℝ) ∈ {x : ℝ | b.η (Real.toNNReal x) ∈ O ∩ QuantumZipper.H} := by
        simp only [mem_ofPred_eq, Real.toNNReal_coe]; exact ⟨hOz, hz⟩
      obtain ⟨n, hn⟩ := Rat.denseRange_cast.exists_mem_open h1 ⟨_, h2⟩
      exact ⟨_, hn.1, ⟨n, rfl⟩, hn.2⟩
  rw [key]
  unfold stageOff
  ext z; simp only [Set.mem_sdiff, mem_inter_iff]
  exact ⟨fun h => ⟨h.1, fun h2 => h.2 ⟨h.1, h2⟩⟩, fun h => ⟨h.1, fun h2 => h.2 h2.2⟩⟩

/-- **Convergence of the covariances along the approach.** -/
theorem tendsto_cov {a : Stage} (ha : a.generated) {s : ℝ≥0∞} (hs : s ≤ a.life) {t : ℕ → ℝ≥0∞}
    (hm : Monotone t) (hlt : ∀ n, t n < a.life) (hlim : Tendsto t atTop (𝓝 a.life)) (φ : HTest) :
    Tendsto (fun n => greenCov (N4_5L.offAt a (min s (t n))) φ φ) atTop
      (𝓝 (greenCov (stageOff (cutStage a s)) φ φ)) := by
  rcases hs.lt_or_eq with h | h
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually_const_lt h] with n hn
    rw [min_eq_left hn.le, offAt_eq a (ne_top_of_lt h)]
  · subst h
    have h1 := N4_5Q.traceCov a ha t hm hlt hlim φ
    rw [offTr_eq ha] at h1
    refine h1.congr fun n => ?_
    rw [min_eq_right (hlt n).le]

/-- The covariance off the trace read on the record. -/
def recCov (φ : HTest) (p : Stage × Bool) : ℝ :=
  greenCov (QuantumZipper.H \ InteractingSLE.LocalSets.relClosureH (ratTrace p.1)) φ φ

theorem measurable_recCov (φ : HTest) : Measurable (recCov φ) :=
  ((InteractingSLE.LocalSets.measurable_zeroGFFTestCov_compl φ φ).comp measurable_ratTrace).comp
    measurable_fst

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {q : ℝ} {w : Word}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

theorem recCov_core {a : Stage} (hr : N2_3.Regular w a) {s : ℝ≥0∞} (hs : s ≤ a.life) (φ : HTest) :
    recCov φ (core a s) = greenCov (stageOff (cutStage a s)) φ φ := by
  have hg := good_of_regular hr
  have hc : Cont a := ⟨hg.1, hg.2.1⟩
  obtain ⟨C, hC, hbC⟩ := exists_closed_range hr.2.1 hc.2 hs
  unfold recCov core
  rw [diff_ratTrace (hc.cutStage s).2 hC hbC]

section SS1

variable (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ready) (hXm : Measurable X)
  (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) (r : RecordedDrive w X)
  {S : Ω → ℝ≥0∞} (hSm : Measurable S) (hS : IsStoppingTime (driveInfo P w X r) S)
  (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life) {R : ℕ → Ω → ℝ≥0∞} (hR : Ann P (driveInfo P w X r) X R)

include hC hq hw hXm hfg hSm hSl

/-- The conditional mean at the end of the approach is read by the record. -/
theorem mean_app_known (φ : HTest) :
    AEStronglyMeasurable[coreInfo P X S] (P[fun ω => h ω φ | appInfo hS hR]) P := by
  have : IsProbabilityMeasure P := hC.1
  have hK := knows_core hXm r hSm hSl
  refine aesm_tendsto (readSigma_le _) (f := fun n => P[fun ω => h ω φ | appFilt hS hR n])
    (fun n => condExp_min_known hC hq hw r hS (hR.stop n) hSl (hR.lt.mono fun ω h => h n) hK φ) ?_
  exact tendsto_ae_condExp (μ := P) (ℱ := appFilt hS hR) (fun ω => h ω φ)

/-- The Gaussian character at the end of the approach. -/
theorem char_app (φ : HTest) :
    P[fun ω => cis (h ω φ) | appInfo hS hR] =ᵐ[P]
      fun ω => charGaussian (P[fun ω => h ω φ | appInfo hS hR] ω)
        (greenCov (stageOff (cutStage (X ω) (S ω))) φ φ) := by
  have : IsProbabilityMeasure P := hC.1
  have hhm : Measurable h := hC.2.1.2.1
  obtain ⟨-, r', -, hstop⟩ := n2_2 q w hq hw.1 P F X B h hC
  refine N4_5L.condExp_limit (appFilt hS hR) (X := fun ω => h ω φ)
    ((LQGMetric.measurable_distOn_apply φ).comp hhm)
    (m := fun n => P[fun ω => h ω φ | appFilt hS hR n])
    (v := fun n ω => greenCov (N4_5L.offAt (X ω) (minT S (R n) ω)) φ φ) (fun n => ?_) ?_
  · have hτl : ∀ᵐ ω ∂P, minT S (R n) ω < (X ω).life := by
      filter_upwards [hR.lt] with ω hω
      exact (min_le_right _ _).trans_lt (hω n)
    obtain ⟨-, -, -, M, hG, -⟩ := hstop (minT S (R n)) (stop_min hS (hR.stop n)) hτl
    have hopen : ∀ᵐ ω ∂P, IsOpen (H \ (H ∩ (X ω).track (minT S (R n) ω).toNNReal)) ∧
        H \ (H ∩ (X ω).track (minT S (R n) ω).toNNReal) ⊆ QuantumZipper.H := by
      filter_upwards [hC.2.2, hτl] with ω h1 h2
      exact N4_5M.offAt_open h1 h2
    have hmean := N4_5M.condExp_of_greenGiven hG hopen φ (integrable_field hC φ)
    refine (hG.2.2 φ).trans ?_
    filter_upwards [hmean] with ω h1
    have h2 : P[fun ω => h ω φ | appFilt hS hR n] ω = M ω φ := h1
    simp only [h2]
    rfl
  · have hmono : ∀ ω, Monotone fun n => R n ω := fun ω => monotone_nat_of_le_succ fun n => hR.mono n ω
    filter_upwards [tendsto_ae_condExp (μ := P) (ℱ := appFilt hS hR) (fun ω => h ω φ), hfg, hSl,
      hR.lt, hR.lim] with ω h1 h2 h3 h4 h5
    exact ⟨h1, tendsto_cov h2.2 h3 (hmono ω) h4 h5 φ⟩

/-- The covariance is read by the record. -/
theorem cov_known (φ : HTest) :
    AEStronglyMeasurable[coreInfo P X S]
      (fun ω => greenCov (stageOff (cutStage (X ω) (S ω))) φ φ) P := by
  have hreg := regular_ae hC hfg
  have hm : Measurable fun ω => core (normS (X ω)) (min (S ω) (X ω).life) :=
    measurable_core_norm hXm hSm
  refine ⟨fun ω => recCov φ (core (normS (X ω)) (min (S ω) (X ω).life)), ?_, ?_⟩
  · refine Measurable.stronglyMeasurable ?_
    refine measurable_readSigma_of (measurable_recCov φ) ((measurable_recCov φ).comp hm) ?_
    filter_upwards [core_norm_ae hreg hSl] with ω h1
    rw [h1]
  · filter_upwards [core_norm_ae hreg hSl, hreg, hSl] with ω h1 h2 h3
    rw [← h1, recCov_core h2 h3]

/-- The end of the approach and the record give the same conditional expectation of the character. -/
theorem char_app_core (φ : HTest) :
    P[fun ω => cis (h ω φ) | coreInfo P X S] =ᵐ[P] P[fun ω => cis (h ω φ) | appInfo hS hR] := by
  have : IsProbabilityMeasure P := hC.1
  refine condExp_down (coreInfo_le hC hXm hfg r hSm hS hR hSl) (appInfo_le hS hR) ?_ Filter.EventuallyEq.rfl
  have h1 := char_app hC hq hw hXm hfg r hSm hS hSl hR φ
  have h2 := (mean_app_known hC hq hw hXm hfg r hSm hS hSl hR φ).prodMk
    (cov_known hC hq hw hXm hfg hSm hSl φ)
  exact (N4_5L.continuous_charGaussian.comp_aestronglyMeasurable h2).congr h1.symm

/-- **The conditional character of the field given the record at the stop.** -/
theorem record_char (hS : IsStoppingTime (driveInfo P w X r) S) (φ : HTest) :
    P[fun ω => cis (h ω φ) | coreInfo P X S] =ᵐ[P]
      fun ω => charGaussian (P[fun ω => h ω φ | coreInfo P X S] ω)
        (greenCov (stageOff (cutStage (X ω) (S ω))) φ φ) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨R, hR⟩ := exists_ann hC hq hw r
  have h1 := char_app_core hC hq hw hXm hfg r hSm hS hSl hR φ
  have h2 := char_app hC hq hw hXm hfg r hSm hS hSl hR φ
  have h3 : P[fun ω => h ω φ | coreInfo P X S] =ᵐ[P] P[fun ω => h ω φ | appInfo hS hR] :=
    condExp_down (coreInfo_le hC hXm hfg r hSm hS hR hSl) (appInfo_le hS hR)
      (mean_app_known hC hq hw hXm hfg r hSm hS hSl hR φ) Filter.EventuallyEq.rfl
  filter_upwards [h1, h2, h3] with ω a1 a2 a3
  rw [a1, a2, a3]

end SS1

end IGBlueprint.Lib.N42_1Fin
