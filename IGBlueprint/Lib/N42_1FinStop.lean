import IGBlueprint.Lib.N42_1FinMean
import IGBlueprint.Lib.N37_3Zmeas

/-!
# Node 42.1: approach to a stop from below the lifetime

For a stop `S ≤ life` of the driving filtration of a coupling, the stops `S ∧ Rₙ` with `Rₙ` announcing
the lifetime increase to `S` and end before the lifetime. The σ-algebra `⨆ₙ 𝓓_{S ∧ Rₙ}` knows the
record at `S` (`coreInfo_le`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 InteractingSLE

variable {Ω : Type} {𝓜 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {q : ℝ} {w : Word}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- An announcing sequence that increases for every sample. -/
structure Ann (P : Measure Ω) (𝓓 : Filtration ℝ≥0 mΩ) (X : Ω → Stage) (R : ℕ → Ω → ℝ≥0∞) : Prop where
  stop : ∀ n, IsStoppingTime 𝓓 (R n)
  mono : ∀ n, R n ≤ R (n + 1)
  lt : ∀ᵐ ω ∂P, ∀ n, R n ω < (X ω).life
  lim : ∀ᵐ ω ∂P, Tendsto (fun n => R n ω) atTop (𝓝 (X ω).life)

theorem exists_ann (hC : SignedCoupling q w P F X B h) (hq : 0 < q) (hw : w.ready)
    (r : RecordedDrive w X) : ∃ R, Ann P (driveInfo P w X r) X R := by
  obtain ⟨R, hR, hRae⟩ := N2_2.announced_of_coupling hq hw hC r
  refine ⟨N4_5L.runMax R, N4_5L.runMax_stop hR, N4_5L.runMax_le_succ R, ?_, ?_⟩
  · filter_upwards [hRae] with ω hω
    exact N4_5L.runMax_lt fun j => (hω.2.1 j).1
  · filter_upwards [hRae] with ω hω
    have e1 : (fun n => N4_5L.runMax R n ω) = fun n => R n ω := funext (N4_5L.runMax_eq hω.1)
    rw [e1]
    exact hω.2.2

section Approach

variable {𝓓 : Filtration ℝ≥0 mΩ} {S : Ω → ℝ≥0∞} {R : ℕ → Ω → ℝ≥0∞}

theorem minT_mono (hR : Ann P 𝓓 X R) (n : ℕ) : minT S (R n) ≤ minT S (R (n + 1)) :=
  fun ω => min_le_min_left _ (hR.mono n ω)

/-- The filtration at the approaching stops. -/
def appFilt (hS : IsStoppingTime 𝓓 S) (hR : Ann P 𝓓 X R) : Filtration ℕ mΩ :=
  N4_5L.stopFilt (fun n => stop_min hS (hR.stop n)) (minT_mono hR)

/-- The information at the end of the approach. -/
abbrev appInfo (hS : IsStoppingTime 𝓓 S) (hR : Ann P 𝓓 X R) : MeasurableSpace Ω :=
  ⨆ n, appFilt hS hR n

theorem appInfo_le (hS : IsStoppingTime 𝓓 S) (hR : Ann P 𝓓 X R) : appInfo hS hR ≤ mΩ :=
  iSup_le fun n => (appFilt hS hR).le n

theorem le_appInfo (hS : IsStoppingTime 𝓓 S) (hR : Ann P 𝓓 X R) (n : ℕ) :
    (stop_min hS (hR.stop n)).measurableSpace ≤ appInfo hS hR :=
  le_iSup (fun n => appFilt hS hR n) n

omit mΩ in
theorem tendsto_minT {ω : Ω} {ℓ : ℝ≥0∞} (hSl : S ω ≤ ℓ) (h : Tendsto (fun n => R n ω) atTop (𝓝 ℓ)) :
    Tendsto (fun n => minT S (R n) ω) atTop (𝓝 (S ω)) := by
  have h1 : Tendsto (fun n => min (S ω) (R n ω)) atTop (𝓝 (min (S ω) ℓ)) := tendsto_const_nhds.min h
  rwa [min_eq_left hSl] at h1

omit mΩ in
theorem tendsto_cutT {s : ℕ → ℝ≥0∞} {ℓ : ℝ≥0∞} (h : Tendsto s atTop (𝓝 ℓ)) (t : ℝ≥0) :
    Tendsto (fun n => cutT t (s n)) atTop (𝓝 (cutT t ℓ)) := by
  have h5 : Tendsto (fun n => min (t : ℝ≥0∞) (s n)) atTop (𝓝 (min (t : ℝ≥0∞) ℓ)) :=
    tendsto_const_nhds.min h
  exact (ENNReal.tendsto_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))).comp h5

end Approach

theorem regular_ae (hC : SignedCoupling q w P F X B h)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) :
    ∀ᵐ ω ∂P, N2_3.Regular w (X ω) := by
  filter_upwards [hfg, hC.2.1.1.2.2.2.2] with ω h1 h2
  exact ⟨h1.1, h1.2, h2.1, h2.2.1, h2.2.2.1⟩

/-- An event almost surely equal to a known event is known. -/
theorem measurableSet_of_ae
    (hnull : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[𝓜] N) (hle : 𝓜 ≤ mΩ)
    {A E : Set Ω} (hA : MeasurableSet[mΩ] A) (hE : MeasurableSet[𝓜] E)
    (h : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ E) : MeasurableSet[𝓜] A := by
  have e : A = (E \ (E \ A)) ∪ (A \ E) := by
    ext ω; simp only [Set.mem_sdiff, mem_union]; tauto
  rw [e]
  refine (hE.diff (hnull _ ((hle _ hE).diff hA) ?_)).union (hnull _ (hA.diff (hle _ hE)) ?_)
  · refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with ω h6 h7
    exact h7.2 (h6.2 h7.1)
  · refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h] with ω h6 h7
    exact h7.2 (h6.1 h7.1)

/-- **The record at a limit of times whose stopped stages are known.** -/
theorem core_known [IsFiniteMeasure P] (hle : 𝓜 ≤ mΩ)
    (hnull : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[𝓜] N) (hXm : Measurable X)
    (hreg : ∀ᵐ ω ∂P, N2_3.Regular w (X ω)) {S : Ω → ℝ≥0∞} (hSm : Measurable S)
    (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life) {τ : ℕ → Ω → ℝ≥0∞} (hτm : ∀ n, Measurable[𝓜] (τ n))
    (hτ : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (S ω))) {b : ℕ → Ω → Stage}
    (hb : ∀ n, Measurable[𝓜] (b n)) (hbe : ∀ n, ∀ᵐ ω ∂P, b n ω = cutStage (X ω) (τ n ω))
    (hfl : MeasurableSet[𝓜] {ω | S ω < (X ω).life}) :
    Measurable[𝓜] fun ω => core (normS (X ω)) (min (S ω) (X ω).life) := by
  have hbe' := ae_all_iff.2 hbe
  -- real readings of the record
  have key : ∀ (f : Stage → ℝ≥0 → ℝ) (t : ℝ≥0), (∀ t, Measurable fun a => f a t) →
      (∀ a s t, f (cutStage a s) t = f a (cutT t s)) → (∀ a, Cont a → Continuous (f a)) →
      Measurable[mΩ] (fun ω => f (cutStage (normS (X ω)) (min (S ω) (X ω).life)) t) →
      Measurable[𝓜] fun ω => f (cutStage (normS (X ω)) (min (S ω) (X ω).life)) t := by
    intro f t hf hcut hcont hm
    refine null_measurable hle hnull hm ?_
    refine aesm_tendsto hle (f := fun n ω => f (b n ω) t)
      (fun n => ((hf t).comp (hb n)).stronglyMeasurable.aestronglyMeasurable) ?_
    filter_upwards [hbe', hτ, hSl, hreg] with ω h1 h2 h3 h4
    have hg := good_of_regular h4
    simp only [h1, hcut, normS_eq hg, min_eq_left h3]
    exact ((hcont _ ⟨hg.1, hg.2.1⟩).tendsto _).comp (tendsto_cutT h2 t)
  have hmc : Measurable[mΩ] fun ω => core (normS (X ω)) (min (S ω) (X ω).life) :=
    measurable_core_norm hXm hSm
  have hmb : Measurable[mΩ] fun ω => cutStage (normS (X ω)) (min (S ω) (X ω).life) := hmc.fst
  have hSl' : Measurable[𝓜] fun ω => min (S ω) (X ω).life := by
    have h1 : Measurable[𝓜] fun ω => limsup (fun n => τ n ω) atTop :=
      Measurable.limsup hτm
    refine N4_5N.measurable_of_ae_eq hle hnull
      (hSm.min (PathMeasurable.measurable_life.comp hXm)) h1 ?_
    filter_upwards [hτ, hSl] with ω h2 h3
    rw [h2.limsup_eq, min_eq_left h3]
  have hηr : ∀ t, Measurable[𝓜] fun ω =>
      ((cutStage (normS (X ω)) (min (S ω) (X ω).life)).η t).re := fun t =>
    key (fun a t => (a.η t).re) t
      (fun t => Complex.measurable_re.comp (PathMeasurable.measurable_eta_at t))
      (fun a s t => by rw [cutStage_eta]) (fun a ha => Complex.continuous_re.comp ha.2)
      (Complex.measurable_re.comp ((PathMeasurable.measurable_eta_at t).comp hmb))
  have hηi : ∀ t, Measurable[𝓜] fun ω =>
      ((cutStage (normS (X ω)) (min (S ω) (X ω).life)).η t).im := fun t =>
    key (fun a t => (a.η t).im) t
      (fun t => Complex.measurable_im.comp (PathMeasurable.measurable_eta_at t))
      (fun a s t => by rw [cutStage_eta]) (fun a ha => Complex.continuous_im.comp ha.2)
      (Complex.measurable_im.comp ((PathMeasurable.measurable_eta_at t).comp hmb))
  change Measurable[𝓜] fun ω => (cutStage (normS (X ω)) (min (S ω) (X ω).life),
    decide ((normS (X ω)).life ≤ min (S ω) (X ω).life))
  refine Measurable.prodMk ?_ ?_
  · refine @measurable_stage Ω 𝓜 _ (fun ω => (cont_normS _).cutStage _) (fun t => ?_)
      (fun e i t => ?_) (fun t => ?_) ?_
    · exact key (fun a t => a.W t) t N37_3Stage.measurable_W_at cutStage_W (fun a ha => ha.1.1)
        ((N37_3Stage.measurable_W_at t).comp hmb)
    · exact key (fun a t => a.V e i t) t (N37_3Stage.measurable_V_at e i)
        (fun a s t => cutStage_V a s e i t) (fun a ha => ha.1.2 e i)
        ((N37_3Stage.measurable_V_at e i t).comp hmb)
    · have e : (fun ω => (cutStage (normS (X ω)) (min (S ω) (X ω).life)).η t) = fun ω =>
          (((cutStage (normS (X ω)) (min (S ω) (X ω).life)).η t).re : ℂ) +
            (((cutStage (normS (X ω)) (min (S ω) (X ω).life)).η t).im : ℂ) * Complex.I :=
        funext fun ω => (Complex.re_add_im _).symm
      rw [e]
      exact (Complex.measurable_ofReal.comp (hηr t)).add
        ((Complex.measurable_ofReal.comp (hηi t)).mul_const _)
    · have e : (fun ω => (cutStage (normS (X ω)) (min (S ω) (X ω).life)).life) =
          fun ω => min (S ω) (X ω).life := funext fun ω => cutStage_life (min_le_right _ _)
      rw [e]; exact hSl'
  · refine @measurable_decide Ω 𝓜 _ _ ?_
    have e : {ω | (normS (X ω)).life ≤ min (S ω) (X ω).life} = {ω | S ω < (X ω).life}ᶜ := by
      ext ω
      simp only [mem_ofPred_eq, normS_life, le_min_iff, le_refl, and_true, mem_compl_iff, not_lt]
    rw [e]
    exact hfl.compl

theorem core_norm_ae (hreg : ∀ᵐ ω ∂P, N2_3.Regular w (X ω)) {S : Ω → ℝ≥0∞}
    (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life) :
    ∀ᵐ ω ∂P, core (X ω) (S ω) = core (normS (X ω)) (min (S ω) (X ω).life) := by
  filter_upwards [hreg, hSl] with ω h1 h2
  rw [normS_eq (good_of_regular h1), min_eq_left h2]

/-- **The information at the end of the approach knows the record at the stop.** -/
theorem coreInfo_le (hC : SignedCoupling q w P F X B h) (hXm : Measurable X)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated)
    (r : RecordedDrive w X) {S : Ω → ℝ≥0∞} {R : ℕ → Ω → ℝ≥0∞} (hSm : Measurable S)
    (hS : IsStoppingTime (driveInfo P w X r) S) (hR : Ann P (driveInfo P w X r) X R)
    (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life) : coreInfo P X S ≤ appInfo hS hR := by
  have : IsProbabilityMeasure P := hC.1
  have hnull : ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 → MeasurableSet[appInfo hS hR] N :=
    fun N hN h0 => le_appInfo hS hR 0 _ (N4_5N.null_stop r _ hN h0)
  have hreg := regular_ae hC hfg
  have hfl : MeasurableSet[appInfo hS hR] {ω | S ω < (X ω).life} := by
    have h1 : MeasurableSet[appInfo hS hR] (⋃ n, {ω | S ω ≤ R n ω}) :=
      MeasurableSet.iUnion fun n => le_appInfo hS hR n _
        (IsStoppingTime.measurableSet_stopping_time_le_min hS (hR.stop n))
    have h2 : MeasurableSet {ω | S ω < (X ω).life} :=
      measurableSet_lt hSm (PathMeasurable.measurable_life.comp hXm)
    have h3 : ∀ᵐ ω ∂P, ω ∈ {ω | S ω < (X ω).life} ↔ ω ∈ ⋃ n, {ω | S ω ≤ R n ω} := by
      filter_upwards [hR.lt, hR.lim] with ω h4 h5
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h6
        obtain ⟨n, hn⟩ := (h5.eventually_const_lt h6).exists
        exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩
        exact hn.trans_lt (h4 n)
    exact measurableSet_of_ae hnull (appInfo_le hS hR) h2 h1 h3
  have hbn : ∀ n, ∃ b : Ω → Stage, Measurable[appInfo hS hR] b ∧
      ∀ᵐ ω ∂P, b ω = cutStage (X ω) (minT S (R n) ω) := fun n => by
    refine ⟨N37_3.readStage w X (minT S (R n)), (N37_3.measurable_readStage
      (stop_min hS (hR.stop n))).mono (le_appInfo hS hR n) le_rfl, ?_⟩
    filter_upwards [hR.lt, hreg] with ω h1 h2
    have hlt : minT S (R n) ω < (X ω).life := (min_le_right _ _).trans_lt (h1 n)
    have h3 := N37_3.readStage_eq (w := w) (X := X) (τ := minT S (R n)) hlt h2.1 h2.2.1 h2.2.2.1
    rw [h3, cutStage, ite_eq_right (ne_top_of_lt hlt)]
    rfl
  choose b hb hbe using hbn
  have hm := core_known (appInfo_le hS hR) hnull hXm hreg hSm hSl
    (fun n => (N4_5N.measurable_stop (stop_min hS (hR.stop n))).mono (le_appInfo hS hR n) le_rfl)
    (by filter_upwards [hR.lim, hSl] with ω h1 h2; exact tendsto_minT h2 h1) hb hbe hfl
  rw [coreInfo, readSigma_congr (core_norm_ae hreg hSl)]
  intro A hA
  obtain ⟨hAm, _, ⟨C, hC', rfl⟩, hAC⟩ := mem_readSigma.1 hA
  have h1 : MeasurableSet[appInfo hS hR]
      ((fun ω => core (normS (X ω)) (min (S ω) (X ω).life)) ⁻¹' C) := hm hC'
  exact measurableSet_of_ae hnull (appInfo_le hS hR) hAm h1 hAC

end IGBlueprint.Lib.N42_1Fin
