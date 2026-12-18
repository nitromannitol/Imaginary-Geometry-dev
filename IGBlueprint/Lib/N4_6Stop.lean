import IGBlueprint.Lib.N4_6Ident
import IGBlueprint.Lib.StrongMarkovPrefix

/-! # Node 4.6, R1: stopping times of the driving filtration read off the stage

* `adapted_stage`: the frozen stage processes of an optional hull coupling are adapted before the
  lifetime to Leo's driving filtration (they agree with the driving processes before the lifetime
  almost surely, and the filtration is augmented).
* `isStoppingTime_of_past`: a time that agrees almost surely with a past event of the stage
  (`PastMeasurable`) at each time is a stopping time of the driving filtration.
* `isStoppingTime_hitN`: the capped prefix-hit time `hitN S N` of the stage is one, when the
  stage is good (`GoodSt`) almost surely.
* `isStoppingTime_life`, `measurableSet_lt_life`: the lifetime is a stopping time, and
  `{T < ζ}` is measurable for the past at `T`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.StageMarkov
  IGBlueprint.Lib.StrongMarkov

section

variable {κ : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

/-- The frozen stage processes are adapted before the lifetime to the driving filtration. -/
theorem adapted_stage (hκ : 0 < κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) :
    AdaptedBefore (drivingFiltration P hX) (fun ω => (stageOfC w W VL VR ζ ω).life)
        (fun s ω => (stageOfC w W VL VR ζ ω).W s) ∧
      (∀ i, AdaptedBefore (drivingFiltration P hX) (fun ω => (stageOfC w W VL VR ζ ω).life)
        (fun s ω => (stageOfC w W VL VR ζ ω).toDrive.left w i s)) ∧
      ∀ j, AdaptedBefore (drivingFiltration P hX) (fun ω => (stageOfC w W VL VR ζ ω).life)
        (fun s ω => (stageOfC w W VL VR ζ ω).toDrive.right w j s) := by
  have hE := hC.1
  have hζm : Measurable ζ := InteractingSLE.Sec2.Assembly.measurable_lifetime hE.2.1
  have hgood : ∀ᵐ ω ∂P, StageLaw.Good κ w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hκ]
      with ω hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  have hle : killedDrivingFiltration hX ≤ drivingFiltration P hX := Ito.le_usualAugmentation _ P
  have hnull : ∀ t (N : Set Ω), MeasurableSet N → P N = 0 →
      MeasurableSet[drivingFiltration P hX t] N :=
    fun t N hN h0 => Ito.measurableSet_usualAugmentation_of_null hN h0 t
  have hVm := StageLaw.measurable_driveOf_V (W := W) hE.2.2.1 hE.2.2.2.1
  have hVsi : ∀ s i r, Measurable fun ω => (StageLaw.driveOf w W VL VR ζ ω).V s i r := fun s i r =>
    (measurable_pi_apply r).comp ((measurable_pi_apply i).comp ((measurable_pi_apply s).comp hVm))
  have hWr : ∀ r, Measurable fun ω => (StageLaw.driveOf w W VL VR ζ ω).W r := fun r =>
    (measurable_pi_apply r).comp (StageLaw.measurable_driveOf_W (VL := VL) (VR := VR) hE.2.1)
  refine ⟨?_, fun i => ?_, fun j => ?_⟩
  · exact StageLaw.adaptedBefore_congr
      (Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_W hX)) hnull hζm hWr
      (hgood.mono fun ω hω t ht => (hω.2.2 t ht).1)
  · exact StageLaw.adaptedBefore_congr
      (Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_VL hX i)) hnull hζm
      (fun t => hVsi .left i.val t) (hgood.mono fun ω hω t ht => (hω.2.2 t ht).2.1 i)
  · exact StageLaw.adaptedBefore_congr
      (Ito.adaptedBefore_mono hle (Coupling.adaptedBefore_killedDriving_VR hX j)) hnull hζm
      (fun t => hVsi .right j.val t) (hgood.mono fun ω hω t ht => (hω.2.2 t ht).2.2 j)

/-- **A time read off the past of the stage is a stopping time of the driving filtration.** -/
theorem isStoppingTime_of_past (hκ : 0 < κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ) {T : Ω → ℝ≥0} (hTm : Measurable T)
    (hT : ∀ t : ℝ≥0, ∃ D, PastMeasurable w t D ∧
      ∀ᵐ ω ∂P, (T ω ≤ t ↔ stageOfC w W VL VR ζ ω ∈ D)) :
    IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0) := by
  intro t
  obtain ⟨D, hD, hae⟩ := hT t
  obtain ⟨aW, aL, aR⟩ := adapted_stage hκ hC hX
  have h1 : MeasurableSet[drivingFiltration P hX t] (stageOfC w W VL VR ζ ⁻¹' D) :=
    measurableSet_of_past aW aL aR hD
  have e : {ω | (T ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = T ⁻¹' Iic t := by
    ext ω; exact WithTop.coe_le_coe
  rw [e]
  exact InteractingSLE.Restart.Aux54.measurableSet_usualAugmentation_of_ae_eq (hTm measurableSet_Iic)
    ((drivingFiltration P hX).le t _ h1) h1
    (hae.mono fun ω hω => propext hω)

/-- **The capped prefix-hit time of the stage is a stopping time**, on good stages. -/
theorem isStoppingTime_hitN (hκ : 0 < κ)
    (hC : IsOptionalHullCoupling κ w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h)
    (hX : IsMeasurableKilledDriving W VL VR ζ)
    (hgood : ∀ᵐ ω ∂P, stageOfC w W VL VR ζ ω ∈ GoodSt) {S : PrefixStop} (hS : S.Valid)
    (N : ℝ≥0) :
    IsStoppingTime (drivingFiltration P hX)
      fun ω => (hitN S N (stageOfC w W VL VR ζ ω) : WithTop ℝ≥0) := by
  refine isStoppingTime_of_past hκ hC hX ((measurable_hitN hS N).comp (measurable_stageOfC hC))
    fun t => ⟨if N ≤ t then univ else hitEv S t, ?_, ?_⟩
  · split_ifs
    · exact MeasurableSet.univ
    · exact past_hitEv hS w le_rfl
  · filter_upwards [hgood] with ω hω
    rw [hitN_le_iff hS hω]
    split_ifs with hN
    · simp [hN]
    · rw [mem_hitEv hω]
      simp [hN]

/-- The lifetime is a stopping time of the driving filtration. -/
theorem isStoppingTime_life (hX : IsMeasurableKilledDriving W VL VR ζ) :
    IsStoppingTime (drivingFiltration P hX) fun ω => (ζ ω : WithTop ℝ≥0) := by
  intro t
  have h1 : MeasurableSet[killedDrivingFiltration hX t] {ω | (t : ℝ≥0∞) < ζ ω} := by
    have := Coupling.adaptedBefore_killedDriving_W hX t univ MeasurableSet.univ
    simpa using this
  have h2 := Ito.le_usualAugmentation (killedDrivingFiltration hX) P t _ h1.compl
  have e : {ω | (ζ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | (t : ℝ≥0∞) < ζ ω}ᶜ := by
    ext ω
    exact (not_lt (a := (t : ℝ≥0∞)) (b := (ζ ω : ℝ≥0∞))).symm
  show MeasurableSet[drivingFiltration P hX t] {ω | (ζ ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
  rw [e]
  exact h2

/-- `{T < ζ}` is an event of the past at `T`. -/
theorem measurableSet_lt_life (hX : IsMeasurableKilledDriving W VL VR ζ) {T : Ω → ℝ≥0}
    (hT : IsStoppingTime (drivingFiltration P hX) fun ω => (T ω : WithTop ℝ≥0)) :
    MeasurableSet[hT.measurableSpace] {ω | (T ω : ℝ≥0∞) < ζ ω} := by
  have h := IsStoppingTime.measurableSet_stopping_time_le (isStoppingTime_life hX) hT
  have e : {ω | (T ω : ℝ≥0∞) < ζ ω} = {ω | (ζ ω : WithTop ℝ≥0) ≤ (T ω : WithTop ℝ≥0)}ᶜ := by
    ext ω
    exact (not_le (a := (ζ ω : ℝ≥0∞)) (b := (T ω : ℝ≥0∞))).symm
  rw [e]
  exact h.compl

end

end IGBlueprint.Lib.N4_6
