import IGBlueprint.Lib.N42_1FinCore

/-!
# Node 42.1: the record of a coupled stage at a stop knows the driving filtration before the stop
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {w : Word} {X : Ω → Stage}

/-- The completed σ-algebra of the record of `X` at the time `S`. -/
abbrev coreInfo (P : Measure Ω) (X : Ω → Stage) (S : Ω → ℝ≥0∞) : MeasurableSpace Ω :=
  readSigma P fun ω => core (X ω) (S ω)

/-- The driving values read at a time. -/
def drvVal (w : Word) (t : ℝ≥0) (a : Stage) :
    ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ) :=
  (a.W t, fun i => a.V .left i.val t, fun i => a.V .right i.val t)

theorem measurable_drvVal (w : Word) (t : ℝ≥0) : Measurable (drvVal w t) :=
  (N37_3Stage.measurable_W_at t).prodMk ((measurable_pi_iff.2 fun _ => N37_3Stage.measurable_V_at _ _ t).prodMk
    (measurable_pi_iff.2 fun _ => N37_3Stage.measurable_V_at _ _ t))

theorem drvVal_cutStage {a : Stage} {s : ℝ≥0∞} {t : ℝ≥0} (h : (t : ℝ≥0∞) ≤ s) :
    drvVal w t (cutStage a s) = drvVal w t a := by
  simp only [drvVal, cutStage_W, cutStage_V, cutT_of_lt h]

theorem cut_nullAugmented (hXm : Measurable X) (r : RecordedDrive w X) {S : Ω → ℝ≥0∞}
    (hSm : Measurable S) (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life) {u : ℝ≥0} {E : Set Ω}
    (hE : MeasurableSet[Ito.nullAugmented (killedDrivingFiltration r) P u] E) :
    MeasurableSet[coreInfo P X S] (E ∩ {ω | (u : ℝ≥0∞) < S ω}) := by
  have hSu : MeasurableSet {ω | (u : ℝ≥0∞) < S ω} := measurableSet_lt measurable_const hSm
  have hSuk : MeasurableSet[coreInfo P X S] {ω | (u : ℝ≥0∞) < S ω} := by
    refine mem_readSigma.2 ⟨hSu, _, ⟨{p | (u : ℝ≥0∞) < p.1.life}, ?_, rfl⟩, ?_⟩
    · exact measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_fst)
    · filter_upwards [hSl] with ω hω
      show _ ↔ (u : ℝ≥0∞) < (cutStage (X ω) (S ω)).life
      rw [cutStage_life hω]
  have hE' : MeasurableSet[MeasurableSpace.generateFrom
      ({E | ∃ r ≤ u, ∃ A : Set (ℝ × (Fin w.left.length → ℝ) × (Fin w.right.length → ℝ)), MeasurableSet A ∧
        E = {ω | (r : ℝ≥0∞) < (X ω).life ∧ drvVal w r (X ω) ∈ A}} ∪
        {s | MeasurableSet s ∧ P s = 0})] E := by
    rw [← MeasurableSpace.generateFrom_sup_generateFrom]
    exact hE
  refine MeasurableSpace.generateFrom_induction _
    (fun E _ => MeasurableSet[coreInfo P X S] (E ∩ {ω | (u : ℝ≥0∞) < S ω})) ?_ ?_ ?_ ?_ E hE'
  · rintro E (⟨v, hv, A, hA, rfl⟩ | ⟨hEm, hE0⟩) -
    · refine mem_readSigma.2 ⟨?_, _, ⟨{p | (u : ℝ≥0∞) < p.1.life ∧ drvVal w v p.1 ∈ A}, ?_, rfl⟩, ?_⟩
      · exact ((measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp hXm)).inter
          ((measurable_drvVal w v).comp hXm hA)).inter hSu
      · exact (measurableSet_lt measurable_const (PathMeasurable.measurable_life.comp measurable_fst)).inter
          ((measurable_drvVal w v).comp measurable_fst hA)
      · filter_upwards [hSl] with ω hω
        show _ ↔ (u : ℝ≥0∞) < (cutStage (X ω) (S ω)).life ∧ drvVal w v (cutStage (X ω) (S ω)) ∈ A
        rw [cutStage_life hω]
        simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h3, ?_⟩
          rwa [drvVal_cutStage ((ENNReal.coe_le_coe.2 hv).trans h3.le)]
        · rintro ⟨h3, h2⟩
          rw [drvVal_cutStage ((ENNReal.coe_le_coe.2 hv).trans h3.le)] at h2
          exact ⟨⟨(lt_of_le_of_lt (ENNReal.coe_le_coe.2 hv) h3).trans_le hω, h2⟩, h3⟩
    · exact readSigma_null _ (hEm.inter hSu) (measure_mono_null inter_subset_left hE0)
  · rw [empty_inter]; exact @MeasurableSet.empty Ω (coreInfo P X S)
  · intro t _ ht
    have e : tᶜ ∩ {ω | (u : ℝ≥0∞) < S ω} = {ω | (u : ℝ≥0∞) < S ω} \ (t ∩ {ω | (u : ℝ≥0∞) < S ω}) := by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
    rw [e]; exact hSuk.diff ht
  · intro f _ hf
    rw [iUnion_inter]; exact MeasurableSet.iUnion hf

/-- **The record at a stop knows the driving filtration strictly before the stop.** -/
theorem knows_core (hXm : Measurable X) (r : RecordedDrive w X) {S : Ω → ℝ≥0∞}
    (hSm : Measurable S) (hSl : ∀ᵐ ω ∂P, S ω ≤ (X ω).life) :
    Knows P (driveInfo P w X r) S (coreInfo P X S) where
  le := readSigma_le _
  null := readSigma_null
  stop := by
    refine measurable_readSigma_of (f := fun p : Stage × Bool => p.1.life)
      (PathMeasurable.measurable_life.comp measurable_fst) hSm ?_
    filter_upwards [hSl] with ω hω
    exact (cutStage_life hω).symm
  cut d E hE := by
    have h1 : ∀ n : ℕ, d < d + 1 / ((n : ℝ≥0) + 1) := fun n =>
      lt_add_of_pos_right _ (by positivity)
    have e : E ∩ {ω | (d : ℝ≥0∞) < S ω} =
        ⋃ n : ℕ, E ∩ {ω | ((d + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ≥0∞) < S ω} := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_and_left]
      refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
      · obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
        have hc1' : d < c := ENNReal.coe_lt_coe.1 hc1
        have h2 : Tendsto (fun n : ℕ => d + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (d + 0)) :=
          tendsto_const_nhds.add (NNReal.tendsto_coe.1 (by
            simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        rw [add_zero] at h2
        obtain ⟨n, hn⟩ := (h2.eventually_lt_const hc1').exists
        exact ⟨n, (ENNReal.coe_lt_coe.2 hn).trans hc2⟩
      · rintro ⟨n, hn⟩
        exact (ENNReal.coe_lt_coe.2 (h1 n)).trans hn
    rw [e]
    refine MeasurableSet.iUnion fun n => cut_nullAugmented hXm r hSm hSl ?_
    have h3 : MeasurableSet[usualAugmentation (killedDrivingFiltration r) P d] E := hE
    rw [Ito.usualAugmentation_apply] at h3
    have h4 := (MeasurableSpace.measurableSet_iInf.1 h3) (d + 1 / ((n : ℝ≥0) + 1))
    exact (MeasurableSpace.measurableSet_iInf.1 h4) (h1 n)

end IGBlueprint.Lib.N42_1Fin
