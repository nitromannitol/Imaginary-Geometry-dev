import IGBlueprint.Lib.N37_3AeStop
import InteractingSLE.Spec.Supplement.LPTrace

/-!
# Node 37.3, item 5: a record stop is a stopping time of the driving filtration

The history of a stage at time `t` (its trace up to `t` and its lifetime if it ended by `t`) is,
almost surely, a measurable function of the driver killed at the lifetime and read up to `t`:
* `lifeAt`, `killAt`: the lifetime seen at `t` and the killed driver frozen at `t`; both are
  measurable for the killed driving σ-algebra at `t` (`measurable_lifeAt`, `measurable_killAt`);
* `histRead`: Leo's Borel trace of a driving history (`LP.drivingTrace`) read up to `t`;
* `history_eq_histRead`: for a generated stage with continuous driver from `0`, the history at `t`
  is `histRead t` of the killed reading;
* `measurableSet_aug_of_ae`: the usual augmentation contains every measurable set a.e. equal to a
  set of the filtration;
* **`isStoppingTime_of_recordStop`**: a measurable record stop of the law of the stage is a stopping
  time of the driving filtration.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N37_3

/-! ### Reading the history from the killed driver -/

/-- The lifetime seen at time `t`: the lifetime if it is at most `t`, otherwise `∞`. -/
def lifeAt (t : ℝ≥0) (ζ : ℝ≥0∞) : ℝ≥0∞ := if ζ ≤ t then ζ else ⊤

/-- The driver killed at the lifetime and frozen after `t`. -/
def killAt (t : ℝ≥0) (ζ : ℝ≥0∞) (w : ℝ≥0 → ℝ) : ℝ≥0 → ℝ :=
  fun u => if ((min u t : ℝ≥0) : ℝ≥0∞) < ζ then w (min u t) else 0

/-- The history at time `t` read from a recorded driving history. -/
def histRead (t : ℝ≥0) (p : ℝ≥0∞ × (ℝ≥0 → ℝ)) : (ℝ≥0 → ℂ) × ℝ≥0∞ :=
  (fun s => (InteractingSLE.LP.drivingTrace p).2 (min t s), p.1)

theorem measurable_histRead (t : ℝ≥0) : Measurable (histRead t) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun s => ?_) measurable_fst
  exact (measurable_pi_apply (min t s)).comp
    (measurable_snd.comp InteractingSLE.LP.measurable_drivingTrace)

/-- **The history at `t` of a generated stage is read from its killed driver.** -/
theorem history_eq_histRead {a : Stage}
    (hc : ContinuousOn (fun u => a.W u) {s | (s : ℝ≥0∞) < a.life}) (h0 : a.W 0 = 0)
    (hg : a.generated) (t : ℝ≥0) :
    RootData.history a t = histRead t (lifeAt t a.life, killAt t a.life a.W) := by
  unfold RootData.history histRead lifeAt
  by_cases hζ : a.life ≤ (t : ℝ≥0∞)
  · rw [if_pos hζ]
    have hd := InteractingSLE.LP.drivingTrace_eq (w' := killAt t a.life a.W) hg.1 hc h0
      (fun s hs => by
        have hst : s ≤ t := by exact_mod_cast (hs.le.trans hζ)
        unfold killAt
        rw [min_eq_left hst, if_pos hs])
    rw [hd]
    refine Prod.ext (funext fun s => ?_) rfl
    simp only [Function.comp_apply]
    by_cases hs : ((min t s : ℝ≥0) : ℝ≥0∞) ≤ a.life
    · rw [min_eq_left hs, ENNReal.toNNReal_coe]
    · have hs' : a.life ≤ ((min t s : ℝ≥0) : ℝ≥0∞) := le_of_not_ge hs
      rw [min_eq_right hs', hg.2.2.1 _ hs']
  · rw [if_neg hζ]
    refine Prod.ext (funext fun s => ?_) rfl
    simp only [Function.comp_apply, InteractingSLE.LP.drivingTrace]
    rw [if_pos ENNReal.coe_lt_top]
    have hlt : ((min t s : ℝ≥0) : ℝ≥0∞) < a.life :=
      lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left t s)) (not_le.1 hζ)
    rw [InteractingSLE.LP.traceAt_congr (w' := a.W) fun r hr => ?_]
    · exact (InteractingSLE.LP.traceAt_eq_of_isGeneratingTrace hg.1 hc h0 hlt).symm
    · unfold killAt
      have hrt : r ≤ t := hr.trans (min_le_left _ _)
      rw [min_eq_left hrt, if_pos (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) hlt)]

/-! ### Measurability for the killed driving σ-algebra -/

section Meas

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {nL nR : ℕ}
  {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

theorem measurableSet_lt_life_inter {r t : ℝ≥0} (hr : r ≤ t) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet[InteractingSLE.killedDrivingSigma W VL VR ζ t]
      {ω | (r : ℝ≥0∞) < ζ ω ∧ W r ω ∈ B} :=
  MeasurableSpace.measurableSet_generateFrom ⟨r, hr, B ×ˢ univ, hB.prod MeasurableSet.univ, by
    ext ω
    simp⟩

theorem measurableSet_lt_life {r t : ℝ≥0} (hr : r ≤ t) :
    MeasurableSet[InteractingSLE.killedDrivingSigma W VL VR ζ t] {ω | (r : ℝ≥0∞) < ζ ω} := by
  have h := measurableSet_lt_life_inter (W := W) (VL := VL) (VR := VR) (ζ := ζ) hr
    MeasurableSet.univ
  simpa using h

theorem measurable_killAt (t : ℝ≥0) :
    Measurable[InteractingSLE.killedDrivingSigma W VL VR ζ t]
      fun ω => killAt t (ζ ω) (fun u => W u ω) := by
  refine @measurable_pi_iff Ω ℝ≥0 (fun _ => ℝ) (InteractingSLE.killedDrivingSigma W VL VR ζ t) _ _
    |>.2 fun u => ?_
  intro B hB
  set r := min u t
  have hr : r ≤ t := min_le_right _ _
  have e : (fun ω => killAt t (ζ ω) (fun u => W u ω) u) ⁻¹' B =
      {ω | (r : ℝ≥0∞) < ζ ω ∧ W r ω ∈ B} ∪ ({ω | (r : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | (0 : ℝ) ∈ B}) := by
    ext ω
    show (if ((r : ℝ≥0) : ℝ≥0∞) < ζ ω then W r ω else 0) ∈ B ↔ _
    by_cases h : ((r : ℝ≥0) : ℝ≥0∞) < ζ ω
    · rw [if_pos h]
      exact ⟨fun hb => Or.inl ⟨h, hb⟩, fun hh => hh.elim (fun h2 => h2.2) (fun h2 => absurd h h2.1)⟩
    · rw [if_neg h]
      exact ⟨fun hb => Or.inr ⟨h, hb⟩, fun hh => hh.elim (fun h2 => absurd h2.1 h) (fun h2 => h2.2)⟩
  rw [e]
  exact (measurableSet_lt_life_inter hr hB).union
    ((measurableSet_lt_life hr).compl.inter (MeasurableSet.const _))

theorem measurable_lifeAt (t : ℝ≥0) :
    Measurable[InteractingSLE.killedDrivingSigma W VL VR ζ t] fun ω => lifeAt t (ζ ω) := by
  refine measurable_of_Ioi (mδ := InteractingSLE.killedDrivingSigma W VL VR ζ t) fun x => ?_
  by_cases hx : x < (t : ℝ≥0∞)
  · have e : (fun ω => lifeAt t (ζ ω)) ⁻¹' Ioi x = ⋃ q : ℚ, ⋃ (_ : x < (Real.toNNReal q : ℝ≥0∞) ∧
        Real.toNNReal q ≤ t), {ω | ((Real.toNNReal q : ℝ≥0) : ℝ≥0∞) < ζ ω} := by
      ext ω
      simp only [lifeAt, mem_preimage, mem_Ioi, mem_iUnion, mem_setOf_eq, exists_prop]
      constructor
      · intro h
        have hxζ : x < ζ ω := by
          split_ifs at h with hζ
          · exact h
          · exact lt_of_lt_of_le hx (le_of_lt (not_le.1 hζ))
        obtain ⟨q, -, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_min hxζ hx)
        exact ⟨q, ⟨hq1, by exact_mod_cast (hq2.trans_le (min_le_right _ _)).le⟩,
          hq2.trans_le (min_le_left _ _)⟩
      · rintro ⟨q, ⟨hq1, -⟩, hq2⟩
        split_ifs with hζ
        · exact hq1.trans hq2
        · exact lt_of_lt_of_le hx le_top |>.trans_le le_rfl
    rw [e]
    exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun hq => measurableSet_lt_life hq.2
  · have e : (fun ω => lifeAt t (ζ ω)) ⁻¹' Ioi x =
        {ω | (t : ℝ≥0∞) < ζ ω} ∩ {_ω | x ≠ ⊤} := by
      ext ω
      simp only [lifeAt, mem_preimage, mem_Ioi, mem_inter_iff, mem_setOf_eq]
      split_ifs with hζ
      · constructor
        · intro h
          exact absurd (h.trans_le hζ) hx
        · rintro ⟨h, -⟩
          exact absurd hζ (not_le.2 h)
      · exact ⟨fun h => ⟨not_le.1 hζ, h.ne_top⟩, fun h => lt_top_iff_ne_top.2 h.2⟩
    rw [e]
    exact (measurableSet_lt_life le_rfl).inter (MeasurableSet.const _)

end Meas

/-! ### The record stop -/

section Stop

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The usual augmentation contains every measurable set a.e. equal to a set of the filtration. -/
theorem measurableSet_aug_of_ae {F : Filtration ℝ≥0 mΩ} {t : ℝ≥0} {A E : Set Ω}
    (hA : MeasurableSet A) (hE : MeasurableSet[F t] E) (hAE : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ E) :
    MeasurableSet[InteractingSLE.usualAugmentation F P t] A := by
  set N := toMeasurable P {ω | ¬ (ω ∈ A ↔ ω ∈ E)}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hAE
  have e : A = (E ∩ Nᶜ) ∪ (A ∩ N) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp [hω]
    · have : ω ∈ A ↔ ω ∈ E := by
        by_contra hc
        exact hω (subset_toMeasurable _ _ hc)
      simp [hω, this]
  rw [e]
  refine MeasurableSet.union (MeasurableSet.inter ?_ ?_) ?_
  · exact InteractingSLE.Ito.le_usualAugmentation F P t _ hE
  · exact (InteractingSLE.Ito.measurableSet_usualAugmentation_of_null hNm hN0 t).compl
  · exact InteractingSLE.Ito.measurableSet_usualAugmentation_of_null (hA.inter hNm)
      (measure_mono_null inter_subset_right hN0) t

variable {nL nR : ℕ} {X : Ω → Stage} {VL : Fin nL → ℝ≥0 → Ω → ℝ} {VR : Fin nR → ℝ≥0 → Ω → ℝ}

/-- **Item 5: a record stop of the stage law is a stopping time of the driving filtration.** -/
theorem isStoppingTime_of_recordStop (hXm : Measurable X)
    (hX : InteractingSLE.IsMeasurableKilledDriving (fun t ω => (X ω).W t) VL VR
      (fun ω => (X ω).life))
    (hgood : ∀ᵐ ω ∂P, Continuous (X ω).W ∧ (X ω).W 0 = 0 ∧ (X ω).generated)
    {S : Stage → ℝ≥0} (hSm : Measurable S) (hS : RecordStop (P.map X) RootData.history S) :
    IsStoppingTime (InteractingSLE.drivingFiltration P hX)
      fun ω => ((S (X ω) : ℝ≥0) : WithTop ℝ≥0) := by
  intro t
  obtain ⟨B, hB, hSB⟩ := hS.2 t
  obtain ⟨C, hC, rfl⟩ := MeasurableSpace.measurableSet_comap.1 hB
  have hSB' := ae_of_ae_map hXm.aemeasurable hSB
  have hread : Measurable[InteractingSLE.killedDrivingFiltration hX t]
      fun ω => histRead t (lifeAt t (X ω).life, killAt t (X ω).life (X ω).W) :=
    (measurable_histRead t).comp ((measurable_lifeAt t).prodMk (measurable_killAt t))
  have hA : MeasurableSet {ω | ((S (X ω) : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} := by
    have e : {ω | ((S (X ω) : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = {ω | S (X ω) ≤ t} := by
      ext ω
      exact WithTop.coe_le_coe
    rw [e]
    exact measurableSet_le (hSm.comp hXm) measurable_const
  refine measurableSet_aug_of_ae hA (hread hC) ?_
  filter_upwards [hSB', hgood] with ω h1 h2
  obtain ⟨hc, h0, hg⟩ := h2
  have hh := history_eq_histRead (a := X ω) hc.continuousOn h0 hg t
  show ((S (X ω) : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔
    histRead t (lifeAt t (X ω).life, killAt t (X ω).life (X ω).W) ∈ C
  rw [WithTop.coe_le_coe, ← hh]
  exact h1

end Stop

end IGBlueprint.Lib.N37_3
