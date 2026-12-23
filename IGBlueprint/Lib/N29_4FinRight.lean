import IGBlueprint.Lib.N29_4FinVer

/-! # Node 29.4: the driver observed at right ends is adapted -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N29_4Fin

open InteractingSLE InteractingSLE.Restart InteractingSLE.Ito
local notation "QH" => QuantumZipper.H

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → HalfPath} {w : Word} {G : Set Ω} {Y : Ω → ℝ≥0 → ℝ} {ω : Ω} {t : ℝ≥0}
  {a : HalfPath}

/-- The last time at a capacity level. -/
def lastT (a : HalfPath) (u : ℝ≥0) : ℝ≥0 := sSup {s | a.cap s ≤ u}

theorem lastT_spec (ha : a.valid) {u : ℝ≥0} (hu : u < a.cap t) : lastT a u ≤ t ∧ a.lastAt u (lastT a u) := by
  set A := {s | a.cap s ≤ u} with hA
  have hAc : IsClosed A := isClosed_le (cap_cont ha) continuous_const
  have hb : ∀ s ∈ A, s ≤ t := fun s hs => by
    by_contra h
    exact absurd (cap_mono ha (not_le.1 h).le) (not_le.2 (lt_of_le_of_lt hs hu))
  have hbd : BddAbove A := ⟨t, hb⟩
  obtain ⟨r, hr, hru⟩ := exists_time ha (T := t) (u := (u : ℝ)) ⟨NNReal.coe_nonneg _, by exact_mod_cast hu.le⟩
  have hru' : a.cap r = u := by exact_mod_cast hru.symm
  have hrA : r ∈ A := hru'.le
  have hmem : sSup A ∈ A := hAc.csSup_mem ⟨r, hrA⟩ hbd
  refine ⟨hb _ hmem, le_antisymm hmem ?_, fun v hv => ?_⟩
  · have h1 : a.cap r ≤ a.cap (sSup A) := cap_mono ha (le_csSup hbd hrA)
    rwa [hru'] at h1
  · by_contra h
    exact absurd (le_csSup hbd (show v ∈ A from not_lt.1 h)) (not_le.2 hv)

theorem lastAt_unique {u s s' : ℝ≥0} (h : a.lastAt u s) (h' : a.lastAt u s') : s = s' := by
  rcases lt_trichotomy s s' with h1 | h1 | h1
  · exact absurd (h.2 s' h1) (by rw [h'.1]; exact lt_irrefl _)
  · exact h1
  · exact absurd (h'.2 s h1) (by rw [h.1]; exact lt_irrefl _)

/-- **The right-end driver is adapted**, up to null sets. -/
theorem ver_right (hX : ∀ᵐ ω ∂P, (X ω).valid) (hA : ∀ t, Measurable[F t] fun ω => (X ω).η t)
    (hY : ∀ᵐ ω ∂P, (X ω).capContinuous (Y ω)) (h0 : ∀ᵐ ω ∂P, Y ω 0 = 0)
    (hK : ∀ u t : ℝ≥0, ∀ B, MeasurableSet B →
      Known P (F t) {x | ∃ s ≤ t, (X x).lastAt u s ∧ Y x s ∈ B}) (t : ℝ≥0) :
    Ver P F t fun ω => Y ω t := by
  set Z : ℕ → Ω → ℝ := fun n ω =>
    if 0 < (X ω).cap t then Y ω (lastT (X ω) (StageLaw.dB n ((X ω).cap t))) else 0 with hZ
  obtain ⟨κ, hκm, hκ⟩ := ver_cap hX hA t
  refine Ver.lim (f := Z) (fun n => ver_of_sets fun c => ?_) ?_
  · choose K hK1 hK2 using fun j : ℕ => hK ((j : ℝ≥0) / 2 ^ n) t (Iio (c : ℝ)) measurableSet_Iio
    have hκ' : Measurable[nullAugmented F P t] fun ω => (κ ω).toNNReal := hκm.real_toNNReal
    have hC : MeasurableSet[nullAugmented F P t] {ω | 0 < (κ ω).toNNReal} := hκ' measurableSet_Ioi
    refine ⟨({ω | 0 < (κ ω).toNNReal} ∩ ⋃ j : ℕ, {ω | StageLaw.dIdx n (κ ω).toNNReal = j} ∩ K j) ∪
      ({ω | 0 < (κ ω).toNNReal}ᶜ ∩ {_ω | (0 : ℝ) < c}), ?_, ?_⟩
    · refine (hC.inter (MeasurableSet.iUnion fun j => ?_)).union (hC.compl.inter (MeasurableSet.const _))
      refine MeasurableSet.inter ?_ (le_nullAugmented F P t _ (hK1 j))
      exact ((StageLaw.measurable_dIdx n).comp hκ') (measurableSet_singleton j)
    · filter_upwards [hκ, ae_all_iff.2 hK2, hX] with ω h1 h2 ha
      have h3 : (κ ω).toNNReal = (X ω).cap t := by rw [← h1, Real.toNNReal_coe]
      simp only [mem_union, mem_inter_iff, mem_iUnion, mem_ofPred_eq, mem_compl_iff, h3, hZ]
      by_cases hc : 0 < (X ω).cap t
      · simp only [hc, if_true, true_and, not_true, false_and, or_false]
        obtain ⟨h4, h5⟩ := lastT_spec ha (StageLaw.dB_lt hc n)
        have h6 := h2 (StageLaw.dIdx n ((X ω).cap t))
        constructor
        · intro h7
          exact ⟨_, rfl, h6.1 ⟨_, h4, h5, h7⟩⟩
        · rintro ⟨j, rfl, h7⟩
          obtain ⟨s, -, h8, h9⟩ := h6.2 h7
          rw [lastAt_unique h5 h8]; exact h9
      · simp [hc]
  · filter_upwards [hX, hY, h0] with ω ha ⟨g, hg, hgY⟩ h1
    by_cases hc : 0 < (X ω).cap t
    · simp only [hZ, hc, if_true]
      have h2 : ∀ n, Y ω (lastT (X ω) (StageLaw.dB n ((X ω).cap t))) = g (StageLaw.dB n ((X ω).cap t)) := fun n => by
        rw [hgY, Function.comp_apply, (lastT_spec ha (StageLaw.dB_lt hc n)).2.1]
      simp only [h2]
      have h3 : Y ω t = g ((X ω).cap t) := by rw [hgY, Function.comp_apply]
      rw [h3]
      refine (hg _ ⟨t, rfl⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(StageLaw.tendsto_dB hc).mono_right nhdsWithin_le_nhds, Eventually.of_forall fun n => ?_⟩)
      exact ⟨_, (lastT_spec ha (StageLaw.dB_lt hc n)).2.1⟩
    · simp only [hZ, hc, if_false]
      have h2 : (X ω).cap t = (X ω).cap 0 := by
        rw [cap_zero ha]; exact le_antisymm (not_lt.1 hc) zero_le
      have h3 : Y ω t = 0 := by rw [← h1, hgY, Function.comp_apply, Function.comp_apply, h2]
      rw [h3]; exact tendsto_const_nhds

end IGBlueprint.Lib.N29_4Fin
