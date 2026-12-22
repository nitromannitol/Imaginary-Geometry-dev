import IGBlueprint.Lib.N4_1AdaptTime
import IGBlueprint.Lib.N4_1KernelMeas

/-! # Node 4.1, the adapted image: the closed driver

A driver that is adapted before its lifetime, continuous, and constant from the lifetime on, is
adapted at all times, the lifetime included (`measurable_closed`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Adapt

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The value at the lifetime, read from the values before it. -/
theorem lt_value_iff {w : ℝ≥0 → ℝ} (hw : Continuous w) {ζ : ℝ≥0} (hζ : 0 < ζ) {d : ℕ → ℝ≥0}
    (hd : DenseRange d) (c : ℝ) :
    c < w ζ ↔ ∃ n i : ℕ, d i < ζ ∧ ∀ j, d i ≤ d j → d j < ζ → c + 1 / ((n : ℝ) + 1) ≤ w (d j) := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 h)
    have hev : ∀ᶠ x in 𝓝 ζ, c + 1 / ((n : ℝ) + 1) < w x :=
      hw.continuousAt.eventually (lt_mem_nhds (by linarith))
    obtain ⟨r, hr, hrs⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, hζ⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hd.exists_between hr
    exact ⟨n, i, hi.2, fun j hij hj => (hrs ⟨hi.1.trans_le hij, hj.le⟩ : _ < _).le⟩
  · rintro ⟨n, i, hi, hall⟩
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
    refine lt_of_lt_of_le (lt_add_of_pos_right c hpos) ?_
    by_contra hlt
    have hev : ∀ᶠ x in 𝓝 ζ, w x < c + 1 / ((n : ℝ) + 1) :=
      hw.continuousAt.eventually (gt_mem_nhds (not_le.1 hlt))
    obtain ⟨r, hr, hrs⟩ := exists_Ioc_subset_of_mem_nhds hev ⟨0, hζ⟩
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hd.exists_between (max_lt hr hi)
    exact absurd (hrs ⟨(le_max_left _ _).trans_lt hj.1, hj.2.le⟩)
      (not_lt.2 (hall j ((le_max_right _ _).trans hj.1.le) hj.2))

theorem measurable_closed {F : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hW : InteractingSLE.AdaptedBefore F ζ W) {G : Set Ω} (hG : MeasurableSet[F 0] G)
    (hc : ∀ ω ∈ G, Continuous (W · ω)) (h0 : ∀ ω ∈ G, W 0 ω = 0)
    (hfr : ∀ ω ∈ G, ∀ t : ℝ≥0, ζ ω ≤ t → W t ω = W (ζ ω).toNNReal ω) (t : ℝ≥0) :
    Measurable[F t] (G.indicator (W t)) := by
  classical
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have hGt : MeasurableSet[F t] G := F.mono (zero_le (a := t)) _ hG
  have hlt : ∀ r ≤ t, MeasurableSet[F t] {ω | (r : ℝ≥0∞) < ζ ω} := fun r hr => by
    have h := F.mono hr _ (hW r univ MeasurableSet.univ)
    simpa using h
  have hW' : ∀ r ≤ t, ∀ A : Set ℝ, MeasurableSet A →
      MeasurableSet[F t] {ω | (r : ℝ≥0∞) < ζ ω ∧ W r ω ∈ A} := fun r hr A hA =>
    F.mono hr _ (hW r A hA)
  refine measurable_of_Ioi (mδ := F t) fun c => ?_
  set E₁ : Set Ω := {ω | ((t : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ W t ω ∈ Ioi c}
  set E₂ : Set Ω := {ω | ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω}ᶜ ∩ {_ω | c < 0}
  set E₃ : Set Ω := ⋃ n : ℕ, ⋃ i : ℕ, ⋃ _ : d i ≤ t, {ω | ((d i : ℝ≥0) : ℝ≥0∞) < ζ ω} ∩
    ⋂ j : ℕ, ⋂ _ : d i ≤ d j ∧ d j ≤ t, ({ω | ((d j : ℝ≥0) : ℝ≥0∞) < ζ ω}ᶜ ∪
      {ω | ((d j : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ W (d j) ω ∈ Ici (c + 1 / ((n : ℝ) + 1))})
  have e : (G.indicator (W t)) ⁻¹' Ioi c = (G ∩ (E₁ ∪ ({ω | ((t : ℝ≥0) : ℝ≥0∞) < ζ ω}ᶜ ∩
      (E₂ ∪ ({ω | ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω} ∩ E₃))))) ∪ (Gᶜ ∩ {_ω | c < 0}) := by
    ext ω
    by_cases hω : ω ∈ G
    · have hfin : ω ∈ (G ∩ (E₁ ∪ ({ω | ((t : ℝ≥0) : ℝ≥0∞) < ζ ω}ᶜ ∩
          (E₂ ∪ ({ω | ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω} ∩ E₃))))) ∪ (Gᶜ ∩ {_ω | c < 0}) ↔
          ω ∈ E₁ ∨ (ω ∉ {ω | ((t : ℝ≥0) : ℝ≥0∞) < ζ ω} ∧
            (ω ∈ E₂ ∨ (ω ∈ {ω | ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω} ∧ ω ∈ E₃))) := by
        simp only [mem_union, mem_inter_iff, mem_compl_iff, hω, true_and, not_true_eq_false,
          false_and, or_false]
      rw [hfin, mem_preimage, indicator_of_mem hω]
      by_cases htζ : ((t : ℝ≥0) : ℝ≥0∞) < ζ ω
      · constructor
        · exact fun h => Or.inl ⟨htζ, h⟩
        · rintro (h | h)
          · exact h.2
          · exact absurd htζ h.1
      · have hζt : ζ ω ≤ t := not_lt.1 htζ
        have hζ : ζ ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hζt
        obtain ⟨z, hz⟩ : ∃ z : ℝ≥0, ζ ω = z := ⟨(ζ ω).toNNReal, (ENNReal.coe_toNNReal hζ).symm⟩
        have hzt : z ≤ t := by rw [hz] at hζt; exact_mod_cast hζt
        rw [hfr ω hω t hζt, hz, ENNReal.toNNReal_coe]
        rcases eq_or_lt_of_le (zero_le (a := z)) with hz0 | hz0
        · rw [← hz0, h0 ω hω]
          constructor
          · intro h
            refine Or.inr ⟨htζ, Or.inl ⟨?_, h⟩⟩
            show ¬ (((0 : ℝ≥0) : ℝ≥0∞) < ζ ω)
            rw [hz, ← hz0]
            exact lt_irrefl _
          · rintro (h | ⟨-, h | h⟩)
            · exact absurd h.1 htζ
            · exact h.2
            · have h1 : ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := h.1
              rw [hz, ← hz0] at h1
              exact absurd h1 (lt_irrefl _)
        · have key := lt_value_iff (hc ω hω) hz0 hd c
          show c < W z ω ↔ _
          rw [key]
          constructor
          · rintro ⟨n, i, hi, hall⟩
            refine Or.inr ⟨htζ, Or.inr ⟨by rw [mem_ofPred_eq, hz]; exact_mod_cast hz0, ?_⟩⟩
            refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hi.le.trans hzt, ?_, ?_⟩⟩⟩
            · rw [mem_ofPred_eq, hz]; exact_mod_cast hi
            · refine mem_iInter.2 fun j => mem_iInter.2 fun hj => ?_
              by_cases hjz : d j < z
              · exact Or.inr ⟨by rw [hz]; exact_mod_cast hjz, hall j hj.1 hjz⟩
              · refine Or.inl ?_
                show ¬ (((d j : ℝ≥0) : ℝ≥0∞) < ζ ω)
                rw [hz]
                exact_mod_cast hjz
          · rintro (h | ⟨-, h | ⟨-, h⟩⟩)
            · exact absurd h.1 htζ
            · refine absurd ?_ h.1
              rw [mem_ofPred_eq, hz]; exact_mod_cast hz0
            · obtain ⟨n, h⟩ := mem_iUnion.1 h
              obtain ⟨i, h⟩ := mem_iUnion.1 h
              obtain ⟨hit, hi, h⟩ := mem_iUnion.1 h
              rw [mem_ofPred_eq, hz] at hi
              refine ⟨n, i, by exact_mod_cast hi, fun j hij hj => ?_⟩
              rcases mem_iInter.1 (mem_iInter.1 h j) ⟨hij, hj.le.trans hzt⟩ with h' | h'
              · refine absurd ?_ h'
                rw [mem_ofPred_eq, hz]; exact_mod_cast hj
              · exact h'.2
    · simp [hω]
  rw [e]
  refine MeasurableSet.union (hGt.inter ((hW' t le_rfl _ measurableSet_Ioi).union
    ((hlt t le_rfl).compl.inter (((hlt 0 (zero_le (a := t))).compl.inter (MeasurableSet.const _)).union
      ((hlt 0 (zero_le (a := t))).inter ?_))))) (hGt.compl.inter (MeasurableSet.const _))
  refine MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
    (hlt _ hi).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_)
  exact (hlt _ hj.2).compl.union (hW' _ hj.2 _ measurableSet_Ici)

end IGBlueprint.Lib.N4_1Adapt
