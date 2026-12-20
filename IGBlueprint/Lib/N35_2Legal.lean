import IGBlueprint.DiskWindow
import IGBlueprint.Lib.N21_1PairCoincidence
import IGBlueprint.Lib.N21_1PairCodeKilling
import IGBlueprint.Lib.N21_1PairValidity

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N21_1Pair

/-- Each exposed initial or terminal group at a later cut is an initial
or terminal group of the original cut order, including all initially
coincident labels. Hence all exposed partial sums retain legality. -/
theorem legal_atCut {q μ : ℝ} {a : CircleWord} (ha : a.legal) {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) {t : ℝ≥0} (ht : (t:ℝ≥0∞) ≤ r.life) :
    (r.atCut a t).legal := by
  have ho := (hs.2 t ht).1
  have hm := (ordered_cut_iff a r t).1 ho
  refine ⟨ho,fun x hx => ?_⟩
  constructor
  · rw [←Equiv.sum_comp (cutLabel r a t)]
    simp only [Function.comp_apply,cutLabel_gap,cutLabel_ρ]
    let G := univ.filter (fun i : a.Idx => r.gap a i t ≤ x)
    by_cases hG : G.Nonempty
    · let j := G.max' hG
      have hj : r.gap a j t ≤ x := (mem_filter.1 (G.max'_mem hG)).2
      have hiff (i : a.Idx) : r.gap a i t ≤ x ↔ a.gap i ≤ a.gap j := by
        constructor
        · intro hi
          exact ha.1.1 (G.le_max' i (mem_filter.2 ⟨mem_univ _,hi⟩))
        · intro hi
          rcases le_total i j with hij|hji
          · exact (hm.1 hij).trans hj
          · have he := radial_same_gap_persist hs (le_antisymm hi (ha.1.1 hji)) t ht
            exact he.le.trans hj
      simp_rw [hiff]
      exact (ha.2 (a.gap j) (ha.1.2 j)).1
    · have he (i : a.Idx) : ¬ r.gap a i t ≤ x := fun hi => hG ⟨i,mem_filter.2 ⟨mem_univ _,hi⟩⟩
      simp [he]
  · rw [←Equiv.sum_comp (cutLabel r a t)]
    simp only [Function.comp_apply,cutLabel_gap,cutLabel_ρ]
    let G := univ.filter (fun i : a.Idx => x ≤ r.gap a i t)
    by_cases hG : G.Nonempty
    · let j := G.min' hG
      have hj : x ≤ r.gap a j t := (mem_filter.1 (G.min'_mem hG)).2
      have hiff (i : a.Idx) : x ≤ r.gap a i t ↔ a.gap j ≤ a.gap i := by
        constructor
        · intro hi
          exact ha.1.1 (G.min'_le i (mem_filter.2 ⟨mem_univ _,hi⟩))
        · intro hi
          rcases le_total j i with hji|hij
          · exact hj.trans (hm.1 hji)
          · have he := radial_same_gap_persist hs (le_antisymm hi (ha.1.1 hij)) t ht
            exact hj.trans he.le
      simp_rw [hiff]
      exact (ha.2 (a.gap j) (ha.1.2 j)).2
    · have he (i : a.Idx) : ¬ x ≤ r.gap a i t := fun hi => hG ⟨i,mem_filter.2 ⟨mem_univ _,hi⟩⟩
      simp [he]

/-- A legal circular word never meets its killing threshold. -/
theorem legal_not_killed {a : CircleWord} (ha : a.legal) : ¬ a.killed := by
  have h0 := (ha.2 0 ⟨le_rfl,by unfold fullTurn; positivity⟩).1
  have h1 := (ha.2 fullTurn ⟨by unfold fullTurn; positivity,le_rfl⟩).2
  unfold CircleWord.killed CircleWord.atGap
  have h0' (i : a.Idx) : a.gap i ≤ 0 ↔ a.gap i = 0 :=
    ⟨fun h => le_antisymm h (ha.1.2 i).1,fun h => h.le⟩
  have h1' (i : a.Idx) : fullTurn ≤ a.gap i ↔ a.gap i = 2*π :=
    ⟨fun h => le_antisymm (ha.1.2 i).2 h,fun h => h.ge⟩
  simp_rw [h0'] at h0
  simp_rw [h1'] at h1
  exact not_or_intro (not_le.2 h0) (not_le.2 h1)

/-- Finite-time killing contradicts the legal cut word at the terminal
instant, which is included in the integrated SDE. -/
theorem life_top_of_legal {q μ : ℝ} {a : CircleWord} (ha : a.legal) {r : Radial} {B : Angle}
    (hs : r.solves q μ a B) : r.life = ⊤ := by
  by_contra h
  have ht : (r.life.toNNReal : ℝ≥0∞) = r.life := ENNReal.coe_toNNReal h
  exact legal_not_killed (legal_atCut ha hs ht.le) ((hs.2 r.life.toNNReal ht.le).2.1.2 ht)

/-- The chosen radial law has infinite lifetime and valid geometry. -/
theorem legal_radial_global {q μ : ℝ} (hq : 0 < q) {a : CircleWord} (ha : a.legal) :
    ∀ᵐ r ∂radial q μ a, r.life = ⊤ ∧ r.valid := by
  obtain ⟨ν,hν,_⟩ := existsUnique_radialLaw_all (μ := μ) hq ha.1
  have h := Classical.epsilon_spec (show ∃ ν, RadialLaw q μ a ν from ⟨ν,hν⟩)
  obtain ⟨e,F,X,B,hS,hL⟩ := h
  have htop : ∀ᵐ r ∂radial q μ a, r.life = ⊤ := by
    change ∀ᵐ r ∂Classical.epsilon (RadialLaw q μ a), r.life ∈ ({⊤} : Set ℝ≥0∞)
    rw [←hL.2,ae_map_iff hL.1 (IGBlueprint.Lib.OneUnique.measurable_life (measurableSet_singleton ⊤))]
    exact hS.2.2.2.2.mono fun _ hx => mem_singleton_iff.2 (life_top_of_legal ha hx)
  filter_upwards [htop,ae_radial_valid_all hq ha.1] with r htop hv
  exact ⟨htop,hv.1⟩

end IGBlueprint.Lib.N35_2
