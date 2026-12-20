import IGBlueprint.Lib.N21_1PairRest

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The frozen SDE supplies the complete initial state for any word. -/
theorem radial_initial_state {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hB₀ : B 0 = 0) :
    R.W 0 = a.w ∧ ∀ i : a.Idx, R.V i.val 0 = a.v i := by
  have he := hs.2 0 (by simp)
  constructor
  · simpa [hB₀,cotInt] using he.2.2.2
  · intro i
    simpa [cotInt] using (he.2.2.1 i).2

theorem radial_atCut_zero {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hB₀ : B 0 = 0) : R.atCut a 0 = a := by
  obtain ⟨hw,hv⟩ := radial_initial_state hs hB₀
  change CircleWord.mk (R.W 0) (List.ofFn fun i : a.Idx => (R.V i.val 0,a.ρ i,a.turns i)) = a
  rw [hw]
  have he : (List.ofFn fun i : a.Idx => (R.V i.val 0,a.ρ i,a.turns i)) = a.data := by
    apply List.ext_getElem
    · simp
    · intro n hn hn'
      let i : a.Idx := ⟨n,hn'⟩
      simp only [List.getElem_ofFn]
      change (R.V i.val 0,a.ρ i,a.turns i) = a.data.get i
      rw [hv i]
      rcases h : a.data.get i with ⟨x,ρ,k⟩
      simp [CircleWord.v,CircleWord.ρ,CircleWord.turns,h]
      exact h
  rw [he]

theorem radial_life_pos_iff_not_killed {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hB₀ : B 0 = 0) : 0 < R.life ↔ ¬ a.killed := by
  have hh := (hs.2 0 (by simp)).2.1
  rw [radial_atCut_zero hs hB₀] at hh
  simp only [ENNReal.coe_zero] at hh
  rw [hh,eq_comm,pos_iff_ne_zero]

theorem radial_gap_zero {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hB₀ : B 0 = 0) (i : a.Idx) : R.gap a i 0 = a.gap i := by
  obtain ⟨hw,hv⟩ := radial_initial_state hs hB₀
  simp only [Radial.gap,CircleWord.gap,hw,hv]

/-- Initial driver and all labelled angles agree for solutions of the
same word with recentered noise. -/
theorem radial_initial_agreement {q μ : ℝ} {a : CircleWord} {R S : Radial} {B : Angle}
    (hs : R.solves q μ a B) (hs' : S.solves q μ a B) (hB₀ : B 0 = 0) :
    R.W 0 = S.W 0 ∧ ∀ i, R.V i 0 = S.V i 0 := by
  obtain ⟨hw,hv⟩ := radial_initial_state hs hB₀
  obtain ⟨hw',hv'⟩ := radial_initial_state hs' hB₀
  refine ⟨hw.trans hw'.symm,fun i => ?_⟩
  by_cases hi : i < a.data.length
  · exact (hv ⟨i,hi⟩).trans (hv' ⟨i,hi⟩).symm
  · rw [hs.1.2.2.1 i (not_lt.1 hi),hs'.1.2.2.1 i (not_lt.1 hi)]

end IGBlueprint.Lib.N21_1Pair
