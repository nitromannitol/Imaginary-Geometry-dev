import IGBlueprint.Lib.N78_MxhRdg

/-!
# Node 78.1, `PieceStep`: the moving crossing is off the walls at some time of every interval

`pinch`: a common point of two ordered lines is on every line between them. `free_time`: between two times the moving crossing is in the open strip and
off the two walls.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N78_Myo
open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.E3 IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin
open IGBlueprint.Lib.N78_FlfFin (Fine)
open IGBlueprint.Lib.N78_Mxh

theorem pinch {f g h : ℝ → ℂ} (hf : ProperLine f) (hg : ProperLine g) (hh : ProperLine h) (h1 : Below f g) (h2 : Below g h) {w : ℂ} (a : w ∈ range f)
    (b : w ∈ range h) : w ∈ range g := by
  by_contra hn
  rcases (N79_1Dme.off_iff hg).1 hn with h3 | h3
  · exact (N79_1Dme.off_iff hf).2 (Or.inl (h1.2 h3)) a
  · exact (N79_1Dme.off_iff hh).2 (Or.inr (h2.1 h3)) b

variable {a b : ℝ → ℂ}

theorem zero_comp (f : ℝ → ℂ) : deck 0 ∘ f = f := funext fun t => N78_FlfFin.deck_zero _

theorem hit_gap (hc : N77_2Fin.Core a b) {w : ℂ} (h : w ∈ range b) {k : ℤ} (hk : w ∈ range (deck k ∘ a)) : w ∈ range a ∪ range (deck 1 ∘ a) := by
  have hb := hc.lo.trans hc.hi
  have pk := N77_2Fin.proper_deck hc.lf k
  rcases le_or_gt 1 k with h1 | h1
  · exact Or.inr (pinch hc.lg (N77_2Fin.proper_deck hc.lf 1) pk hc.hi (below_deck hc.lf hb h1) h hk)
  · have h2 := below_deck hc.lf hb (show k ≤ 0 by omega)
    rw [zero_comp] at h2
    exact Or.inl (pinch pk hc.lf hc.lg h2 hc.lo hk h)

theorem self_gap (hc : N77_2Fin.Core a b) {w : ℂ} (h : w ∈ range b) {k : ℤ} (h0 : k ≠ 0) (hk : w ∈ range (deck k ∘ b)) :
    w ∈ range a ∪ range (deck 1 ∘ a) := by
  have hb := hc.lo.trans hc.hi
  have pk := N77_2Fin.proper_deck hc.lg k
  rcases le_or_gt 1 k with h1 | h1
  · exact Or.inr (pinch hc.lg (N77_2Fin.proper_deck hc.lf 1) pk hc.hi
      ((below_deck hc.lf hb h1).trans (N77_2Fin.below_trans hc.lf hc.lg hc.lo k)) h hk)
  · have h2 := below_deck hc.lf hb (show k + 1 ≤ 0 by omega)
    have h3 := N77_2Fin.below_trans hc.lg (N77_2Fin.proper_deck hc.lf 1) hc.hi k
    have e : deck k ∘ deck 1 ∘ a = deck (k + 1) ∘ a := funext fun t => N78_FlfFin.deck_deck _ _ _
    rw [e] at h3
    rw [zero_comp] at h2
    exact Or.inl (pinch pk hc.lf hc.lg (h3.trans h2) hc.lo hk h)

variable {I : AnnularCut} {A B : Curve} {second : Bool} {Φ : ℂ → ℂ} {β : ℝ → ℂ} {θ : ℝ → ℝ} {dm : Set ℝ} {y : ℝ → ℝ} {τ : ℝ}

/-- A time at which the line is in the gap is a time off the walls. -/
theorem off_walls (R : Rd I A B second a b Φ β θ dm y τ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (h : b (y u) ∉ range a ∪ range (deck 1 ∘ a)) :
    β u ∈ I.openStrip ∧ pt (β u) ∉ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace := by
  have hd := R.most u hu
  obtain ⟨hF, e⟩ := R.move u hd
  have h1 : 0 < (β u).re := by
    refine lt_of_le_of_ne hF.1.1 fun h0 => ?_
    have h0 := h0.symm
    have hr : b (y u) ∈ range b := ⟨_, rfl⟩
    cases hs : second
    · obtain ⟨k, t, ht, e1⟩ := R.base₂ hs _ hF h0
      obtain ⟨d0, y0, -⟩ := R.tip hs
      have h2 : τ < y u := y0 ▸ R.ymono d0 hd hu.1
      rw [e] at e1
      by_cases hk : k = 0
      · subst hk
        rw [N78_FlfFin.deck_zero] at e1
        exact absurd (R.core.lg.inj e1) (ht.trans_lt h2).ne'
      · exact h (self_gap R.core hr hk ⟨t, e1.symm⟩)
    · obtain ⟨k, hk⟩ := R.base₁ hs _ hF h0
      rw [e] at hk
      exact h (hit_gap R.core hr hk)
  have ho : β u ∈ I.openStrip := ⟨h1, lt_of_le_of_ne hF.1.2 (R.edge u (Ioo_subset_Ico_self hu))⟩
  exact ⟨ho, fun hw => h (e ▸ R.wall _ ho hw)⟩

/-- **Between two times the crossing is off the walls.** -/
theorem free_time (R : Rd I A B second a b Φ β θ dm y τ) (hfree : ∀ s t : ℝ, s < t → ∃ r ∈ Icc s t, b r ∈ upSet a ∩ downSet (deck 1 ∘ a)) {u₀ u₁ : ℝ}
    (h0 : 0 < u₀) (h01 : u₀ < u₁) (h1 : u₁ < 1) :
    ∃ u ∈ Icc u₀ u₁, β u ∈ I.openStrip ∧ pt (β u) ∉ (I.pieces A second).1.trace ∪ (I.pieces A second).2.trace := by
  have hs : Icc u₀ u₁ ⊆ Ioo 0 1 := fun u hu => ⟨h0.trans_le hu.1, hu.2.trans_lt h1⟩
  have hs' : Icc u₀ u₁ ⊆ dm := fun u hu => R.most u (hs hu)
  obtain ⟨r, hr, hg⟩ := hfree _ _ (R.ymono (hs' ⟨le_rfl, h01.le⟩) (hs' ⟨h01.le, le_rfl⟩) h01)
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc h01.le (R.ycont.mono hs') hr
  refine ⟨u, hu, off_walls R (hs hu) ?_⟩
  rintro (h | h)
  · exact (N79_1Dme.off_iff R.core.lf).2 (Or.inl hg.1) h
  · exact (N79_1Dme.off_iff (N77_2Fin.proper_deck R.core.lf 1)).2 (Or.inr hg.2) h

end IGBlueprint.Lib.N78_Myo
