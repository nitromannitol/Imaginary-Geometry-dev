import IGBlueprint.Lib.N29_5Projection

/-! Orientation for `2 < k < 4` (34.4): every point off all the deck translates of two lines
`a`, `b` has a translate in the gap `(a, b + 2πi)` or in the gap `(b, a)`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex
open scoped Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5

/-- The side of the `j`-th translate of a line, read on the line itself. -/
lemma mem_up_deckLine (a : Passage) (j : ℤ) (z : ℂ) :
    z ∈ upSet (deckLine a j) ↔ z - ((2 * π * j : ℝ) : ℂ) * I ∈ upSet a.pos := by
  have e : deckLine a j = fun t => a.pos t + ((2 * π * j : ℝ) : ℂ) * I := rfl
  rw [e, upSet_translate]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [vshift_apply] using hw
  · intro h
    exact ⟨_, h, by simp [vshift_apply]⟩

lemma mem_down_deckLine (a : Passage) (j : ℤ) (z : ℂ) :
    z ∈ downSet (deckLine a j) ↔ z - ((2 * π * j : ℝ) : ℂ) * I ∈ downSet a.pos := by
  have e : deckLine a j = fun t => a.pos t + ((2 * π * j : ℝ) : ℂ) * I := rfl
  rw [e, downSet_translate]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [vshift_apply] using hw
  · intro h
    exact ⟨_, h, by simp [vshift_apply]⟩

lemma up_or_down {f : ℝ → ℂ} (hf : ProperLine f) {z : ℂ} (hz : z ∉ range f) :
    z ∈ upSet f ∨ z ∈ downSet f := by
  have h : z ∈ upSet f ∪ downSet f := by
    rw [hf.sides.2.2.2.1]
    exact hz
  exact h

/-- A point off every translate of a line lies between two consecutive translates. -/
theorem exists_level (a : Passage) (ha : a.line) (z : ℂ)
    (hz : ∀ j, z ∉ range (deckLine a j)) :
    ∃ n : ℤ, z ∈ upSet (deckLine a n) ∧ z ∈ downSet (deckLine a (n + 1)) := by
  have hf := properLine_of_line ha
  obtain ⟨H, hH⟩ := hf.exists_im_bound z.re z.re
  have hπ : 0 < 2 * π := by positivity
  have hfar : ∀ (w : ℂ), w.re = z.re → H ≤ |w.im| → w ∉ range a.pos := by
    rintro w hw h ⟨t, rfl⟩
    have := hH t (by rw [hw]; exact ⟨le_refl _, le_refl _⟩)
    linarith
  have hlow : ∀ j : ℤ, H ≤ z.im - 2 * π * j → z ∈ upSet (deckLine a j) := by
    intro j hj
    rw [mem_up_deckLine]
    refine hf.mem_upSet_of_ray fun t ht => hfar _ (by simp) ?_
    have : (z - ((2 * π * j : ℝ) : ℂ) * I + (t : ℂ) * I).im = z.im - 2 * π * j + t := by simp
    rw [this]
    exact le_trans (by linarith) (le_abs_self _)
  have hhigh : ∀ j : ℤ, z.im - 2 * π * j ≤ -H → z ∉ upSet (deckLine a j) := by
    intro j hj h
    rw [mem_up_deckLine] at h
    have hd : z - ((2 * π * j : ℝ) : ℂ) * I ∈ downSet a.pos := by
      refine hf.mem_downSet_of_ray fun t ht => hfar _ (by simp) ?_
      have : (z - ((2 * π * j : ℝ) : ℂ) * I - (t : ℂ) * I).im = z.im - 2 * π * j - t := by simp
      rw [this]
      exact le_trans (by linarith) (neg_le_abs _)
    exact Set.disjoint_left.1 (disjoint_up_down hf) h hd
  have hne : ∃ j : ℤ, z ∈ upSet (deckLine a j) := by
    obtain ⟨m, hm⟩ := exists_int_le ((z.im - H) / (2 * π))
    refine ⟨m, hlow m ?_⟩
    rw [le_div_iff₀ hπ] at hm
    linarith
  have hbd : ∃ b : ℤ, ∀ j : ℤ, z ∈ upSet (deckLine a j) → j ≤ b := by
    obtain ⟨m, hm⟩ := exists_int_ge ((z.im + H) / (2 * π))
    refine ⟨m, fun j hj => ?_⟩
    by_contra hjm
    have h1 : (z.im + H) / (2 * π) ≤ (j : ℝ) :=
      hm.trans (by exact_mod_cast (le_of_lt (not_le.1 hjm)))
    rw [div_le_iff₀ hπ] at h1
    exact hhigh j (by linarith) hj
  obtain ⟨n, hn, hmax⟩ := Int.exists_greatest_of_bdd hbd hne
  refine ⟨n, hn, (up_or_down (proper_deckLine ha (n + 1)) (hz _)).resolve_left fun h => ?_⟩
  have := hmax _ h
  omega

/-- **Lifting a label.** A point off every translate of the two lines has a translate in the gap
`(a, b + 2πi)` or in the gap `(b, a)`. -/
theorem lift_to_gap (a b : Passage) (ha : a.line) (hb : b.line) (z : ℂ)
    (hza : ∀ j, z ∉ range (deckLine a j)) (hzb : ∀ j, z ∉ range (deckLine b j)) :
    ∃ n : ℤ, z - ((2 * π * n : ℝ) : ℂ) * I ∈ upSet a.pos ∩ downSet (deckLine b 1) ∨
      z - ((2 * π * n : ℝ) : ℂ) * I ∈ upSet b.pos ∩ downSet a.pos := by
  obtain ⟨n, hup, hdn⟩ := exists_level a ha z hza
  set w : ℂ := z - ((2 * π * n : ℝ) : ℂ) * I with hw
  have hwup : w ∈ upSet a.pos := (mem_up_deckLine a n z).1 hup
  have hwdn : w ∈ downSet (deckLine a 1) := by
    rw [mem_down_deckLine]
    rw [mem_down_deckLine] at hdn
    have e : w - ((2 * π * (1 : ℤ) : ℝ) : ℂ) * I = z - ((2 * π * (n + 1 : ℤ) : ℝ) : ℂ) * I := by
      rw [hw]
      push_cast
      ring
    rw [e]
    exact hdn
  have hwb : w ∉ range (deckLine b 1) := by
    rintro ⟨t, ht⟩
    refine hzb (1 + n) ⟨t, ?_⟩
    have e : deckLine b (1 + n) t = deckLine b 1 t + ((2 * π * n : ℝ) : ℂ) * I := by
      simp only [deckLine]
      push_cast
      ring
    rw [e, ht, hw]
    ring
  rcases up_or_down (proper_deckLine hb 1) hwb with h | h
  · refine ⟨n + 1, Or.inr ?_⟩
    have e : z - ((2 * π * (n + 1 : ℤ) : ℝ) : ℂ) * I = w - ((2 * π * (1 : ℤ) : ℝ) : ℂ) * I := by
      rw [hw]
      push_cast
      ring
    rw [e]
    exact ⟨(mem_up_deckLine b 1 w).1 h, (mem_down_deckLine a 1 w).1 hwdn⟩
  · exact ⟨n, Or.inl ⟨hwup, h⟩⟩

end IGBlueprint.Lib.N34_4
