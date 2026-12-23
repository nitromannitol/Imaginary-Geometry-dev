import IGBlueprint.Meetings
import IGBlueprint.Lib.N27_1Gap

/-! The contact rule between a flow line and a wall of another point: when their heights differ
by a multiple of `π χ`, neither crosses the other, and for an odd multiple they only touch. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

private theorem pi_chi_pos {k : ℝ} (hk : flowing k) : 0 < π * chi k := by
  have h := IGBlueprint.Lib.N27_1.period_pos' hk
  unfold period at h
  linarith

/-- The offset of the passage of a ray at angle `θ`. -/
theorem offset_ray (U : Window) (z : ℂ) (γ : Ray) (k θ : ℝ) :
    (Passage.ray U z γ k θ).offset = -θ * chi k := by
  simp [Passage.ray, Passage.fromRay, Passage.project, Passage.logLine, Seed.flow, Seed.σ]

/-- Two walls, or a line and a wall, at angles `± π/2` have heights differing by a multiple of
`π χ`. -/
theorem offset_sub_ray (U : Window) (z w : ℂ) (γ δ : Ray) (k θ φ : ℝ)
    (hθ : θ = π/2 ∨ θ = -π/2) (hφ : φ = π/2 ∨ φ = -π/2) :
    ∃ n : ℤ, (Passage.ray U w δ k φ).offset - (Passage.ray U z γ k θ).offset
      = n * (π * chi k) := by
  rw [offset_ray, offset_ray]
  rcases hθ with rfl | rfl <;> rcases hφ with rfl | rfl
  · exact ⟨0, by push_cast; ring⟩
  · exact ⟨1, by push_cast; ring⟩
  · exact ⟨-1, by push_cast; ring⟩
  · exact ⟨0, by push_cast; ring⟩

private theorem raised_mul {k : ℝ} {a b : Passage} {d : ℝ} {n : ℤ}
    (hd : b.offset - a.offset = n * (π * chi k)) (h : a.raises b k d) (e : Side) :
    ∃ m : ℤ, e.sign * d = m * (π * chi k) ∧ (Odd n → Odd m) := by
  obtain ⟨j, hj⟩ := h
  have h1 : d = ((n + 2 * j : ℤ) : ℝ) * (π * chi k) := by
    rw [hj, hd]
    unfold period
    push_cast
    ring
  have h2 : Odd n → Odd (n + 2 * j) := fun hn => hn.add_even (even_two_mul j)
  cases e
  · refine ⟨-(n + 2 * j), ?_, fun hn => (h2 hn).neg⟩
    rw [h1]
    simp only [Side.sign]
    push_cast
    ring
  · refine ⟨n + 2 * j, ?_, h2⟩
    rw [h1]
    simp only [Side.sign]
    ring

/-- No crossing at a meeting which obeys the rule, when the offsets differ by a multiple of
`π χ`. -/
theorem no_crossing_of_rule {k : ℝ} (hk : flowing k) {a b : Passage} {s t : ℝ}
    (h : a.rule b k s t) {n : ℤ} (hd : b.offset - a.offset = n * (π * chi k)) (e : Side) :
    ¬ a.crossesAt b s t e := by
  intro hc
  obtain ⟨d, hs, hΔ⟩ := h.2.2 e hc
  obtain ⟨m, hm, -⟩ := raised_mul hd (h.2.1 e d hs).2.1 e
  have hp := pi_chi_pos hk
  rw [hm] at hΔ
  have h1 : (-1 : ℝ) < m := by
    have : (-1 : ℝ) * (π * chi k) < m * (π * chi k) := by linarith [hΔ.1]
    exact lt_of_mul_lt_mul_right this hp.le
  have h2 : (m : ℝ) < 0 := by
    have : (m : ℝ) * (π * chi k) < 0 * (π * chi k) := by linarith [hΔ.2]
    exact lt_of_mul_lt_mul_right this hp.le
  have h3 : (-1 : ℤ) < m := by exact_mod_cast h1
  have h4 : m < 0 := by exact_mod_cast h2
  omega

/-- When the offsets differ by an odd multiple of `π χ`, a meeting which obeys the rule is a
touching: the incoming line stays on one side and does not merge. -/
theorem touch_of_rule_odd {k : ℝ} (hk : flowing k) {a b : Passage} {s t : ℝ}
    (h : a.rule b k s t) {n : ℤ} (hd : b.offset - a.offset = n * (π * chi k)) (hn : Odd n) :
    (∃ e, a.onSide b s t e ∧ a.noCommonNear b s t) ∧ ¬ a.matchedOut b k s t := by
  obtain ⟨e, d, hs⟩ := h.1
  obtain ⟨hΔ, hr, -, h0, hpos⟩ := h.2.1 e d hs
  obtain ⟨m, hm, hodd⟩ := raised_mul hd hr e
  have hp := pi_chi_pos hk
  have h1 : (-1 : ℝ) < m := by
    have : (-1 : ℝ) * (π * chi k) < m * (π * chi k) := by
      rw [← hm]
      linarith [hΔ.1]
    exact lt_of_mul_lt_mul_right this hp.le
  have h2 : (-1 : ℤ) < m := by exact_mod_cast h1
  have h3 : 0 < m := by
    obtain ⟨i, hi⟩ := hodd hn
    omega
  have h4 : 0 < e.sign * d := by
    rw [hm]
    exact mul_pos (by exact_mod_cast h3) hp
  exact ⟨⟨e, hpos.1 h4⟩, fun hc => h4.ne' (h0.2 hc)⟩

end IGBlueprint.Lib.N34_4
