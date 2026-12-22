import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_5_PeriodBounds

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem zero_residue {a b : Passage} {k s t : ℝ} (hk : flowing k)
    (hr : a.rule b k s t) (h0 : a.raises b k 0) :
    a.matchedOut b k s t ∨ ∃ e, a.onSide b s t e := by
  obtain ⟨e, d, hs⟩ := hr.1
  obtain ⟨hI, hra, _, hz, hp⟩ := hr.2.1 e d hs
  rcases lt_trichotomy (e.sign * d) 0 with hn | hn | hn
  · exfalso
    obtain ⟨j, hj⟩ := h0
    obtain ⟨i, hi⟩ := hra
    have hd : d = ((i - j : ℤ) : ℝ) * period k := by
      push_cast
      linear_combination hi - hj
    obtain ⟨r, hr'⟩ : ∃ r : ℤ, e.sign * d = (r : ℝ) * period k := by
      cases e
      · exact ⟨j - i, by simp only [Side.sign]; rw [hd]; push_cast; ring⟩
      · exact ⟨i - j, by simp only [Side.sign]; rw [hd]; ring⟩
    have hP : 0 < period k := (period_bounds hk).1
    have hr0 : r < 0 := by
      by_contra h
      have : (0 : ℝ) ≤ (r : ℝ) * period k :=
        mul_nonneg (by exact_mod_cast not_lt.1 h) hP.le
      linarith
    have hr1 : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
    have h1 := mul_le_mul_of_nonneg_right hr1 hP.le
    have h2 := hI.1
    have h3 : period k = 2 * π * chi k := rfl
    linarith
  · exact Or.inl (hz.1 hn)
  · exact Or.inr ⟨e, (hp.1 hn).1⟩
