import IGBlueprint.Lib.N79_1RulMrk
import IGBlueprint.Lib.N79_1RulHldPts

/-!
# Step 1b of 79.1: `SkipSecondStep`

The second line does not meet the inner edge in `[force - 2π, driver]` and `[driver + 2π, force + 2π]`: with its turn `d` the datum is `lam + d` on the
first interval and `-lam - (r - d)` on the second one, so `graph_off` applies.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N79_1RulMrk

open IGBlueprint IGBlueprint.Lib IGBlueprint.AnnularCut
open IGBlueprint.Lib.N79_1Pos (turn)

/-- **`SkipSecondStep`.** -/
theorem skipSecondStep : N79_1RulHld.SkipSecondStep := by
  intro p hp _ I hI hs
  have hd := hp.2.1
  have hr := hp.2.2
  have hQ : ({I.force - fullTurn, I.driver, I.driver + fullTurn, I.force + fullTurn} : Set ℝ).Countable := (toFinite _).countable
  have hl1 : lam p.q ≤ |-(π * chi p.q / 2) + lam p.q + π * chi p.q / 2 + turn p true| := by
    rw [show -(π * chi p.q / 2) + lam p.q + π * chi p.q / 2 + turn p true = lam p.q + p.d by simp only [turn, ite_true]; ring]
    exact le_trans (by linarith) (le_abs_self _)
  have hl2 : lam p.q ≤ |-(π * chi p.q / 2) - lam p.q - p.r + π * chi p.q / 2 + turn p true| := by
    rw [show -(π * chi p.q / 2) - lam p.q - p.r + π * chi p.q / 2 + turn p true = -(lam p.q + (p.r - p.d)) by simp only [turn, ite_true]; ring, abs_neg]
    exact le_trans (by linarith) (le_abs_self _)
  filter_upwards [graph_off hp hI true (fun y hy => height_below p hs hy) hl1 hQ, graph_off hp hI true (fun y hy => height_above p hs hy) hl2 hQ]
    with h k1 k2 A g y hy hA
  obtain ⟨t, ht, e⟩ := hA
  have hs1 : I.driver < I.force := by linarith [hs.1]
  have hs2 : I.force < I.driver + fullTurn := by linarith [hs.2]
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h0 => by
    have h1 : I.start true = pt ((y : ℂ) * Complex.I) := by rw [← g.2.1, ← e, ← h0]; rfl
    have h2 := congrArg (fun z => (value z).im) h1
    have h3 : I.force = y := by simpa [N79_1RulOrd.start_value, N79_1Cross.value_pt] using h2
    rcases hy with hy | hy
    · linarith [hy.2]
    · linarith [hy.1]
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => finish_off hI g y (by rw [← h1]; exact e)
  have htI : t ∈ Ioo (0:ℝ) 1 := ⟨ht0, ht1⟩
  rcases hy with hy | hy
  · rcases hy.1.eq_or_lt with h1 | h1
    · exact k1 A g t htI y (.inr (by simp [h1])) e
    rcases hy.2.eq_or_lt with h2 | h2
    · exact k1 A g t htI y (.inr (by simp [h2])) e
    exact k1 A g t htI y (.inl ⟨h1, h2⟩) e
  · rcases hy.1.eq_or_lt with h1 | h1
    · exact k2 A g t htI y (.inr (by simp [h1])) e
    rcases hy.2.eq_or_lt with h2 | h2
    · exact k2 A g t htI y (.inr (by simp [h2])) e
    exact k2 A g t htI y (.inl ⟨h1, h2⟩) e

end IGBlueprint.Lib.N79_1RulMrk
