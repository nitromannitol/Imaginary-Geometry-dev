import IGBlueprint.Lib.N78_MkvTxt
import IGBlueprint.Lib.N9_5FinGeo

/-! Node 78.1, the Markov step: the step `PocketMeanStep` of `N78_MkvTxt`.
`side_values` is taken over from the other group (`open-pieces/78.1/MarkovStep.lean`, l. 1525), text and name unchanged. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3
open IGBlueprint.Lib

variable (p : PairParameters)

/-- The boundary values of the side charts, read as the moving colour, are those of one field: on the near side `+lam`
on the moving path and the right wall of the word of `movingWord` on the held copy, on the far side `-lam` on the moving
path and the left wall on the next copy. -/
theorem side_values (hp : p.good) (j : Bool) :
    bankL p (flag j true) + rayAngle p (flag j true) (!j) * chi p.q = lam p.q ∧
    bankR p (flag j true) + rayAngle p (flag j true) (!j) * chi p.q
      = (if j then p.r - p.d else p.d) - lam p.q ∧
    bankL p (flag j false) + rayAngle p (flag j false) (!j) * chi p.q
      = lam p.q - (if j then p.d else p.r - p.d) ∧
    bankR p (flag j false) + rayAngle p (flag j false) (!j) * chi p.q = -lam p.q := by
  have hq : 0 < p.q := hp.1.1
  have h4 : p.q < 4 := hp.1.2
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hq
  have hchi : chi p.q ≠ 0 := by
    have h1 : Real.sqrt p.q * Real.sqrt p.q = p.q := Real.mul_self_sqrt hq.le
    have h2 : (0 : ℝ) < 2 / Real.sqrt p.q - Real.sqrt p.q / 2 := by
      rw [sub_pos, div_lt_div_iff₀ (by norm_num) hs]
      nlinarith
    exact h2.ne'
  cases j <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [flag, bankL, bankR, rayAngle, hchi] <;> ring

namespace Msc

/-- A pocket with one height on each ray: the mean is the two valued function. -/
theorem mean_two {c : Curve} {𝔭 : Pocket} (h : 𝔭.ofChord c) (k : ℝ) (w : Word) {A B : ℝ}
    (hA : ∀ x, 0 < x → 𝔭.pocketHeights w k x = A) (hB : ∀ x, x < 0 → 𝔭.pocketHeights w k x = B) :
    EqOn (pocketMean k w 𝔭) (N9_5Fin.two A B) QuantumZipper.H := by
  have h0 := N9_5Fin.two_ext A B
  have he : ∃ u, InteractingSLE.IsBoundedHarmonicExtension (𝔭.pocketHeights w k) (𝔭.changes w) u := by
    refine ⟨N9_5Fin.two A B, h0.1, h0.2.1, fun x hx => ?_⟩
    have h1 : x ≠ 0 := fun e => hx (e ▸ mem_insert _ _)
    have h2 := h0.2.2 x h1
    rcases lt_or_gt_of_ne h1 with h3 | h3
    · rw [hB x h3]; simpa only [ite_eq_left h3] using h2
    · rw [hA x h3]; simpa only [ite_eq_right (not_lt.2 h3.le)] using h2
  exact N9_5Fin.two_mean (N4_5J.changes_finite h _) (Classical.epsilon_spec he) hA hB

theorem moving_word (j : Bool) : movingWord p j =
    Word.adjacent ((p.r - (if j then p.r - p.d else p.d)) / lam p.q - 2) ((if j then p.r - p.d else p.d) / lam p.q - 2) := by
  cases j <;> rfl

end Msc

theorem pocketMeanStep : PocketMeanStep := by
  intro p hp j near c 𝔭 h hs v hv
  have hl : lam p.q ≠ 0 := (div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)).ne'
  obtain ⟨h1, h2, h3, h4⟩ := side_values p hp j
  cases near
  · have hs : 𝔭.side = .left := by simpa using hs
    rw [Msc.mean_two (A := -lam p.q) (B := lam p.q - (if j then p.d else p.r - p.d)) h p.q _ (fun x hx => ?_)
      (fun x hx => ?_) hv]
    · rw [N9_5Fin.two, lensMean, ← h3, ← h4]; ring
    · have g : x ∉ 𝔭.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx.le
      rw [Pocket.pocketHeights, ite_eq_right g, hs]; simp [Side.sign]
    · have g : x ∈ 𝔭.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx
      have g2 := N14_1.pocket_atReal_mem_ray h g
      rw [hs] at g2
      rw [Pocket.pocketHeights, ite_eq_left g, Msc.moving_word, N9_5Fin.heights_left g2]
      cases j <;> simp <;> field_simp <;> ring
  · have hs : 𝔭.side = .right := by simpa using hs
    rw [Msc.mean_two (A := (if j then p.r - p.d else p.d) - lam p.q) (B := lam p.q) h p.q _ (fun x hx => ?_)
      (fun x hx => ?_) hv]
    · rw [N9_5Fin.two, lensMean, ← h2, ← h1]; ring
    · have g : x ∈ 𝔭.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx
      have g2 := N14_1.pocket_atReal_mem_ray h g
      rw [hs] at g2
      rw [Pocket.pocketHeights, ite_eq_left g, Msc.moving_word, N9_5Fin.heights_right g2]
      cases j <;> simp <;> field_simp <;> ring
    · have g : x ∉ 𝔭.side.ray := by rw [hs]; simpa [Side.ray, Side.sign] using hx.le
      rw [Pocket.pocketHeights, ite_eq_right g, hs]; simp [Side.sign]

end IGBlueprint.E3
end
