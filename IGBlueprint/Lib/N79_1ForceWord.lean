import IGBlueprint.Lib.N35_2Fin

/-! 79.1, the word of the second reference line. The line starts at the force point `v`. The tip `w` of the stub is a
force point of weight 2, and the weight of the force point is split into a part `α` on the right of the line and a part
`β` on its left. The harmonic function is that of the one-force word which starts at the tip. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N79_1F

open IGBlueprint

/-- The driver starts at the force point; the tip of the stub carries the weight 2. -/
def forceWord (w v α β : ℝ) : CircleWord := ⟨v, [(v, α, 0), (w, 2, 0), (v, β, 1)]⟩

theorem forceWord_total (w v α β : ℝ) : (forceWord w v α β).total = α + 2 + β := by
  exact (Fin.sum_univ_three (fun i : Fin 3 => (forceWord w v α β).ρ i)).trans rfl

variable {w v α β q : ℝ}

theorem forceWord_gap (w v α β : ℝ) :
    (forceWord w v α β).gap (0 : Fin 3) = 0 ∧ (forceWord w v α β).gap (1 : Fin 3) = w - v ∧
      (forceWord w v α β).gap (2 : Fin 3) = 2 * π := by
  refine ⟨?_, ?_, ?_⟩
  · change v + 2 * π * (((0 : ℤ)) : ℝ) - v = 0
    push_cast; ring
  · change w + 2 * π * (((0 : ℤ)) : ℝ) - v = w - v
    push_cast; ring
  · change v + 2 * π * (((1 : ℤ)) : ℝ) - v = 2 * π
    push_cast; ring

theorem forceWord_ordered (hx : w - v ∈ Icc 0 (2 * π)) : (forceWord w v α β).ordered := by
  obtain ⟨g0, g1, g2⟩ := forceWord_gap w v α β
  have hmem : ∀ i : Fin 3, (forceWord w v α β).gap i ∈ Icc 0 (2 * π) := by
    intro i
    fin_cases i
    · change (forceWord w v α β).gap (0 : Fin 3) ∈ Icc 0 (2 * π)
      rw [g0]; exact ⟨le_rfl, Real.two_pi_pos.le⟩
    · change (forceWord w v α β).gap (1 : Fin 3) ∈ Icc 0 (2 * π)
      rw [g1]; exact hx
    · change (forceWord w v α β).gap (2 : Fin 3) ∈ Icc 0 (2 * π)
      rw [g2]; exact ⟨Real.two_pi_pos.le, le_rfl⟩
  refine ⟨?_, hmem⟩
  change Monotone fun i : Fin 3 => (forceWord w v α β).gap i
  refine Fin.monotone_iff_le_succ.2 fun i => ?_
  fin_cases i
  · change (forceWord w v α β).gap (0 : Fin 3) ≤ (forceWord w v α β).gap (1 : Fin 3)
    rw [g0, g1]; exact hx.1
  · change (forceWord w v α β).gap (1 : Fin 3) ≤ (forceWord w v α β).gap (2 : Fin 3)
    rw [g1, g2]; exact hx.2

/-- No endpoint of the word is at or below the threshold. -/
theorem forceWord_live (hα : -2 < α) (hβ : -2 < β) : ¬(forceWord w v α β).killed := by
  have h : ∀ z, (forceWord w v α β).atGap z =
      (if (forceWord w v α β).gap (0 : Fin 3) = z then α else 0) +
      (if (forceWord w v α β).gap (1 : Fin 3) = z then 2 else 0) +
      (if (forceWord w v α β).gap (2 : Fin 3) = z then β else 0) := fun z =>
    (Fin.sum_univ_three (fun i : Fin 3 =>
      if (forceWord w v α β).gap i = z then (forceWord w v α β).ρ i else 0)).trans rfl
  obtain ⟨g0, g1, g2⟩ := forceWord_gap w v α β
  rintro (h1 | h1) <;> rw [h, g0, g1, g2] at h1 <;> split_ifs at h1 <;>
    first | linarith [Real.pi_pos] | simp_all

/-- The split of the force weight is not seen by the harmonic function. -/
theorem forceWord_harmonic (q C : ℝ) (w v α β : ℝ) :
    (forceWord w v α β).harmonic q C = (⟨w, [(v, α + β + 2, 1)]⟩ : CircleWord).harmonic q C := by
  funext z
  have h1 : ∀ f : ℝ → ℝ → ℝ,
      ∑ i : (forceWord w v α β).Idx, f ((forceWord w v α β).ρ i) ((forceWord w v α β).v i)
        = f α v + f 2 w + f β v := by
    intro f
    change ∑ i : Fin 3, f ((forceWord w v α β).ρ i) ((forceWord w v α β).v i) = _
    rw [Fin.sum_univ_three]
    rfl
  have h2 : ∀ f : ℝ → ℝ → ℝ,
      ∑ i : (⟨w, [(v, α + β + 2, 1)]⟩ : CircleWord).Idx,
          f ((⟨w, [(v, α + β + 2, 1)]⟩ : CircleWord).ρ i) ((⟨w, [(v, α + β + 2, 1)]⟩ : CircleWord).v i)
        = f (α + β + 2) v := by
    intro f
    exact Fin.sum_univ_one _
  unfold CircleWord.harmonic
  rw [h1 fun a b => a * b, h2 fun a b => a * b,
    h1 fun a b => a / Real.sqrt q * (1 - z * cis (-b)).arg,
    h2 fun a b => a / Real.sqrt q * (1 - z * cis (-b)).arg]
  change C - (v + (α * v + 2 * w + β * v) / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-v)).arg - _
    = C - (w + (α + β + 2) * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg - _
  ring

#print axioms forceWord_live
#print axioms forceWord_harmonic

end IGBlueprint.Lib.N79_1F
