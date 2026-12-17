import IGBlueprint.DiskMean

set_option autoImplicit false
noncomputable section

open Set
open scoped Real

/-! # Node 21.3: the harmonic part of the mean at the centre

IG.tex (center): the boundary-value part of the regular mean of the reciprocal word at the
centre of its disc is `C − c w − u v`, with `c = 1/√q` and `u = ρ/(2√q)`
(`harmonic_reciprocal_zero`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

/-- **The harmonic mean of the reciprocal word at the centre.** -/
theorem harmonic_reciprocal_zero (q C w v ρ : ℝ) :
    (CircleWord.reciprocal w v ρ).harmonic q C 0 =
      C - 1 / Real.sqrt q * w - ρ / (2 * Real.sqrt q) * v := by
  have hs : (∑ i, (CircleWord.reciprocal w v ρ).ρ i * (CircleWord.reciprocal w v ρ).v i) =
      ρ * v :=
    Fin.sum_univ_one (fun i : Fin 1 =>
      (CircleWord.reciprocal w v ρ).ρ i * (CircleWord.reciprocal w v ρ).v i)
  have hs0 : (∑ i, (CircleWord.reciprocal w v ρ).ρ i / Real.sqrt q *
      (1 - (0 : ℂ) * cis (-(CircleWord.reciprocal w v ρ).v i)).arg) = 0 := by
    simp
  unfold CircleWord.harmonic
  rw [hs, hs0]
  simp only [CircleWord.reciprocal, zero_mul, sub_zero, Complex.arg_one, mul_zero]
  ring

end IGBlueprint.Lib.N21_3
