import IGBlueprint.DiskMean
import IGBlueprint.Lib.N21_1
import IGBlueprint.S77OrderedData
import IGBlueprint.Seeds

/-!
# Bank lemma, file 5: the harmonic part of the prescription on the circle

`harm_value`: with the driver at `U` and the second mark at `U + X`, `0 ≤ X ≤ 2π`, the prescription at the point `exp (-i Y)` of the circle, `Y` between
`U + 2πn` and `U + 2π(n+1)`, is `πχ/2 + γ Y - n r` and `-λ` below the second mark, `λ - r` above it (`leftHeight` of the cut).
`harm_tendsto`: it is the limit from inside the disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N80_5FinBnk

open IGBlueprint IGBlueprint.Lib

theorem seed_r {p : PairParameters} (hp : p.good) (c : ℝ) : (p.seed c).r = p.r := by
  have hl : 0 < lam p.q := by unfold lam InteractingSLE.sleLambda; exact div_pos Real.pi_pos (Real.sqrt_pos.2 hp.1.1)
  show (p.left + p.right + 2 + 2) * lam p.q = p.r
  unfold PairParameters.left PairParameters.right
  field_simp; ring

theorem harm_value {p : PairParameters} (hp : p.good) (c : ℝ) {U X Y : ℝ} {n : ℤ} (h1 : U < Y - 2 * π * n) (h2 : Y - 2 * π * n < U + 2 * π)
    (hX : X ∈ Icc 0 (2 * π)) (hne : Y - 2 * π * n ≠ U + X) :
    (CircleWord.reciprocal (-U) (-(U + X)) (p.seed c).ρ).harmonic p.q (p.seed c).C (cis (-Y)) =
      π * chi p.q / 2 + (if Y - 2 * π * n < U + X then -lam p.q else lam p.q - p.r) - n * p.r + p.r / (2 * π) * Y := by
  have hs : 0 < Real.sqrt p.q := Real.sqrt_pos.2 hp.1.1
  have hlam : lam p.q = π / Real.sqrt p.q := by unfold lam InteractingSLE.sleLambda; rfl
  have hr : p.r = ((p.seed c).ρ + 2) * (π / Real.sqrt p.q) := by rw [← seed_r hp c, ← hlam]; rfl
  have hC : (p.seed c).C = π * chi p.q / 2 - (p.seed c).ρ * π / (2 * Real.sqrt p.q) := rfl
  have e := congrFun (N21_1.harmonic_cis (CircleWord.reciprocal (-U) (-(U + X)) (p.seed c).ρ) p.q (p.seed c).C) (-Y)
  have e1 : (CircleWord.reciprocal (-U) (-(U + X)) (p.seed c).ρ).harmonic p.q (p.seed c).C (cis (-Y)) =
      (p.seed c).C - (-U + (p.seed c).ρ * (-(U + X)) / 2) / Real.sqrt p.q - 2 / Real.sqrt p.q * N21_1.A (-Y - -U) -
        (p.seed c).ρ / Real.sqrt p.q * N21_1.A (-Y - -(U + X)) := by
    refine e.trans ?_
    have s1 : ∀ g : (CircleWord.reciprocal (-U) (-(U + X)) (p.seed c).ρ).Idx → ℝ, ∑ i, g i = g ⟨0, by simp [CircleWord.reciprocal]⟩ := fun g => by
      exact Fin.sum_univ_one g
    rw [s1, s1]; rfl
  have a1 : N21_1.A (-Y - -U) = (U - Y + 2 * π * n + π) / 2 := by
    rw [N21_1.A_eq_of (k := -(n + 1)) (by push_cast; constructor <;> linarith)]; push_cast; ring
  rw [e1, a1, hC]
  set ρ := (p.seed c).ρ
  rw [hlam, hr]
  have hpi := Real.pi_pos
  by_cases h : Y - 2 * π * n < U + X
  · have a2 : N21_1.A (-Y - -(U + X)) = (U + X - Y + 2 * π * n - π) / 2 := by
      rw [N21_1.A_eq_of (k := -n) (by push_cast; constructor <;> linarith [hX.2])]; push_cast; ring
    rw [a2, ite_eq_left h]; field_simp; ring
  · have h' : U + X < Y - 2 * π * n := lt_of_le_of_ne (not_lt.1 h) hne.symm
    have a2 : N21_1.A (-Y - -(U + X)) = (U + X - Y + 2 * π * n + π) / 2 := by
      rw [N21_1.A_eq_of (k := -(n + 1)) (by push_cast; constructor <;> linarith [hX.1])]; push_cast; ring
    rw [a2, ite_eq_right h]; field_simp; ring

/-- The prescription is continuous on the circle off the marks. -/
theorem harm_tendsto (a : CircleWord) (q C : ℝ) {Y : ℝ} (hw : cis (-Y) ≠ cis a.w) (hv : ∀ i, cis (-Y) ≠ cis (a.v i)) :
    ContinuousAt (a.harmonic q C) (cis (-Y)) := by
  have key : ∀ x : ℝ, cis (-Y) ≠ cis x → ContinuousAt (fun z : ℂ => (1 - z * cis (-x)).arg) (cis (-Y)) := fun x hx => by
    have h1 : 1 - cis (-Y) * cis (-x) ∈ slitPlane := by
      rw [mem_slitPlane_iff]; left
      have hn : ‖cis (-Y) * cis (-x)‖ = 1 := by
        rw [norm_mul, show ‖cis (-Y)‖ = 1 from norm_exp_ofReal_mul_I _, show ‖cis (-x)‖ = 1 from norm_exp_ofReal_mul_I _, mul_one]
      have hle := re_le_norm (cis (-Y) * cis (-x))
      rw [hn] at hle
      rw [sub_re, one_re, sub_pos]
      refine lt_of_le_of_ne hle fun h => hx ?_
      have h3 : cis (-Y) * cis (-x) = 1 := by
        have h4 := normSq_eq_norm_sq (cis (-Y) * cis (-x))
        rw [hn, normSq_apply, h] at h4
        exact Complex.ext h (by simp only [one_im]; nlinarith)
      have h5 : cis (-x) * cis x = 1 := by unfold cis; rw [← exp_add]; simp
      calc cis (-Y) = cis (-Y) * (cis (-x) * cis x) := by rw [h5, mul_one]
        _ = cis x := by rw [← mul_assoc, h3, one_mul]
    exact ContinuousAt.comp (f := fun z : ℂ => 1 - z * cis (-x)) (continuousAt_arg h1) (by fun_prop)
  unfold CircleWord.harmonic
  refine ((continuousAt_const).sub (continuousAt_const.mul (key _ hw))).sub ?_
  exact tendsto_finsetSum _ fun i _ => (continuousAt_const.mul (key _ (hv i))).tendsto

end IGBlueprint.Lib.N80_5FinBnk
