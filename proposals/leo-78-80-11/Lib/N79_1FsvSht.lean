import IGBlueprint.Lib.N79_1FsvTxt
import IGBlueprint.Lib.N79_1ForLoc
import IGBlueprint.Lib.N26_1FinIndex

/-!
# Node 79.1, second line: the sheets

`turn_exact`: the mean of the word of the gap, with the exact number of whole turns. `stub_sheet`: on the sheet of the field of the disc the mean of the lift `i` of the first line is the
mean of the word. `line_sheet`: on the same sheet the mean of the lift `j` of the second line is `lineMean`. So the constant of `lineMean` is right for all `i`, `j`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fsv

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N79_1Fog IGBlueprint.Lib.N79_1Fob IGBlueprint.Lib.N79_1F

variable (p : PairParameters) (v : ℝ) (k : Smp p)

/-- `turn_mean` with the number of whole turns. -/
theorem turn_exact (z : ℂ) : (fore p v (gap p k)).harmonic p.q (cst p) z =
    ((one p k).lifted (ps p).ρ 1).harmonic (ps p).q (ps p).C (cis (rot p v k) * z) + p.d + rot p v k * (ps p).r / (2 * π) -
      ((one p k).U 1 - fracTurn ((one p k).U 1)) / (2 * π) * (ps p).r := by
  set e := one p k with he
  obtain ⟨m, hm⟩ : ∃ m : ℤ, e.U 1 = fracTurn (e.U 1) + m * (2 * π) := by
    have h : Real.Angle.toReal (e.U 1 : Real.Angle) = fracTurn (e.U 1) := by
      unfold fracTurn cis
      rw [Complex.arg_exp_mul_I]; rfl
    have h2 : ((fracTurn (e.U 1) : ℝ) : Real.Angle) = (e.U 1 : Real.Angle) := by
      rw [← h, Real.Angle.coe_toReal]
    obtain ⟨m, h3⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2.symm
    exact ⟨m, by linear_combination h3⟩
  have h0 : (e.U 1 - fracTurn (e.U 1)) / (2 * π) = m := by
    rw [div_eq_iff Real.two_pi_pos.ne']; linear_combination hm
  rw [h0]
  have h1 : rot p v k = e.v 1 - v := rfl
  have h2 : gap p k = e.X 1 := rfl
  have h3 : -e.U 1 = (v + gap p k + (-m : ℤ) * (2 * π)) + rot p v k := by
    rw [h1, h2]; unfold PlaneRay.v PlaneRay.w; push_cast; rw [hm]
    have : fracTurn (fracTurn (e.U 1) + m * (2 * π)) = fracTurn (e.U 1) := by rw [← hm]
    rw [this]; ring
  have h4 : -e.V 1 = (v + (-m : ℤ) * (2 * π)) + rot p v k := by
    have : e.V 1 = e.U 1 + e.X 1 := rfl
    rw [this, neg_add, h3, h2]; ring
  have h5 : e.lifted (ps p).ρ 1 = CircleWord.reciprocal ((v + gap p k + (-m : ℤ) * (2 * π)) + rot p v k)
      ((v + (-m : ℤ) * (2 * π)) + rot p v k) p.ρ := by
    unfold PlaneRay.lifted; rw [h3, h4]; rfl
  rw [fore_mean, h5, harm_turn, harm_period]
  have hC : cst p = (ps p).C + p.d := by
    unfold cst Seed.C Seed.σ ps
    rw [lam_def]; ring
  have hr : (ps p).r = (p.ρ + 2) * lam p.q := rfl
  have hq : (ps p).q = p.q := rfl
  rw [harm_one, harm_one, hC, hr, hq, lam_def]
  rcases eq_or_ne (Real.sqrt p.q) 0 with h0 | h0
  · simp [h0]
  · have := Real.pi_ne_zero
    push_cast
    field_simp; ring

variable {p v k}

/-- **The stub on the sheet of the disc.** -/
theorem stub_sheet (hp : p.good) (hf : reciprocalDisk ((one p k).trace 1) 1 ((one p k).inv 1)) (i : ℤ) {z : ℂ} (hz : z ∈ D \ {0}) :
    ((one p k).addIndex i).mean (ps p) 1 (chart p v k z) + p.d - (one p k).chartTerm (ps p) 1 (chart p v k z) +
      (rot p v k / (2 * π) - N79_1For.whole p k i) * (ps p).r = (fore p v (gap p k)).harmonic p.q (cst p) z := by
  have he : chart p v k z ∈ (one p k).exterior 1 := N79_1For.chart_ext hf hz
  have h1 : ((one p k).addIndex i).mean (ps p) 1 (chart p v k z) = ((one p k).addIndex i).extMean (ps p) 1 (chart p v k z) := ite_eq_left he
  rw [h1, N26_1Fin.extMean_addIndex _ _ _ hp.1.1, turn_exact]
  unfold PlaneRay.extMean N79_1For.whole
  rw [N79_1For.jc_chart hf hz]
  ring

theorem whole_eq (i : ℤ) : N79_1For.whole p k i = i + N79_1For.whole p k 0 := by
  unfold N79_1For.whole; push_cast; ring

/-- **The second line on the sheet of the disc.** `x` is the boundary value of the mean on the sheet of the first line. -/
theorem line_sheet (i j : ℤ) (a : ℝ) (z : ℂ) :
    ((two p k).addIndex j).mean (ps p) a (chart p v k z) - (p.d + i * (ps p).r) + p.d - (one p k).chartTerm (ps p) 1 (chart p v k z) +
      (rot p v k / (2 * π) - N79_1For.whole p k 0) * (ps p).r = lineMean p v k i j a z := by
  unfold lineMean; rw [whole_eq i]; ring

end IGBlueprint.Lib.N79_1Fsv
