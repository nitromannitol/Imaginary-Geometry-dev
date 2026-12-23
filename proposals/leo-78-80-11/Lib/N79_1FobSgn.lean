import IGBlueprint.Lib.N79_1FogTxt

/-!
# Node 79.1, second line: the sign of the turn in `Matches`

`turn_mean`: the mean of the word `fore` with the constant `cst`, plus whole periods, is the mean of 21.2 for the stopped first line, raised by `d`,
read at the turned point, plus `rot r / 2π`. This is the correction in `Matches`; so its sign and its size are right.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fob

open IGBlueprint IGBlueprint.Lib.N79_1F IGBlueprint.Lib.N79_1Fog

/-- The mean of a word with one force point. -/
theorem harm_one (q C w v ρ : ℝ) (z : ℂ) : (CircleWord.reciprocal w v ρ).harmonic q C z =
    C - (w + ρ * v / 2) / Real.sqrt q - 2 / Real.sqrt q * (1 - z * cis (-w)).arg -
      ρ / Real.sqrt q * (1 - z * cis (-v)).arg := by
  unfold CircleWord.harmonic
  congr 1
  · congr 2
    exact congrArg (fun x => (w + x / 2) / Real.sqrt q) (Fin.sum_univ_one (fun i : Fin 1 =>
      (CircleWord.reciprocal w v ρ).ρ i * (CircleWord.reciprocal w v ρ).v i))
  · exact Fin.sum_univ_one (fun i : Fin 1 =>
      (CircleWord.reciprocal w v ρ).ρ i / Real.sqrt q * (1 - z * cis (-(CircleWord.reciprocal w v ρ).v i)).arg)

/-- A turn of the word by `c` lowers the mean, read at the turned point, by `c (2 + ρ) / (2 √q)`. -/
theorem harm_turn (q C w v ρ c : ℝ) (z : ℂ) : (CircleWord.reciprocal (w + c) (v + c) ρ).harmonic q C (cis c * z) =
    (CircleWord.reciprocal w v ρ).harmonic q C z - c * (2 + ρ) / (2 * Real.sqrt q) := by
  have h : ∀ x : ℝ, cis c * z * cis (-(x + c)) = z * cis (-x) := fun x => by
    rw [mul_comm (cis c), mul_assoc, cis_mul_cis]; congr 2; ring
  rw [harm_one, harm_one, h, h]
  rcases eq_or_ne (Real.sqrt q) 0 with h0 | h0
  · simp [h0]
  · field_simp; ring

theorem lam_def (q : ℝ) : lam q = π / Real.sqrt q := rfl

/-- A whole turn of the word adds a period. -/
theorem harm_period (q C w v ρ : ℝ) (m : ℤ) (z : ℂ) :
    (CircleWord.reciprocal (w + m * (2 * π)) (v + m * (2 * π)) ρ).harmonic q C z =
      (CircleWord.reciprocal w v ρ).harmonic q C z - m * ((ρ + 2) * lam q) := by
  have h := harm_turn q C w v ρ (m * (2 * π)) z
  have h1 : cis (m * (2 * π)) = 1 := by
    unfold cis; push_cast
    rw [show (m * (2 * (π : ℂ)) * Complex.I : ℂ) = m * (2 * π * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h1, one_mul] at h
  rw [h, lam_def]
  rcases eq_or_ne (Real.sqrt q) 0 with h0 | h0
  · simp [h0]
  · field_simp; ring

variable (p : PairParameters) (v : ℝ) (k : Smp p)

/-- The mean of the second line's word at the time 0. -/
theorem fore_mean (z : ℂ) : (fore p v (gap p k)).harmonic p.q (cst p) z =
    (CircleWord.reciprocal (v + gap p k) v p.ρ).harmonic p.q (cst p) z := by
  unfold fore
  rw [forceWord_harmonic]
  have : p.right + p.left + 2 = p.ρ := by unfold PairParameters.ρ; ring
  rw [this]; rfl

/-- **The turn in `Matches`.** `m` is the number of whole turns of the driver at the time 1. -/
theorem turn_mean : ∃ m : ℤ, ∀ z : ℂ, (fore p v (gap p k)).harmonic p.q (cst p) z + m * (ps p).r =
    ((one p k).lifted (ps p).ρ 1).harmonic (ps p).q (ps p).C (cis (rot p v k) * z) + p.d +
      rot p v k * (ps p).r / (2 * π) := by
  set e := one p k with he
  obtain ⟨m, hm⟩ : ∃ m : ℤ, e.U 1 = fracTurn (e.U 1) + m * (2 * π) := by
    have h : Real.Angle.toReal (e.U 1 : Real.Angle) = fracTurn (e.U 1) := by
      unfold fracTurn cis
      rw [Complex.arg_exp_mul_I]; rfl
    have h2 : ((fracTurn (e.U 1) : ℝ) : Real.Angle) = (e.U 1 : Real.Angle) := by
      rw [← h, Real.Angle.coe_toReal]
    obtain ⟨m, h3⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h2.symm
    exact ⟨m, by linear_combination h3⟩
  refine ⟨m, fun z => ?_⟩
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

end IGBlueprint.Lib.N79_1Fob
