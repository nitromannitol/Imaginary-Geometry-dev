import IGBlueprint.Lib.PrintedP16CutoffStatements
import IGBlueprint.Lib.N21_1

/-!
# Components cut off by the path: the word of the hull on its two arcs

`wordData` is the piece `WordData`: on each of the two arcs the harmonic function of the word,
plus `a x`, is affine with slope `σ` and does not depend on the time.
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped NNReal Real

namespace IGBlueprint.PrintedIV.Cutoff

open IGBlueprint.Lib

private theorem cis_mul' (a b : ℝ) : cis a * cis b = cis (a + b) := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf

private theorem cis_turn (a : ℝ) : cis (a + 2 * π) = cis a := by
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private theorem arg_of {θ : ℝ} (h₀ : 0 < θ) (h₁ : θ < 2 * π) :
    (1 - cis θ).arg = θ / 2 - π / 2 := Lib.N21_1.arg_one_sub_cis ⟨h₀, h₁⟩

/-- The harmonic function of the lifted word at a point of the circle. -/
theorem harmonic_lifted (p : Seed) (e : PlaneRay) (t x : ℝ) :
    (e.lifted p.ρ t).harmonic p.q p.C (cis x) =
      p.C - (-e.U t + p.ρ * (-(e.U t + e.X t)) / 2) / Real.sqrt p.q -
        2 / Real.sqrt p.q * (1 - cis (x + e.U t)).arg -
        p.ρ / Real.sqrt p.q * (1 - cis (x + (e.U t + e.X t))).arg := by
  unfold PlaneRay.lifted CircleWord.harmonic CircleWord.reciprocal CircleWord.v CircleWord.ρ
    CircleWord.Idx PlaneRay.V
  simp [cis_mul']

theorem wordData : WordData := by
  intro p e t hp hX
  have hq : 0 < p.q := hp.1
  have hs : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hX0 : 0 ≤ e.X t := hX.1
  have hX1 : e.X t ≤ 2 * π := hX.2
  have ha : p.a = p.σ + (p.ρ + 2) * lam p.q / (2 * π) := by
    unfold Seed.a Seed.A Seed.r fullTurn; ring
  have hlam : lam p.q = π / Real.sqrt p.q := rfl
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  constructor
  · intro x hx
    have h1 : -e.U t - e.X t < x := hx.1
    have h2 : x < -e.U t := hx.2
    have e1 : (1 - cis (x + e.U t)).arg = (x + e.U t + 2 * π) / 2 - π / 2 := by
      rw [← cis_turn]; exact arg_of (by linarith) (by linarith)
    have e2 : (1 - cis (x + (e.U t + e.X t))).arg = (x + (e.U t + e.X t)) / 2 - π / 2 :=
      arg_of (by linarith) (by linarith)
    rw [harmonic_lifted, e1, e2, ha, leftData, hlam]
    unfold Seed.C
    field_simp
    ring
  · intro x hx
    have h1 : -e.U t < x := hx.1
    have h2 : x < -e.U t + 2 * π - e.X t := hx.2
    have e1 : (1 - cis (x + e.U t)).arg = (x + e.U t) / 2 - π / 2 :=
      arg_of (by linarith) (by linarith)
    have e2 : (1 - cis (x + (e.U t + e.X t))).arg = (x + (e.U t + e.X t)) / 2 - π / 2 :=
      arg_of (by linarith) (by linarith)
    rw [harmonic_lifted, e1, e2, ha, rightData, hlam]
    unfold Seed.C
    field_simp
    ring

end IGBlueprint.PrintedIV.Cutoff
