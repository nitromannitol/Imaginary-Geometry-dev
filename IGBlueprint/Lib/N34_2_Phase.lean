import IGBlueprint.S34InwardData
import IGBlueprint.Lib.N21_3Center

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2
variable {p : Seed}

/-- 34.2/03. -/
theorem Phase (hq : 0 < p.q) (e : Inward) (s : ℝ) (i j : ℤ) (C : ℝ) :
    (e.word p s i).harmonic p.q C 0 =
      C - (e.w s + i*fullTurn)/Real.sqrt p.q -
        p.ρ/(2*Real.sqrt p.q)*(e.v s+i*fullTurn) ∧
    ∀ z, (e.word p s i).harmonic p.q C z =
      (e.word p s j).harmonic p.q C z - ((i-j : ℤ) : ℝ)*p.r := by
  have h0 : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hcis : ∀ (x : ℝ) (n : ℤ), cis (-(x + n*fullTurn)) = cis (-x) := by
    intro x n
    have h1 : Complex.exp (-((n:ℂ) * (2 * π)) * Complex.I) = 1 := by
      rw [show -((n:ℂ) * (2*π)) * Complex.I = ((-n : ℤ) : ℂ) * (2*π*Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    unfold cis fullTurn
    push_cast
    rw [neg_add, add_mul, Complex.exp_add, h1, mul_one]
  have hH : ∀ (n : ℤ) (z : ℂ), (e.word p s n).harmonic p.q C z =
      C - ((e.w s + n*fullTurn) + p.ρ*(e.v s + n*fullTurn)/2)/Real.sqrt p.q -
        2/Real.sqrt p.q * (1 - z * cis (-(e.w s))).arg -
        p.ρ/Real.sqrt p.q * (1 - z * cis (-(e.v s))).arg := by
    intro n z
    have h1 : (∑ k, (e.word p s n).ρ k * (e.word p s n).v k) = p.ρ * (e.v s + n*fullTurn) :=
      Fin.sum_univ_one (fun k : Fin 1 => (e.word p s n).ρ k * (e.word p s n).v k)
    have h2 : (∑ k, (e.word p s n).ρ k / Real.sqrt p.q *
          (1 - z * cis (-(e.word p s n).v k)).arg) =
        p.ρ / Real.sqrt p.q * (1 - z * cis (-(e.v s + n*fullTurn))).arg :=
      Fin.sum_univ_one (fun k : Fin 1 => (e.word p s n).ρ k / Real.sqrt p.q *
        (1 - z * cis (-(e.word p s n).v k)).arg)
    unfold CircleWord.harmonic
    rw [h1, h2]
    have h3 : (e.word p s n).w = e.w s + n*fullTurn := rfl
    rw [h3, hcis, hcis]
  refine ⟨?_, fun z => ?_⟩
  · refine (N21_3.harmonic_reciprocal_zero p.q C _ _ p.ρ).trans ?_
    ring
  · rw [hH i z, hH j z]
    have hπ := Real.pi_ne_zero
    unfold Seed.r IGBlueprint.lam InteractingSLE.sleLambda fullTurn
    push_cast
    field_simp
    ring

end IGBlueprint.Lib.N34_2
