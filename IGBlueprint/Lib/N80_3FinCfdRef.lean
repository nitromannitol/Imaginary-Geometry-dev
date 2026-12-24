import IGBlueprint.Lib.N80_3FinColPts
import IGBlueprint.Lib.N80_3FinDet
import IGBlueprint.Lib.N34_5FinDskLaw
import IGBlueprint.Lib.N27_5BankValue

/-!
# Node 80.3, the field in the collar: the mean of the reference field

`ref_cis`: its values on the circle. `ref_bound`: a bound in the whole plane. `left_ref`: they are the values of the inner edge of the cut.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open scoped Real

namespace IGBlueprint.Lib.N80_3Fin.Cfd

open Col

theorem arg_circle {s : ℝ} (h : s ∈ Ioo 0 (2 * π)) (n : ℤ) : (1 - cis (s + n * (2 * π))).arg = s / 2 - π / 2 := by
  have h2 : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hs : 0 < Real.sin (s / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
  have e : (1 : ℂ) - cis (s + n * (2 * π)) = ((2 * Real.sin (s / 2) : ℝ) : ℂ) * (Real.cos (s / 2 - π / 2) + Real.sin (s / 2 - π / 2) * I) := by
    have hc : cis (s + n * (2 * π)) = cis s := by
      rw [cis, cis, show (((s + n * (2 * π) : ℝ)) : ℂ) * I = s * I + n * (2 * π * I) by push_cast; ring, exp_add,
        exp_int_mul_two_pi_mul_I, mul_one]
    rw [hc, cis, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    have h3 : Real.cos s = 1 - 2 * Real.sin (s / 2) ^ 2 := by
      have := Real.cos_two_mul' (s / 2)
      rw [show 2 * (s / 2) = s by ring, Real.cos_sq'] at this; linarith
    have h4 : Real.sin s = 2 * Real.sin (s / 2) * Real.cos (s / 2) := by
      have := Real.sin_two_mul (s / 2)
      rwa [show 2 * (s / 2) = s by ring] at this
    apply Complex.ext
    · simp [-ofReal_sin, -ofReal_cos]; rw [h3]; ring
    · simp [-ofReal_sin, -ofReal_cos]; rw [h4]
  rw [e, arg_real_mul _ (mul_pos two_pos hs), ofReal_cos, ofReal_sin]
  exact arg_cos_add_sin_mul_I ⟨by linarith [h.1], by linarith [h.2]⟩

theorem ref_eq (q ρ w x : ℝ) (z : ℂ) : (refWord ρ w x).harmonic q (refC q ρ) z =
    refC q ρ - (w + ρ * (w - x) / 2) / √q - 2 / √q * (1 - z * cis (-w)).arg - ρ / √q * (1 - z * cis (-(w - x))).arg :=
  N34_5FinDsk.harm_rec q (refC q ρ) w (w - x) ρ z

/-- A bound of the reference mean for bounded marks. -/
def refB (q ρ : ℝ) : ℝ := |refC q ρ| + (2 * π + |ρ| * (4 * π) / 2) / √q + 2 / √q * π + |ρ| / √q * π

theorem ref_bound {q ρ w x : ℝ} (hw : |w| ≤ 2 * π) (hx : x ∈ Ioo 0 fullTurn) (z : ℂ) :
    |(refWord ρ w x).harmonic q (refC q ρ) z| ≤ refB q ρ := by
  have hs : 0 ≤ √q := Real.sqrt_nonneg q
  have hx' : x < 2 * π := hx.2
  have h1 : |w - x| ≤ 4 * π := by
    have := abs_le.1 hw
    rw [abs_le]; constructor <;> linarith [hx.1, this.1, this.2]
  have h2 : |(w + ρ * (w - x) / 2) / √q| ≤ (2 * π + |ρ| * (4 * π) / 2) / √q := by
    rw [abs_div, abs_of_nonneg hs]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hw ?_)) hs
    rw [abs_div, abs_mul, abs_of_pos (two_pos (α := ℝ))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) two_pos.le
  have h3 : |2 / √q * (1 - z * cis (-w)).arg| ≤ 2 / √q * π := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / √q)]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (by positivity)
  have h4 : |ρ / √q * (1 - z * cis (-(w - x))).arg| ≤ |ρ| / √q * π := by
    rw [abs_mul, abs_div, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (by positivity)
  rw [ref_eq]
  have h5 := le_abs_self (refC q ρ)
  have h6 := neg_abs_le (refC q ρ)
  have h2' := abs_le.1 h2
  have h3' := abs_le.1 h3
  have h4' := abs_le.1 h4
  unfold refB
  rw [abs_le]
  constructor <;> linarith [h2'.1, h2'.2, h3'.1, h3'.2, h4'.1, h4'.2]

theorem cis_mul (a b : ℝ) : cis a * cis b = cis (a + b) := by
  rw [cis, cis, cis, ← exp_add]; congr 1; push_cast; ring

/-- **The values on the circle**, at the angle `w - σ - 2 π n`. -/
theorem ref_cis {p : PairParameters} (hp : p.good) {w x σ : ℝ} (hσ : σ ∈ Ioo 0 (2 * π)) (hx : x ∈ Ioo 0 (2 * π)) (hne : σ ≠ x) (n : ℤ) :
    (refWord p.ρ w x).harmonic p.q (refC p.q p.ρ) (cis (w - σ - n * (2 * π))) =
      π * chi p.q / 2 + (if σ < x then -lam p.q else lam p.q - p.r) - n * p.r - AnnularCut.γ p * (w - σ - n * (2 * π)) := by
  have hq : 0 < √p.q := Real.sqrt_pos.2 hp.1.1
  have hpi := Real.pi_pos
  have hlam : lam p.q = π / √p.q := rfl
  have hl0 : lam p.q ≠ 0 := by rw [hlam]; positivity
  have hrho : p.r = lam p.q * (p.ρ + 2) := by
    unfold PairParameters.ρ PairParameters.left PairParameters.right
    field_simp; ring
  have hγ : AnnularCut.γ p = (p.ρ + 2) / (2 * √p.q) := by
    unfold AnnularCut.γ fullTurn; rw [hrho, hlam]; field_simp
  have hC : refC p.q p.ρ = π * chi p.q / 2 - p.ρ * π / (2 * √p.q) := rfl
  have e1 : cis (w - σ - n * (2 * π)) * cis (-w) = cis ((2 * π - σ) + (-n - 1 : ℤ) * (2 * π)) := by
    rw [cis_mul]; congr 1; push_cast; ring
  rw [ref_eq, e1, arg_circle ⟨by linarith [hσ.2], by linarith [hσ.1]⟩, hC, hγ, hrho, hlam]
  split_ifs with h
  · have e2 : cis (w - σ - n * (2 * π)) * cis (-(w - x)) = cis ((x - σ) + (-n : ℤ) * (2 * π)) := by
      rw [cis_mul]; congr 1; push_cast; ring
    rw [e2, arg_circle ⟨by linarith, by linarith [hσ.1, hx.2]⟩]
    field_simp; ring
  · have h' : x < σ := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hne)
    have e2 : cis (w - σ - n * (2 * π)) * cis (-(w - x)) = cis ((x - σ + 2 * π) + (-n - 1 : ℤ) * (2 * π)) := by
      rw [cis_mul]; congr 1; push_cast; ring
    rw [e2, arg_circle ⟨by linarith [hσ.2, hx.1], by linarith⟩]
    field_simp; ring

/-- The height of the inner edge at `driver + s + 2 π n`. -/
theorem left_eq (p : PairParameters) (I : AnnularCut) {s : ℝ} (hs : s ∈ Ioo 0 (2 * π)) (n : ℤ) :
    I.leftHeight p (I.driver + s + n * (2 * π)) =
      -π * chi p.q / 2 + (if s < I.force - I.driver then -lam p.q else lam p.q - p.r) - n * p.r := by
  have h2 : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hf : ⌊(I.driver + s + n * (2 * π) - I.driver) / fullTurn⌋ = n := by
    have e : (I.driver + s + n * (2 * π) - I.driver) / fullTurn = s / (2 * π) + n := by
      unfold fullTurn; field_simp; ring
    rw [e, Int.floor_add_intCast, Int.floor_eq_zero_iff.2 ⟨div_nonneg hs.1.le h2.le, (div_lt_one h2).2 hs.2⟩, zero_add]
  unfold AnnularCut.leftHeight
  simp only [hf]
  have e : (I.driver + s + n * (2 * π) - fullTurn * n < I.force) ↔ s < I.force - I.driver := by
    unfold fullTurn; constructor <;> intro h <;> linarith
  simp only [e]

end IGBlueprint.Lib.N80_3Fin.Cfd
