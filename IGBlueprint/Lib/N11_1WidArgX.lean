import IGBlueprint.Lib.N11_1FinArg
import IGBlueprint.Lib.N11_1WidArg
import IGBlueprint.Lib.N11_1WidTheX

/-! # Node 11.1 for wider gates: arguments of the derivative of a rail map -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono seg_log)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {P P' : ℂ → ℂ}

/-- Distortion in the lower half. -/
theorem Rail.low_log (h : Rail P) {c z : ℂ} (hc : |c.re| ≤ 18 / 5) (hc' : |c.im| ≤ Hh / 2)
    (hx : |z.re| ≤ 18 / 5) (hy : |z.im| ≤ Hh / 2) :
    ∃ l : ℂ, deriv (rf P) z = deriv (rf P) c * Complex.exp l ∧ ‖l‖ ≤ KW / 2 := by
  obtain ⟨g, -, -, hg⟩ := seg_log (c := c) (v := z - c) (isOpen_box isOpen_J (-Hh) Hh) h.rdiff h.rinj
    (by norm_num : (0 : ℝ) < 2 / 5) (seg_low hc hc' hx hy)
  obtain ⟨h1, h2⟩ := hg 1 (by simp)
  rw [mul_one] at h2
  exact ⟨g 1, by simpa using h1, h2.trans (norm_seg hc hc' hx hy)⟩

/-- **Distortion in the whole rectangle.** -/
theorem Rail.deriv_log (h : Rail P) {z : ℂ} (hz : z ∈ box J 0 Hh) (hx : |z.re| ≤ 18 / 5) :
    ∃ l : ℂ, deriv P z = cf P * Complex.exp l ∧ ‖l‖ ≤ KW := by
  have hK := KW_pos
  have hH := one_le_Hh
  have hHp := Hh_pos
  have q_im : |q.im| ≤ Hh / 2 := by
    rw [show q.im = 0 by simp [q], abs_zero]; positivity
  rcases le_or_gt z.im (Hh / 2) with hy | hy
  · obtain ⟨l, h1, h2⟩ := h.low_log q_re q_im hx (by rwa [abs_of_pos hz.2.1])
    rw [Rail.deriv_up hz.2.1] at h1
    exact ⟨l, h1, h2.trans (by linarith)⟩
  · -- through the middle line and the turned rectangle
    set m : ℂ := ⟨z.re, Hh / 2⟩ with hm
    obtain ⟨l, h1, h2⟩ := h.low_log (z := m) q_re q_im hx (by simp only [hm]; rw [abs_of_pos (by positivity)])
    rw [Rail.deriv_up (show 0 < m.im by simp only [hm]; positivity)] at h1
    have e1 : |(turn m).re| ≤ 18 / 5 := by rw [turn_re, abs_neg]; exact hx
    have e2 : (turn m).im = Hh / 2 := by rw [turn_im]; simp only [hm]; ring
    have e3 : |(turn z).re| ≤ 18 / 5 := by rw [turn_re, abs_neg]; exact hx
    have e4 : (turn z).im = Hh - z.im := turn_im z
    obtain ⟨l', h3, h4⟩ := h.flip.low_log (c := turn m) (z := turn z) e1
      (by rw [e2, abs_of_pos (by positivity)]) e3
      (by rw [e4, abs_of_pos (by linarith [hz.2.2])]; linarith)
    rw [Rail.deriv_up (by rw [e4]; linarith [hz.2.2]), Rail.deriv_up (by rw [e2]; positivity),
      deriv_turn, deriv_turn, turn_turn, turn_turn, neg_mul, neg_inj, h1] at h3
    refine ⟨l + l', ?_, ?_⟩
    · rw [h3, Complex.exp_add]
      show cf P * _ * _ = _
      ring
    · exact (norm_add_le _ _).trans (by linarith)

end IGBlueprint.Lib.Wid.N11_1FinRail
