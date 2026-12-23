import IGBlueprint.Lib.N11_1FinPole
import IGBlueprint.Lib.N11_1WidPole
import IGBlueprint.Lib.N11_1WidRailX

/-! # Node 11.1 for wider gates: moving the pole to a point of the rail -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open QuantumZipper.CA.Koebe (koebeCovConst koebeCovConst_pos koebeDistExp koebeDistExp_pos)
open IGBlueprint.Lib.N11_1FinCov (box isOpen_box box_mono)
open scoped ComplexConjugate

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {P P' : ℂ → ℂ}

/-! ### The pole -/

theorem Rail.cf_ne (h : Rail P) : cf P ≠ 0 := fun h0 => by
  have := (h.dpos q_mem).1
  rw [show deriv (rf P) ((7 / 2 : ℝ) : ℂ) = cf P from rfl, h0] at this
  exact lt_irrefl _ this

theorem Rail.cf_real (h : Rail P) : cf P = ((cf P).re : ℂ) :=
  Complex.ext rfl (by rw [Complex.ofReal_im]; exact (h.dpos q_mem).2)

theorem Rail.cf_pos (h : Rail P) : 0 < (cf P).re := (h.dpos q_mem).1

theorem ball_q {ρ : ℝ} (hρ : ρ ≤ 1 / 2) : ball q ρ ⊆ box J (-Hh) Hh := fun z hz => by
  rw [mem_ball, dist_eq_norm] at hz
  have e1 := (Complex.abs_re_le_norm (z - q)).trans_lt hz
  have e2 := (Complex.abs_im_le_norm (z - q)).trans_lt hz
  simp only [Complex.sub_re, Complex.sub_im, q, Complex.ofReal_re, Complex.ofReal_im, abs_lt] at e1 e2
  have hH := one_le_Hh
  exact ⟨⟨by linarith [e1.1], by linarith [e1.2]⟩, by linarith [e2.1], by linarith [e2.2]⟩

/-- **The quarter bound at the pole.** -/
theorem Rail.far (h : Rail P) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) {ζ : ℂ}
    (hζ : ζ ∉ rf P '' ball q ρ) : koebeCovConst * ρ * ‖cf P‖ ≤ ‖ζ - P q‖ := by
  have h1 := QuantumZipper.CA.Koebe.koebeCovConst_mul_le_infDist_of_mem (h.rdiff.mono (ball_q hρ))
    (h.rinj.mono (ball_q hρ)) (mem_ball_self hρ0)
  rw [dist_self, sub_zero, rf_q] at h1
  refine h1.trans ((infDist_le_dist_of_mem hζ).trans_eq ?_)
  rw [dist_eq_norm, norm_sub_rev]

theorem Rail.far_box (h : Rail P) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) {z : ℂ}
    (hz : z ∈ box J (-Hh) Hh) (hzq : z ∉ ball q ρ) :
    koebeCovConst * ρ * ‖cf P‖ ≤ ‖rf P z - P q‖ := by
  refine h.far hρ0 hρ ?_
  rintro ⟨w, hw, he⟩
  exact hzq (h.rinj (ball_q hρ hw) hz he ▸ hw)

theorem Rail.far_up (h : Rail P) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 2) {ζ : ℂ} (hζ : 0 < ζ.im)
    (hn : ζ ∉ P '' (box J 0 Hh ∩ ball q ρ)) : koebeCovConst * ρ * ‖cf P‖ ≤ ‖ζ - P q‖ := by
  refine h.far hρ0 hρ ?_
  rintro ⟨w, hw, he⟩
  have hwb := ball_q hρ hw
  rcases le_or_gt w.im 0 with h0 | h0
  · rcases eq_or_lt_of_le h0 with h1 | h1
    · rw [rf_up h1.ge] at he
      rw [← he, h.real0 w hwb.1 h1] at hζ
      exact lt_irrefl _ hζ
    · rw [← he] at hζ
      exact absurd (h.rf_neg hwb h1) (not_lt.2 hζ.le)
  · rw [rf_up h0.le] at he
    exact hn ⟨w, ⟨⟨hwb.1, h0, hwb.2.2⟩, hw⟩, he⟩

theorem Rail.mv_le (h : Rail P) {ζ : ℂ} (hb : koebeCovConst * (1 / 4) * ‖cf P‖ ≤ ‖ζ - P q‖) :
    ‖mv P ζ‖ ≤ CT := by
  have h1 := norm_pos_iff.2 h.cf_ne
  have h2 := koebeCovConst_pos
  have h3 : 0 < koebeCovConst * (1 / 4) * ‖cf P‖ := by positivity
  rw [mv, norm_div, norm_neg, div_le_iff₀ (h3.trans_le hb)]
  calc ‖cf P‖ = CT * (koebeCovConst * (1 / 4) * ‖cf P‖) := by
        rw [CT]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hb CT_pos.le

end IGBlueprint.Lib.Wid.N11_1FinRail
