import IGBlueprint.Lib.N11_1FinArg
import IGBlueprint.Lib.N11_1WidThe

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

theorem ball_wide {z : ℂ} (hx : |z.re| ≤ 18 / 5) (hy : |z.im| ≤ Hh / 2) :
    ball z (2 / 5) ⊆ box J (-Hh) Hh := fun v hv => by
  rw [mem_ball, dist_eq_norm] at hv
  have e1 := (Complex.abs_re_le_norm (v - z)).trans_lt hv
  have e2 := (Complex.abs_im_le_norm (v - z)).trans_lt hv
  rw [Complex.sub_re, abs_lt] at e1
  rw [Complex.sub_im, abs_lt] at e2
  rw [abs_le] at hx hy
  have hH := one_le_Hh
  exact ⟨⟨by linarith [e1.1, hx.1], by linarith [e1.2, hx.2]⟩, by linarith [e2.1, hy.1],
    by linarith [e2.2, hy.2]⟩

/-- A segment in the lower half of the rectangle. -/
theorem seg_low {c z : ℂ} (hc : |c.re| ≤ 18 / 5) (hc' : |c.im| ≤ Hh / 2) (hx : |z.re| ≤ 18 / 5)
    (hy : |z.im| ≤ Hh / 2) : ∀ t ∈ Icc (0 : ℝ) 1, ball (c + t * (z - c)) (2 / 5) ⊆ box J (-Hh) Hh :=
  fun t ht => by
  obtain ⟨h1, h2⟩ := seg_pt c (z - c) t
  rw [Complex.sub_re] at h1
  rw [Complex.sub_im] at h2
  rw [abs_le] at hc hc' hx hy
  refine ball_wide ?_ ?_
  · rw [h1, abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  · rw [h2, abs_le]
    constructor <;> nlinarith [ht.1, ht.2]

/-- The constant of distortion along the rectangle. -/
def KW : ℝ := KR * Hh

theorem norm_seg {c z : ℂ} (hc : |c.re| ≤ 18 / 5) (hc' : |c.im| ≤ Hh / 2) (hx : |z.re| ≤ 18 / 5)
    (hy : |z.im| ≤ Hh / 2) : koebeDistExp * ‖z - c‖ / (2 / 5) ≤ KW / 2 := by
  have hH := one_le_Hh
  have h1 : ‖z - c‖ ≤ 9 * Hh := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    have e1 := abs_sub z.re c.re
    have e2 := abs_sub z.im c.im
    linarith
  have h2 := koebeDistExp_pos
  rw [KW, KR, div_le_iff₀ (by norm_num)]
  nlinarith

theorem KW_pos : 0 < KW := mul_pos KR_pos Hh_pos

theorem deriv_turn (P : ℂ → ℂ) (z : ℂ) : deriv (fun w => P (turn w)) z = -deriv P (turn z) :=
  deriv_comp_const_sub P iH z

end IGBlueprint.Lib.Wid.N11_1FinRail
