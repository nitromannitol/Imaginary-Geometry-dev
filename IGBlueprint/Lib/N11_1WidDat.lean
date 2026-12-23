import IGBlueprint.Lib.N11_1FinDat
import IGBlueprint.Lib.N11_1WidPair

/-! # Node 11.1 for wider gates: matching boundary data in two charts -/

set_option autoImplicit false

set_option linter.unusedSectionVars false
noncomputable section

open Filter
open Topology
open Set
open Function
open Metric
open InnerProductSpace
open IGBlueprint.Lib.N11_1FinCov hiding ball_cell cell_log cpt cpt_mem exists_inner exists_local
  exists_log_bound exists_unif exists_uniform slope_int volume_box_ccells wt wt_int wt_le wt_meas
  wt_nonneg
open IGBlueprint.Lib.Wid.N11_1FinCov
open QuantumZipper (H)

namespace IGBlueprint.Lib.Wid.N11_1FinRail

open IGBlueprint.Lib.N11_1FinRail

variable [Tall]

variable {D D' : Set ℂ} {N N' F P P' : ℂ → ℂ}

theorem Pq_real (h : Rail P) : P q = ((P q).re : ℂ) :=
  Complex.ext (by simp) (by
    rw [Complex.ofReal_im]
    exact h.real0 q (by simpa [q] using q_mem) (by simp [q]))

variable {b b' : ℂ → ℝ} {B c : ℝ} {Bad Bad' : Finset ℝ} {h h' : ℝ → ℝ}

theorem be_lim (hP : Rail P) (hb : Dat b B Bad h) {x : ℝ} (hx : x ∉ Bad) (hxq : x ≠ (P q).re) :
    Tendsto (be c P b) (𝓝[H] (x : ℂ)) (𝓝 (bv c P h x)) := by
  refine (hb.lim x hx).sub ?_
  have h1 : Tendsto (fun ζ : ℂ => ζ - P q) (𝓝[H] (x : ℂ)) (𝓝[{z : ℂ | 0 ≤ z.im}] ((x : ℂ) - P q)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto _).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ζ hζ
    have h2 : 0 < ζ.im := hζ
    show 0 ≤ (ζ - P q).im
    rw [Pq_real hP, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact h2.le
  have h3 : (x : ℂ) - P q = ((x - (P q).re : ℝ) : ℂ) := by
    conv_lhs => rw [Pq_real hP]
    push_cast
    ring
  have key : Tendsto (fun ζ : ℂ => (ζ - P q).arg) (𝓝[H] (x : ℂ))
      (𝓝 (if x < (P q).re then Real.pi else 0)) := by
    rcases lt_or_gt_of_ne hxq with h4 | h4
    · rw [ite_eq_left h4]
      have h5 : ((x : ℂ) - P q).re < 0 := by
        rw [h3, Complex.ofReal_re]
        linarith
      have h6 : ((x : ℂ) - P q).im = 0 := by rw [h3, Complex.ofReal_im]
      have := (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero h5 h6).tendsto.comp h1
      rwa [Complex.arg_eq_pi_iff.2 ⟨h5, h6⟩] at this
    · rw [ite_eq_right (not_lt.2 h4.le)]
      have h5 : 0 < ((x : ℂ) - P q).re := by
        rw [h3, Complex.ofReal_re]
        linarith
      have h6 : ((x : ℂ) - P q).im = 0 := by rw [h3, Complex.ofReal_im]
      have := (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h5))).tendsto.comp
        (tendsto_nhds_of_tendsto_nhdsWithin h1)
      rwa [Complex.arg_eq_zero_iff.2 ⟨h5.le, h6⟩] at this
  have h4 := key.const_mul (2 * c)
  have h5 : (if x < (P q).re then 2 * c * Real.pi else 0) =
      2 * c * (if x < (P q).re then Real.pi else 0) := by split_ifs <;> simp
  rw [h5]
  exact h4

end IGBlueprint.Lib.Wid.N11_1FinRail
