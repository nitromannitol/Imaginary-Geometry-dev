import IGBlueprint.Lib.N57_2FinSec
import IGBlueprint.Lib.N57_2FinNr
import IGBlueprint.Lib.N49_2FinDefs
import IGBlueprint.Lib.N59_2FinCovA
import IGBlueprint.Lib.N47_2FinLawAct

/-!
# Node 57.2: the phase of the cover under the lifted chart

`cq v w`: the disk point of the cover point with the coordinate `w = -1/z`. `gi v z`: the point `coverIn v z`. `Bv v z`: the angle which the outward
field of a cell collects at `z`. `phase`: the angle of the lifted chart plus `Bv` at the image is `Bv` plus the angle of the cut.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N57_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem hd_dh)
open IGBlueprint.Lib.N49_1Fin (Cu FF ff tot ld)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N23_1 (radialCoverInv_spec)

/-- The disk point of the cover point `-1/w`. -/
def cq (v w : ℂ) : ℂ := cis (2 * v.arg) * Complex.exp (Complex.I * w)

/-- The point of the half-plane under the cover point `z`. -/
def gi (v z : ℂ) : ℂ := dh v (cq v (-z⁻¹))

/-- The angle which the outward field collects. -/
def Bv (v z : ℂ) : ℝ := coverArgument z - π + 2 * (gi v z).arg

theorem ncis (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; exact_mod_cast Complex.norm_exp_ofReal_mul_I x

theorem cis_ad (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cq_mem {v w : ℂ} (h : w ∈ H) : cq v w ∈ D := by
  show _ ∈ ball (0:ℂ) 1
  rw [mem_ball_zero_iff]; unfold cq
  rw [norm_mul, ncis, one_mul, N23_1Fin.norm_exp_I_mul, Real.exp_lt_one_iff]
  have : 0 < w.im := h
  simpa using this

theorem neg_inv_mem {w : ℂ} (h : w ∈ H) : -w⁻¹ ∈ H := by
  have h1 : 0 < w.im := h
  show 0 < (-w⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 fun e => by rw [e] at h1; exact lt_irrefl _ h1)

theorem neg_inv_inv (w : ℂ) : -(-w⁻¹)⁻¹ = w := by rw [inv_neg, neg_neg, inv_inv]

theorem re_one_sub {q : ℂ} (h : ‖q‖ < 1) : 0 < (1 - q).re := by
  have := (Complex.re_le_norm q); simp only [Complex.sub_re, Complex.one_re]; linarith

theorem arg_small {q : ℂ} (h : ‖q‖ < 1) : |(1 - q).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_one_sub h))

theorem arg_H {z : ℂ} (h : z ∈ H) : 0 < z.arg ∧ z.arg < π := by
  have h1 : 0 < z.im := h
  refine ⟨(Complex.arg_nonneg_iff.2 h1.le).lt_of_ne fun e => ?_, (Complex.arg_le_pi z).lt_of_ne fun e => ?_⟩
  · exact h1.ne' (Complex.arg_eq_zero_iff.1 e.symm).2
  · exact h1.ne' (Complex.arg_eq_pi_iff.1 e).2

/-- The angle of the point under the cover. -/
theorem arg_dh {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) :
    (dh v (cq v w)).arg = v.arg + (1 - Complex.exp (Complex.I * w)).arg - (1 - cq v w).arg := by
  have hE : ‖Complex.exp (Complex.I * w)‖ < 1 := by
    rw [N23_1Fin.norm_exp_I_mul, Real.exp_lt_one_iff]
    have : 0 < w.im := hw
    simpa using this
  have hq := mem_ball_zero_iff.1 (cq_mem (v := v) hw)
  have hv0 := N59_2Fin.ne_zero_of_H hv
  have n1 : 1 - Complex.exp (Complex.I * w) ≠ 0 := fun h => by have := re_one_sub hE; rw [h] at this; exact lt_irrefl _ this
  have n2 : 1 - cq v w ≠ 0 := fun h => by have := re_one_sub hq; rw [h] at this; exact lt_irrefl _ this
  have e : dh v (cq v w) = v * (1 - Complex.exp (Complex.I * w)) / (1 - cq v w) := by
    unfold dh
    congr 1
    have := N59_2Fin.star_mul_cis v
    unfold cq
    linear_combination (-Complex.exp (Complex.I * w)) * this
  have a1 := N47_2FinLaw.argDiv (N47_2FinLaw.argMul (N27_1Fin.argOf_arg hv0) (N27_1Fin.argOf_arg n1)) (N27_1Fin.argOf_arg n2)
  rw [← e] at a1
  have hm := dh_mem hv (cq_mem (v := v) hw)
  have a2 := N27_1Fin.argOf_arg (N59_2Fin.ne_zero_of_H hm)
  have a3 := N49_1Fin.argOf_cis a2 a1
  obtain ⟨b1, b2⟩ := arg_H hm
  obtain ⟨c1, c2⟩ := arg_H hv
  obtain ⟨d1, d2⟩ := abs_lt.1 (arg_small hE)
  obtain ⟨e1, e2⟩ := abs_lt.1 (arg_small hq)
  unfold cis at a3
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 a3
  have hn' : ((dh v (cq v w)).arg : ℂ) = (v.arg + (1 - Complex.exp (Complex.I * w)).arg - (1 - cq v w).arg : ℝ) + n * (2 * π) := by
    refine mul_right_cancel₀ Complex.I_ne_zero ?_
    linear_combination hn
  have hr : (dh v (cq v w)).arg = (v.arg + (1 - Complex.exp (Complex.I * w)).arg - (1 - cq v w).arg) + n * (2 * π) := by exact_mod_cast hn'
  have hp := Real.pi_pos
  have h1 : (n:ℝ) < 1 := by nlinarith
  have h2 : (-1:ℝ) < n := by nlinarith
  have h3 : n = 0 := by
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  rw [h3] at hr; simpa using hr

theorem arg_neg_inv {w : ℂ} (hw : w ∈ H) : (-w⁻¹).arg = π - w.arg := by
  have h1 : 0 < w.im := hw
  have h2 : (w⁻¹).im < 0 := by
    have := neg_inv_mem hw
    have h3 : 0 < (-w⁻¹).im := this
    rw [Complex.neg_im] at h3; linarith
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h2, Complex.arg_inv, ite_eq_right (arg_H hw).2.ne]; ring

/-- The collected angle in the coordinate `-1/z`. -/
theorem Bv_eq {v w : ℂ} (hv : v ∈ H) (hw : w ∈ H) : Bv v (-w⁻¹) = -(2 * π) + 2 * w.arg + w.re + 2 * v.arg - 2 * (1 - cq v w).arg := by
  have e : coverTurn (-w⁻¹) = Complex.I * w := by
    unfold coverTurn
    rw [neg_div_neg_eq, div_inv_eq_mul]
  unfold Bv coverArgument gi
  rw [neg_inv_inv, arg_dh hv hw, e, arg_neg_inv hw]
  simp; ring

theorem Bv_cont {v : ℂ} (hv : v ∈ H) : ContinuousOn (Bv v) H := by
  have h1 : ContinuousOn (fun w => -(2 * π) + 2 * w.arg + w.re + 2 * v.arg - 2 * (1 - cq v w).arg) H := fun w hw => by
    have hw' : 0 < w.im := hw
    have c1 : ContinuousAt Complex.arg w := Complex.continuousAt_arg (Or.inr hw'.ne')
    have c2 : ContinuousAt (fun w => (1 - cq v w).arg) w :=
      ContinuousAt.comp (g := Complex.arg) (f := fun w => 1 - cq v w)
        (Complex.continuousAt_arg (Or.inl (re_one_sub (mem_ball_zero_iff.1 (cq_mem hw))))) (by unfold cq; fun_prop)
    exact ((((continuousAt_const.add (continuousAt_const.mul c1)).add Complex.continuous_re.continuousAt).add continuousAt_const).sub
      (continuousAt_const.mul c2)).continuousWithinAt
  have h2 : ContinuousOn (fun z : ℂ => -z⁻¹) H := N47_2FinLaw.conf_neginv.hol.continuousOn
  refine (h1.comp h2 fun z hz => neg_inv_mem hz).congr fun z hz => ?_
  have := Bv_eq hv (neg_inv_mem hz)
  rw [neg_inv_inv] at this
  exact this

/-! ### The cut -/

theorem gi_mem {v z : ℂ} (hv : v ∈ H) (hz : z ∈ H) : gi v z ∈ H := dh_mem hv (cq_mem (neg_inv_mem hz))

theorem cut_arg {c : OneCut} (h : c.separated) : 2 * c.v.arg = 2 * π - c.V + c.W := by
  obtain ⟨h1, h2⟩ := h
  unfold fullTurn at h2
  have e : c.v.arg = (2 * π - c.gap) / 2 := by
    unfold OneCut.v cis fullTurn
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
    constructor <;> linarith [Real.pi_pos]
  rw [e]; unfold OneCut.gap; ring

variable {c : OneCut} (hc : Cu c) (hA : AllGen c.r.W) (h0 : c.r.W 0 = 2 * c.u.arg)
include hc hA h0

theorem FF_gi {w : ℂ} (hw : w ∈ H) : FF c (gi c.v (-w⁻¹)) = Complex.exp (Complex.I * (w + c.r.W c.t)) := by
  have hq := cq_mem (v := c.v) hw
  unfold FF gi
  rw [neg_inv_inv, hd_dh hc.v_mem (N33_1Fin.one_sub_ne hq)]
  unfold cq
  rw [← mul_assoc, ← cis_ad, cut_arg hc.sep]
  unfold cis
  rw [← Complex.exp_add]
  have e : ((c.V + (2 * π - c.V + c.W) : ℝ) : ℂ) * Complex.I + Complex.I * w = Complex.I * (w + c.r.W c.t) + 2 * π * Complex.I := by
    show ((c.V + (2 * π - c.V + c.r.W c.t) : ℝ) : ℂ) * Complex.I + Complex.I * w = _
    push_cast; ring
  rw [e, Complex.exp_periodic]

theorem inv_gi {w : ℂ} (hw : w ∈ H) : c.r.inv c.t (FF c (gi c.v (-w⁻¹))) = cq c.u (ph c.r.W c.t w) := by
  have h1 := (radialCoverInv_spec hA.cont (hA.gen0 c.t)).2.2.2.2.2.1 (w + c.r.W c.t) (by have : 0 < w.im := hw; simpa using this.le)
  rw [FF_gi hc hA h0 hw]
  show radialInv c.r.W c.t _ = _
  rw [← h1]
  unfold ph cq cis
  rw [← Complex.exp_add, ← h0]
  congr 1; ring

/-- **The chart of the cut under the covers.** -/
theorem ff_gi {z : ℂ} (hz : z ∈ H) : ff c (gi c.v z) = gi c.u (-(ph c.r.W c.t (-z⁻¹))⁻¹) := by
  have := inv_gi hc hA h0 (neg_inv_mem hz)
  rw [neg_inv_inv] at this
  unfold ff
  rw [this]
  show dh c.u _ = dh c.u _
  rw [neg_inv_inv]

/-- **The phase.** -/
theorem phase {w : ℂ} (hw : w ∈ H) : dp c.r.W c.t w + 2 * (w.arg - (ph c.r.W c.t w).arg) + Bv c.u (-(ph c.r.W c.t w)⁻¹) =
    Bv c.v (-w⁻¹) + tot c (gi c.v (-w⁻¹)) := by
  have hp : ph c.r.W c.t w ∈ H := ph_pos hA hw
  have hz := gi_mem hc.v_mem (neg_inv_mem hw)
  have hq := cq_mem (v := c.v) hw
  have e1 : hd c.v (gi c.v (-w⁻¹)) = cq c.v w := by
    unfold gi; rw [neg_inv_inv, hd_dh hc.v_mem (N33_1Fin.one_sub_ne hq)]
  have e2 : (ld c (Complex.exp (Complex.I * (w + c.r.W c.t)))) = logDeriv D (radialInv c.r.W c.t) (-(c.t:ℝ)) (Complex.exp (Complex.I * (w + c.r.W c.t))) := rfl
  unfold tot dp
  rw [Bv_eq hc.u hp, Bv_eq hc.v_mem hw, inv_gi hc hA h0 hw, FF_gi hc hA h0 hw, hc.α_eq hz, e1, cut_arg hc.sep, e2]
  have e3 : c.W = c.r.W c.t := rfl
  have e4 : (w - ph c.r.W c.t w).re = w.re - (ph c.r.W c.t w).re := Complex.sub_re _ _
  rw [e3, e4, h0]; unfold fullTurn; ring

end IGBlueprint.Lib.N57_2Fin
