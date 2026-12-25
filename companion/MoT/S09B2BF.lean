import MoT.S09B2BB
import MoT.S09B2BC
import MoT.S09B2BE
import MoT.S06O2X
import MoT.Sk08e
import MoT.S03F5D

/-!
# Piece 9b2b, part F: the field built from the paths is the wedge seen from `-D` (`12-inward.tex` lines 50 to 64)

`knw d a` is the part known at the cut, a function of the modes `a`. If `G` is the series of the paths of the coupling, then `G + knw d a` is on `x > 0` the
wedge field seen from `x = -D`, plus the level, plus the harmonic function `dcyM` of the difference of the two sequences of modes at the cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S09B2B

open Anc Anc6 S03F3 S03F5 S03F1 S09D2 S03S2

variable {γ : ℝ}

theorem dcyM_cont (c : ℕ → ℝ) : ContinuousOn (dcyM c) {z | 0 < z.re} := by
  by_cases h : Gr c
  · exact (dcy_cont h).congr fun z hz => dcyM_eq h hz
  · refine continuousOn_const (c := (0 : ℝ)) |>.congr fun z _ => ite_eq_right fun h' => h h'.1

theorem dcyM_right (c : ℕ → ℝ) : ContinuousOn (dcyM c) (points rightStrip) := (dcyM_cont c).mono fun _ hz => right_pos hz

theorem dcyM_bound (c : ℕ → ℝ) {z : ℂ} (hz : 1 ≤ z.re) : |dcyM c z| ≤ (size c).toReal * Real.exp (-(z.re - 1)) := by
  by_cases h : Gr c
  · rw [dcyM_eq h (one_pos.trans_le hz)]; exact dcy_bound h hz
  · rw [show dcyM c z = 0 from ite_eq_right fun h' => h h'.1, abs_zero]; positivity

/-- The part known at the cut, from the modes `a` at the cut. -/
def knw (d : ℝ) (a : ℕ → ℝ) (z : ℂ) : ℝ := a 0 + d * z.re + dcyM (fun m => a (m + 1)) z

theorem knw_cont (d : ℝ) (a : ℕ → ℝ) : ContinuousOn (knw d a) (points rightStrip) :=
  ContinuousOn.add (by fun_prop) (dcyM_right _)

/-! ## The lateral part -/

theorem cosSeries_mov {y : Mds} {Y : HField} (h : CosSeries y Y) (T : ℝ) : CosSeries (movY T y) (S04L4.dil hWin T Y) := by
  refine ⟨fun φ => ?_, fun R => ?_⟩
  · have hc := conf_mul_half (Real.exp_pos T)
    obtain ⟨ψ, hψ, he⟩ := push_eval hc φ
    rw [show S04L4.dil hWin T Y φ = Y ψ from he Y]
    refine (h.sum ψ).congr_fun fun n => ?_
    rw [hψ.integral hc.diff hc.inj hc.maps fun z => y n (Real.log ‖z‖) * Real.cos (((n : ℝ) + 1) * z.arg)]
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
    have h1 : Real.log ‖mulChart (Real.exp T) z‖ = T + Real.log ‖z‖ := by
      show Real.log ‖((Real.exp T : ℝ) : ℂ) * z‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos T),
        Real.log_mul (Real.exp_pos T).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]
    have h2 : (mulChart (Real.exp T) z).arg = z.arg := Complex.arg_real_mul z (Real.exp_pos T)
    rw [h1, h2, movY_apply]
  · obtain ⟨M, h1, h2⟩ := h.tame (R + |T|)
    refine ⟨M, fun i x hx => ?_, h2⟩
    rw [movY_apply]
    exact h1 i _ ((abs_add_le _ _).trans (by linarith))

/-- The lateral modes at one place grow slowly. -/
theorem gr_mov {y : Mds} {Y : HField} (h : CosSeries y Y) (T : ℝ) : Gr fun n => movY T y n 0 := by
  obtain ⟨M, h1, h2⟩ := (cosSeries_mov h T).tame 0
  obtain ⟨C, hC⟩ := h2.tendsto_atTop_zero.bddAbove_range
  refine Gr.of_real (C := C) fun m => ?_
  have h3 := h1 m 0 (by simp)
  have h4 : M m / ((m : ℝ) + 1) ^ 2 ≤ C := hC ⟨m, rfl⟩
  have h5 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
  push_cast
  exact h3.trans ((div_le_iff₀ h5).1 h4)

/-- In the chart `exp`, on `x > 0`. -/
theorem chart_right {X : ℝ → ℝ} (hX : Continuous X) (Y : HField) :
    chg γ rightStrip Complex.exp (radField γ X Y) = comp rightStrip Complex.exp Y + regular rightStrip fun z => X z.re := by
  have h := congrArg (restrictField rightStrip) (S06O2.chg_radField hX γ Y)
  have hc := S06O2.conf_exp
  have hXc : Continuous fun z : ℂ => X z.re := hX.comp Complex.continuous_re
  rw [rest_chg γ hc right_le, rest_add right_le, rest_reg right_le (loc_cont hXc.continuousOn)] at h
  rw [h]; congr 1
  exact Lib.N21_2.restrictField_pullAdd right_le hc.diff hc.inj hc.maps continuousOn_const Y

/-! ## The identity on `x > 0` -/

theorem ident_right {G : Fld rightStrip} {r : HalfPath} {X : ℝ → ℝ} {y : Mds} {Y : HField} {a : ℕ → ℝ} {D d L : ℝ}
    (hG : HalfSeries r (startY (movY (-D) y)) G) (hY : CosSeries y Y) (hX : Continuous X) (ha : Gr fun m => a (m + 1))
    (hr : ∀ u : ℝ≥0, r u = L + X (u - D) - a 0 - d * u) :
    G + regular rightStrip (knw d a) = comp rightStrip Complex.exp (S04L4.dil hWin (-D) Y) + regular rightStrip (fun z => X (-D + z.re)) +
      regular rightStrip fun z => L + dcyM ((fun m => a (m + 1)) - fun n => movY (-D) y n 0) z := by
  set y' := movY (-D) y with hy'
  have hY' := cosSeries_mov hY (-D)
  have hg := gr_mov hY (-D)
  rw [← hy'] at hY' hg
  set c : ℕ → ℝ := fun m => a (m + 1) with hc
  have hV : points rightStrip ⊆ {z | 0 < z.im ∧ z.im < π} := fun z hz => right_im hz
  refine fext fun φ => ?_
  have h1 := chart_half hV hY' φ
  have h2 := dcy_pair hg φ
  have h3 := (hG.sum φ).unique ((h1.sub h2).congr_fun fun n => ?_)
  · have c1 : ContinuousOn (fun z : ℂ => X (-D + z.re)) (points rightStrip) := by fun_prop
    have c2 : ContinuousOn (fun z : ℂ => L + dcyM (c - fun n => y' n 0) z) (points rightStrip) := continuousOn_const.add (dcyM_right _)
    have c3 : ContinuousOn (dcy fun n => y' n 0) (points rightStrip) := (dcy_cont hg).mono fun _ hz => right_pos hz
    have c4 : ContinuousOn (fun z : ℂ => r z.re.toNNReal) (points rightStrip) := by fun_prop
    rw [add_app, add_app, add_app, reg_apply (loc_cont (knw_cont d a)), reg_apply (loc_cont c1), reg_apply (loc_cont c2)]
    have h4 : (∫ z, r z.re.toNNReal * φ z) + ∫ z, knw d a z * φ z =
        ((∫ z, X (-D + z.re) * φ z) + ∫ z, (L + dcyM (c - fun n => y' n 0) z) * φ z) + ∫ z, dcy (fun n => y' n 0) z * φ z := by
      rw [← integral_add (int_test (loc_cont c4) φ) (int_test (loc_cont (knw_cont d a)) φ),
        ← integral_add (int_test (loc_cont c1) φ) (int_test (loc_cont c2) φ),
        ← integral_add (f := fun z => X (-D + z.re) * φ z + (L + dcyM (c - fun n => y' n 0) z) * φ z)
          ((int_test (loc_cont c1) φ).add (int_test (loc_cont c2) φ)) (int_test (loc_cont c3) φ)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : φ z = 0
      · simp [hz]
      · have hp := test_re φ hz
        show r z.re.toNNReal * φ z + knw d a z * φ z = X (-D + z.re) * φ z + (L + dcyM (c - fun n => y' n 0) z) * φ z + dcy (fun n => y' n 0) z * φ z
        unfold knw
        rw [hr, Real.coe_toNNReal _ hp.le, dcyM_eq ha hp, dcyM_eq (ha.sub hg) hp, dcy_sub ha hg hp, neg_add_eq_sub]
        ring
    linarith
  · have i1 : Integrable fun z : ℂ => y' n z.re * Real.cos (((n : ℝ) + 1) * z.im) * φ z := int_mul φ (by fun_prop)
    have i2 : Integrable fun z : ℂ => tm (fun n => y' n 0) n z * φ z := int_mul φ (tm_cont _ n)
    rw [← integral_sub i1 i2]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hz : φ z = 0
    · simp [hz]
    · have hp := test_re φ hz
      have e : startY y' n z.re.toNNReal = y' n z.re - Real.exp (-(((n + 1 : ℕ) : ℝ) * z.re)) * y' n 0 := by
        show y' n (z.re.toNNReal : ℝ) - Real.exp (-(((n + 1 : ℕ) : ℝ) * (z.re.toNNReal : ℝ))) * y' n 0 = _
        rw [Real.coe_toNNReal _ hp.le]
      show startY y' n z.re.toNNReal * _ * φ z = _ - tm (fun n => y' n 0) n z * φ z
      rw [e]; unfold tm
      push_cast
      rw [neg_mul]; ring

/-! ## Back on the half-plane -/

theorem conf_out : Conf Complex.log outH rightStrip := by
  have h := conf_mono Sk08.conf_log out_le
  refine ⟨h.diff, h.inj, fun z hz => ?_⟩
  have h1 := h.maps hz
  rw [points_right]
  rw [points_strip] at h1
  refine ⟨h1, ?_⟩
  rw [Complex.log_re]; exact Real.log_pos (mem_out.1 hz).2

/-- The field outside the unit disk which has the modes `a` at the cut and the fresh part `G`. -/
def glue (γ d : ℝ) (a : ℕ → ℝ) (G : Fld rightStrip) : Fld outH := chg γ outH Complex.log (G + regular rightStrip (knw d a))

theorem exp_log_out (h : HField) : chg γ outH Complex.log (chg γ rightStrip Complex.exp h) = restrictField outH h := by
  have h2 : Conf Complex.exp rightStrip hWin := conf_strip fun z hz => right_im hz
  rw [chg_comp γ h2 conf_out, ← chg_incl γ out_le]
  refine chg_congr' γ (fun z hz => ?_) h
  have h0 : z ≠ 0 := fun h => by have := (mem_out.1 hz).1; simp [h] at this
  exact Complex.exp_log h0

/-- **The coupling, one sample.** -/
theorem ident {G : Fld rightStrip} {r : HalfPath} {X : ℝ → ℝ} {y : Mds} {Y : HField} {a : ℕ → ℝ} {D d L : ℝ}
    (hG : HalfSeries r (startY (movY (-D) y)) G) (hY : CosSeries y Y) (hX : Continuous X) (ha : Gr fun m => a (m + 1))
    (hr : ∀ u : ℝ≥0, r u = L + X (u - D) - a 0 - d * u)
    (hC : ∀ T a : ℝ, chg γ hWin (mulChart (Real.exp T)) (shift (radField γ X Y) (-a)) = radField γ (seenFrom X Y T a).1 (seenFrom X Y T a).2) :
    glue γ d a G = restrictField outH (dl γ (Real.exp (-D)) (radField γ X Y)) +
      regular outH fun z => L + dcyM ((fun m => a (m + 1)) - fun n => movY (-D) y n 0) (Complex.log z) := by
  have h0 : shift (radField γ X Y) (-0) = radField γ X Y := by
    refine fext fun φ => ?_
    rw [S04L4.shift_apply]; simp
  have hX' : Continuous fun x => X (-D + x) - 0 := by fun_prop
  have h1 : dl γ (Real.exp (-D)) (radField γ X Y) = radField γ (fun x => X (-D + x)) (S04L4.dil hWin (-D) Y) := by
    have h := hC (-D) 0
    rw [h0] at h
    refine h.trans ?_
    have e : ((seenFrom X Y (-D) 0).1 : ℝ → ℝ) = fun x => X (-D + x) := by
      show ((toR fun x => X (-D + x) - 0 : C(ℝ, ℝ)) : ℝ → ℝ) = _
      unfold toR; rw [dite_eq_left hX']; funext x; exact sub_zero _
    rw [e]; rfl
  have h2 := chart_right (γ := γ) (X := fun x => X (-D + x)) (by fun_prop) (S04L4.dil hWin (-D) Y)
  unfold glue
  have h3 : ContinuousOn (fun z => L + dcyM ((fun m => a (m + 1)) - fun n => movY (-D) y n 0) z) (points rightStrip) :=
    continuousOn_const.add (dcyM_right _)
  rw [ident_right hG hY hX ha hr, ← h2, ← h1, chg_add γ conf_out _ h3, exp_log_out]

end MoT.S09B2B
