import IGBlueprint.Lib.N72_6FinMeaD
import IGBlueprint.Lib.N72_6FinMeaF
import IGBlueprint.Lib.N72_6FinGenVal
import IGBlueprint.Lib.N72_3FinMet
import IGBlueprint.Lib.N72_3FinRnn

/-!
# Node 72.6, `MeanStep`: the mean given the past between the edges

`Tvs`: a disk of the banks, its cell and the traversal by the turned path. `Tvs.inc`: the inclusion in the disc, read in the chart of the cell. `eta`: the logarithm of
the inclusion which belongs to the logarithm of the chart; it tends to the driver at the tip (`Tvs.eta_lim`). `Tvs.lim`: the values of the mean between the edges.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_6Fin.Mea
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_6Fin.Gra IGBlueprint.Lib.N72_6Fin.Fib
open IGBlueprint.Lib.N66_3Fin (rh rh_conf rh_pt Lm Ta dA lift_G)
open IGBlueprint.Lib.N33_1Fin (dh hd hd_dh dh_mem trn one_sub_ne)
open IGBlueprint.Lib.N23_1Fin (AllGen ForceEq)
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverTip)
open IGBlueprint.Lib.N57_2Fin (wp lc)
open IGBlueprint.Lib.N59_2Fin (wc)
open IGBlueprint.Lib.N51_1Fin.Krn (ldW)
open IGBlueprint.Lib.N51_1Fin.Tre (Ck)
open IGBlueprint.Lib.N29_8Fin (Fi Fi_conf Fi_lim)
open IGBlueprint.Lib.N43_5Fin (word)

theorem force_turn {W X : Angle} (h : ForceEq W X) (c : ℝ) : ForceEq (fun t => c + W t) X :=
  ⟨h.cont, h.mem, h.coll, fun t => by have := h.eqn t; show c + W t + X t = c + W 0 + X 0 + _; linarith⟩

/-- The logarithm of the ratio of the turned path. -/
theorem lr_turn {W : Angle} (hA : AllGen W) (c : ℝ) (s : ℝ≥0) {P : ℂ} (hP : P ∈ D) :
    logRatio D (radialInv (fun s => c + W s) s) (-(s:ℝ)) P = logRatio D (radialInv W s) (-(s:ℝ)) (cis (-c) * P) := by
  have hc := RadSew.contW hA.cont s
  have hc' := RadSew.contW (N68_3Fin.allGen_turn hA c).cont s
  obtain ⟨a1, a2, a3⟩ := logRatio_radialInv (W := W) (T := s) hc
  obtain ⟨b1, b2, b3⟩ := logRatio_radialInv (W := fun s => c + W s) (T := s) hc'
  have hm : MapsTo (fun P => cis (-c) * P) D D := fun P hP => N20_1.mem_D_rotate _ hP
  have hn : cis (-c) ≠ 0 := Complex.exp_ne_zero _
  have hcc := N36_2Fin.Rad.cis_mul_neg c
  -- equal off zero, and both sides are continuous
  have key : ∀ P ∈ D, P ≠ 0 → Complex.exp (logRatio D (radialInv (fun s => c + W s) s) (-(s:ℝ)) P) = Complex.exp (logRatio D (radialInv W s) (-(s:ℝ)) (cis (-c) * P)) :=
    fun P hP h0 => by
    rw [b3 P hP, a3 _ (hm hP), ite_eq_right h0, ite_eq_right (mul_ne_zero hn h0), N68_3Fin.inv_turn hA.cont (hA.gen0 s) c (subset_closure hP)]
    rw [div_eq_div_iff h0 (mul_ne_zero hn h0)]
    linear_combination (P * radialInv W s (cis (-c) * P)) * hcc
  have e0 : logRatio D (radialInv (fun s => c + W s) s) (-(s:ℝ)) 0 = logRatio D (radialInv W s) (-(s:ℝ)) (cis (-c) * 0) := by rw [mul_zero, a2, b2]
  refine eq_of_exp_eq_on_D b1.continuousOn (a1.continuousOn.comp (f := fun P => cis (-c) * P) (by fun_prop) hm) (fun P hP => ?_) e0 P hP
  rcases eq_or_ne P 0 with rfl | h0
  · exact congrArg Complex.exp e0
  · exact key P hP h0

/-- The traversal of a cell. -/
abbrev jj (d : RoundCell) (r : Radial) (C : Chamber) : Trg := trv r C (d.f ∘ exchange)

/-- **A disk of the banks with its cell, traversed by the turned path.** -/
structure Tvs (p : ConeProfile) (Z : BankPair) (C : Chamber) (d : RoundCell) (r : Radial) (W : ℝ≥0 → ℝ) : Prop where
  shp : ∃ x, shape p x Z
  mem : C ∈ Z.disks
  fits : Z.fits C d.f
  arg : Lift H (localCoord d.f) d.arg
  trw : Trw (tr r) (jj d r C)
  grd : Grd (tr r) (jj d r C) W

variable {p : ConeProfile} {Z : BankPair} {C : Chamber} {d : RoundCell} {r : Radial} {W : ℝ≥0 → ℝ}

namespace Tvs
variable (h : Tvs p Z C d r W)
include h

theorem gen : AllGen r.W := by
  have := N68_3Fin.allGen_turn h.trw.gen (-π)
  refine (congrArg AllGen (funext fun t => ?_)).mp this
  show -π + (π + r.W t) = _; ring

theorem zero : r.W 0 = 0 := by
  have h1 : π + r.W 0 = 2 * Complex.I.arg := h.trw.start
  rw [Complex.arg_I] at h1; linarith

theorem chart : StripChart (jj d r C).F (jj d r C).C.U (jj d r C).C.enter (jj d r C).C.leave :=
  N15_7Fin.chart_exchange h.fits.1

variable (t : ℝ≥0)

theorem fi_mem {y : ℂ} (hy : y ∈ H) : Fi (hatX (jj d r C)) t y ∈ H := ((Fi_conf h.trw.hval t).2.mapsTo hy).1

theorem gi_mem {y : ℂ} (hy : y ∈ H) : -Gi (jj d r C) t y ∈ D := neg_D.2 (h.grd.loc.inD t hy)

theorem incl {y : ℂ} (hy : y ∈ H) : rh d Complex.I (Fi (hatX (jj d r C)) t y) =
    dh Complex.I (radialInv (tr r).W (globalTime (jj d r C) t) (Gi (jj d r C) t y)) := by
  obtain ⟨x, hx⟩ := h.shp
  have h1 := h.grd.incl t y hy
  exact OnePoint.coe_injective ((rh_pt (cell_cht hx h.mem h.fits) (h.fi_mem t hy)).symm.trans h1)

/-- **The inclusion in the disc, in the chart of the cell.** -/
theorem inc {y : ℂ} (hy : y ∈ H) : radialInv r.W (globalTime (jj d r C) t) (-Gi (jj d r C) t y) =
    ech d (-(Fi (hatX (jj d r C)) t y)⁻¹) := by
  obtain ⟨x, hx⟩ := h.shp
  have hD := h.grd.loc.inD t hy
  have h1 := congrArg (hd Complex.I) (h.incl t hy)
  rw [hd_rh hx h.mem h.fits (h.fi_mem t hy), hd_dh I_H (one_sub_ne (RadSew.radialInv_mem_D h.trw.gen.cont hD)), inv_tr h.gen (subset_closure hD)] at h1
  exact (neg_injective h1).symm

/-- The logarithm of the chart at a point of the frame. -/
def _root_.IGBlueprint.Lib.N72_6Fin.Mea.lgc (d : RoundCell) (X : HalfPath) (t : ℝ≥0) (y : ℂ) : ℂ := coverTurn (localCoord d.f (-(Fi X t y)⁻¹))

/-- The logarithm of the inclusion. -/
def _root_.IGBlueprint.Lib.N72_6Fin.Mea.eta (d : RoundCell) (r : Radial) (C : Chamber) (t : ℝ≥0) (y : ℂ) : ℂ :=
  -Complex.I * (lgc d (hatX (jj d r C)) t y -
    logRatio D (radialInv r.W (globalTime (jj d r C) t)) (-(globalTime (jj d r C) t : ℝ)) (-Gi (jj d r C) t y))

theorem lgc_diff : DifferentiableOn ℂ (lgc d (hatX (jj d r C)) t) H := by
  obtain ⟨x, hx⟩ := h.shp
  exact (turn_inv_diff hx h.mem h.fits).comp (Fi_conf h.trw.hval t).1 fun y hy => h.fi_mem t hy

theorem eta_cont : ContinuousOn (eta d r C t) H := by
  obtain ⟨a1, -, -⟩ := logRatio_radialInv (RadSew.contW h.gen.cont (globalTime (jj d r C) t))
  refine continuousOn_const.mul ((h.lgc_diff t).continuousOn.sub ?_)
  exact a1.continuousOn.comp (h.grd.loc.diff t).continuousOn.neg fun y hy => h.gi_mem t hy

theorem eta_exp {y : ℂ} (hy : y ∈ H) : Complex.exp (Complex.I * eta d r C t y) = -Gi (jj d r C) t y := by
  have hc := RadSew.contW h.gen.cont (globalTime (jj d r C) t)
  obtain ⟨-, -, a3⟩ := logRatio_radialInv hc
  have e1 : ∀ a : ℂ, Complex.I * (-Complex.I * a) = a := fun a => by linear_combination (-a) * Complex.I_mul_I
  have h1 := h.inc t hy
  have h2 : ech d (-(Fi (hatX (jj d r C)) t y)⁻¹) ≠ 0 := Complex.exp_ne_zero _
  have h0 : -Gi (jj d r C) t y ≠ 0 := fun e => h2 (by rw [← h1, e]; exact radialInv_zero hc)
  unfold eta
  rw [e1, Complex.exp_sub, a3 _ (h.gi_mem t hy), ite_eq_right h0, h1]
  show ech d _ / _ = _
  exact div_div_cancel₀ h2

theorem eta_im {y : ℂ} (hy : y ∈ H) : 0 ≤ (eta d r C t y).im := by
  have h1 : ‖Complex.exp (Complex.I * eta d r C t y)‖ < 1 := by rw [h.eta_exp t hy]; exact mem_ball_zero_iff.1 (h.gi_mem t hy)
  rw [Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp] at h1
  simp at h1; exact h1.le

/-- **The lifted tip.** -/
theorem tip_lim : Tendsto (fun y => -Complex.I * lgc d (hatX (jj d r C)) t y) (𝓝[H] (W t : ℂ)) (𝓝 (lc (tr r) (globalTime (jj d r C) t))) := by
  obtain ⟨x, hx⟩ := h.shp
  set j := jj d r C with hj
  have h1 := tip_pt h.trw h.chart h.grd t
  have hcl : ∀ z : ℂ, 0 ≤ z.im → pt z ∈ closure half := fun z hz => N9_4Fin.mem_shut.2 hz
  have hF : ContinuousOn j.F (closure half) := h.chart.1.1.2
  have hFW : 0 ≤ (Fi (hatX j) t (W t)).im := by
    refine ge_of_tendsto ((Complex.continuous_im.tendsto _).comp (Fi_lim h.trw.hval t (W t))) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy using le_of_lt (show 0 < (Fi (hatX j) t y).im from h.fi_mem t hy)
  have h2 : Tendsto (fun y => j.F (pt (Fi (hatX j) t y))) (𝓝[H] (W t : ℂ)) (𝓝 (j.F (pt (Fi (hatX j) t (W t))))) := by
    refine (hF _ (hcl _ hFW)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto _).comp (Fi_lim h.trw.hval t (W t)), ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with y hy using hcl _ (le_of_lt (show 0 < (Fi (hatX j) t y).im from h.fi_mem t hy))
  rw [h1] at h2
  have h3 := (N59_2Fin.continuousAt_wc (N57_2Fin.wp_ne (lc (tr r) (globalTime j t)))).tendsto.comp h2
  rw [N57_2Fin.wc_wp] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hc := cell_cht hx h.mem h.fits
  have hy1 := h.fi_mem t hy
  have hy2 := N47_2FinLaw.conf_neginv.maps hy1
  show value (exchange (d.f (exchange (pt (Fi (hatX j) t y))))) = _
  rw [exch_pt hy1, hc.eq _ hy2, exch_pt (hc.maps hy2)]
  show -(localCoord d.f (-(Fi (hatX j) t y)⁻¹))⁻¹ = -Complex.I * (-Complex.I / _)
  rw [div_eq_mul_inv]; linear_combination (-(localCoord d.f (-(Fi (hatX j) t y)⁻¹))⁻¹) * Complex.I_mul_I

/-- **The logarithm of the inclusion tends to the driver.** -/
theorem eta_lim : Tendsto (eta d r C t) (𝓝[H] (W t : ℂ)) (𝓝 (r.W (globalTime (jj d r C) t) : ℂ)) := by
  set j := jj d r C with hj
  set s := globalTime j t with hs
  have hA := h.trw.gen
  have e1 : ∀ y ∈ H, Complex.exp (Complex.I * (eta d r C t y + π)) = Gi j t y := fun y hy => by
    rw [mul_add, Complex.exp_add, h.eta_exp t hy, show Complex.I * (π : ℂ) = π * Complex.I by ring, Complex.exp_pi_mul_I]; ring
  have key : Tendsto (fun y => eta d r C t y + π) (𝓝[H] (W t : ℂ)) (𝓝 ((tr r).W s : ℂ)) := by
    refine eta_tip hA s ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have := h.eta_im t hy; simpa using this
    · rw [show cis ((tr r).W s) = Gi j t (W t) from (h.grd.loc.tip t).symm]
      refine ((h.grd.loc.cont t (W t : ℂ) (by simp)).mono_left (nhdsWithin_mono _ fun z hz => le_of_lt (show 0 < z.im from hz))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy using (e1 y hy).symm
    · have h1 := (h.tip_lim t).add_const (π : ℂ)
      have e2 : lc (tr r) s + (π : ℂ) = radialCoverInv (tr r).W s ((tr r).W s) := by
        show radialCoverTip (tr r).W s - ((π + r.W 0 : ℝ) : ℂ) + π = _
        rw [h.zero]; push_cast; unfold radialCoverTip; ring
      rw [← hj, ← hs, e2] at h1
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hD := h.grd.loc.inD t hy
      unfold radialCoverInv
      rw [e1 y hy, ← N45_1Fin.logRatio_cover hA s hD]
      have e3 := lr_turn h.gen π s hD
      rw [cis_neg_pi, neg_one_mul] at e3
      rw [show logRatio D (radialInv (tr r).W s) (-(s:ℝ)) (Gi j t y) = _ from e3]
      unfold eta; ring
  have h2 := key.sub_const (π : ℂ)
  have e4 : (((tr r).W s : ℝ) : ℂ) - π = (r.W s : ℂ) := by
    show ((π + r.W s : ℝ) : ℂ) - π = _; push_cast; ring
  rw [e4] at h2
  exact h2.congr fun y => add_sub_cancel_right _ _

end Tvs

end IGBlueprint.Lib.N72_6Fin.Mea
