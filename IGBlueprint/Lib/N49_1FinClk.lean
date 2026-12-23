import IGBlueprint.Lib.N49_1FinMrk

/-!
# Node 49.1, change of the target: the new clock and the new driver

`Old W T ζ y`: the point `ζ` survives the driver `W` up to `T`, with the flow line `y`. `rho` is the clock and `bet` the angle of the new
target, `th` the inverse of the clock, `Wn` the new driver. `Old.sol_new`: flow lines go to flow lines.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N49_1Fin

structure Old (W : Angle) (T : ℝ≥0) (ζ : ℂ) (y : ℝ → ℂ) : Prop where
  cont : Continuous W
  sol : DiskSol W T ζ y

/-- The time held in `[0, T]`. -/
def cl (T : ℝ≥0) (r : ℝ) : ℝ := max 0 (min r T)

def pv (W : Angle) (T : ℝ≥0) (y : ℝ → ℂ) (r : ℝ) : ℂ := y (cl T r) * cis (-W (cl T r).toNNReal)
def rho (W : Angle) (T : ℝ≥0) (y : ℝ → ℂ) (r : ℝ) : ℝ := ∫ s in (0:ℝ)..r, rr (pv W T y s)
def bet (W : Angle) (T : ℝ≥0) (y : ℝ → ℂ) (b₀ : ℝ) (r : ℝ) : ℝ := b₀ + ∫ s in (0:ℝ)..r, bb (pv W T y s)

variable {W : Angle} {T : ℝ≥0} {ζ : ℂ} {y : ℝ → ℂ} {b₀ : ℝ}

theorem cl_mem (r : ℝ) : cl T r ∈ Icc (0:ℝ) T := ⟨le_max_left _ _, max_le T.coe_nonneg (min_le_right _ _)⟩
theorem cl_eq {r : ℝ} (h : r ∈ Icc (0:ℝ) T) : cl T r = r := by
  unfold cl; rw [min_eq_left h.2, max_eq_right h.1]
theorem cont_cl : Continuous (cl T) := continuous_const.max (continuous_id.min continuous_const)

theorem continuous_cis' : Continuous cis := by unfold cis; fun_prop

theorem continuous_rr : ContinuousOn rr {p | ‖p‖ < 1} := by
  unfold rr
  refine ((continuousOn_const.sub Complex.continuous_normSq.continuousOn).div
    (Complex.continuous_normSq.comp (continuous_const.sub continuous_id)).continuousOn fun p hp => ?_).pow 2
  exact fun e => ne_one hp (Complex.normSq_eq_zero.1 e)

theorem continuous_bb : ContinuousOn bb {p | ‖p‖ < 1} := by
  unfold bb
  refine (Complex.continuous_im.comp_continuousOn ?_).neg
  exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) fun p hp => pow_ne_zero 2 (ne_one hp)

theorem rr_low {m : ℝ} (hm : m < 1) {p : ℂ} (hp : ‖p‖ ≤ m) : ((1 - m ^ 2) / 4) ^ 2 ≤ rr p := by
  have h0 := norm_nonneg p
  have hm0 : 0 ≤ m := h0.trans hp
  have h1 : 0 < 1 - m ^ 2 := by nlinarith
  unfold rr
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  have h2 : 1 - m ^ 2 ≤ 1 - Complex.normSq p := by rw [Complex.normSq_eq_norm_sq]; nlinarith
  have h3 : 0 < Complex.normSq (1 - p) := Complex.normSq_pos.2 (ne_one (hp.trans_lt hm))
  have h4 : Complex.normSq (1 - p) ≤ 4 := by
    rw [Complex.normSq_eq_norm_sq]
    have h5 : ‖1 - p‖ ≤ 1 + m := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    have := norm_nonneg (1 - p)
    nlinarith
  rw [div_le_div_iff₀ (by norm_num) h3]
  nlinarith

namespace Old

variable (h : Old W T ζ y)
include h

theorem cont_y : ContinuousOn y (Icc 0 (T:ℝ)) := Lib.diskSol_continuousOn h.sol

theorem y_lt {r : ℝ} (hr : r ∈ Icc (0:ℝ) T) : ‖y r‖ < 1 := mem_ball_zero_iff.1 (h.sol.2.1 hr)

theorem pv_lt (r : ℝ) : ‖pv W T y r‖ < 1 := norm_mul_cis (h.y_lt (cl_mem r)) _

theorem cont_pv : Continuous (pv W T y) := by
  refine (h.cont_y.comp_continuous cont_cl cl_mem).mul (continuous_cis'.comp ?_)
  exact (h.cont.comp (continuous_real_toNNReal.comp cont_cl)).neg

theorem cont_rrp : Continuous fun r => rr (pv W T y r) := continuous_rr.comp_continuous h.cont_pv h.pv_lt
theorem cont_bbp : Continuous fun r => bb (pv W T y r) := continuous_bb.comp_continuous h.cont_pv h.pv_lt

theorem exists_low : ∃ c, 0 < c ∧ ∀ r, c ≤ rr (pv W T y r) := by
  obtain ⟨m, hm, hb⟩ := Lib.diskSol_bound h.sol h.sol
  have h0 : 0 ≤ m := (norm_nonneg _).trans (hb 0 ⟨le_rfl, T.coe_nonneg⟩).1
  refine ⟨((1 - m ^ 2) / 4) ^ 2, by have : 0 < 1 - m ^ 2 := by nlinarith
                                    positivity, fun r => rr_low hm ?_⟩
  unfold pv; rw [norm_mul, norm_cis, mul_one]; exact (hb _ (cl_mem r)).1

theorem rho_deriv (r : ℝ) : HasDerivAt (rho W T y) (rr (pv W T y r)) r :=
  intervalIntegral.integral_hasDerivAt_right (h.cont_rrp.intervalIntegrable _ _) (h.cont_rrp.stronglyMeasurableAtFilter _ _)
    h.cont_rrp.continuousAt

theorem bet_deriv (r : ℝ) : HasDerivAt (bet W T y b₀) (bb (pv W T y r)) r :=
  (intervalIntegral.integral_hasDerivAt_right (h.cont_bbp.intervalIntegrable _ _) (h.cont_bbp.stronglyMeasurableAtFilter _ _)
    h.cont_bbp.continuousAt).const_add b₀

omit h in
theorem _root_.IGBlueprint.Lib.N49_1Fin.rho_zero : rho W T y 0 = 0 := intervalIntegral.integral_same
omit h in
theorem _root_.IGBlueprint.Lib.N49_1Fin.bet_zero : bet W T y b₀ 0 = b₀ := by
  unfold bet; rw [intervalIntegral.integral_same, add_zero]

theorem rho_mono : StrictMono (rho W T y) := by
  obtain ⟨c, hc, hl⟩ := h.exists_low
  exact strictMono_of_hasDerivAt_pos h.rho_deriv fun r => hc.trans_le (hl r)

theorem rho_cont : Continuous (rho W T y) := continuous_iff_continuousAt.2 fun r => (h.rho_deriv r).continuousAt
theorem bet_cont : Continuous (bet W T y b₀) := continuous_iff_continuousAt.2 fun r => (h.bet_deriv r).continuousAt

theorem rho_surj : Function.Surjective (rho W T y) := by
  obtain ⟨c, hc, hl⟩ := h.exists_low
  have hm : Monotone fun r => rho W T y r - c * r := by
    have hd : ∀ r, HasDerivAt (fun r => rho W T y r - c * r) (rr (pv W T y r) - c * 1) r := fun r =>
      (h.rho_deriv r).sub ((hasDerivAt_id r).const_mul c)
    refine monotone_of_deriv_nonneg (fun r => (hd r).differentiableAt) fun r => ?_
    rw [(hd r).deriv]
    have := hl r; linarith
  refine h.rho_cont.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop 0] with r hr
    have := hm hr
    simp only [mul_zero, sub_zero, rho_zero] at this
    simp only [id]; linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hc)
    filter_upwards [eventually_le_atBot 0] with r hr
    have := hm hr
    simp only [mul_zero, sub_zero, rho_zero] at this
    simp only [id]; linarith

end Old

/-- The inverse of the clock. -/
def th (W : Angle) (T : ℝ≥0) (y : ℝ → ℂ) : ℝ → ℝ := Function.invFun (rho W T y)

/-- The new driver. -/
def Wn (W : Angle) (T : ℝ≥0) (y : ℝ → ℂ) (b₀ : ℝ) (σ : ℝ≥0) : ℝ :=
  let s := th W T y σ
  mm (bet W T y b₀ s) (y (cl T s)) (W (cl T s).toNNReal)

namespace Old

variable (h : Old W T ζ y)
include h

theorem rho_th (σ : ℝ) : rho W T y (th W T y σ) = σ := Function.rightInverse_invFun h.rho_surj σ
theorem th_rho (r : ℝ) : th W T y (rho W T y r) = r := Function.leftInverse_invFun h.rho_mono.injective r

theorem th_mono : StrictMono (th W T y) := fun a b hab => by
  rw [← h.rho_mono.lt_iff_lt, h.rho_th, h.rho_th]; exact hab

theorem th_cont : Continuous (th W T y) :=
  h.th_mono.monotone.continuous_of_surjective fun r => ⟨_, h.th_rho r⟩

theorem th_zero : th W T y 0 = 0 := by have := h.th_rho 0; rwa [rho_zero] at this

theorem th_deriv (σ : ℝ) : HasDerivAt (th W T y) (rr (pv W T y (th W T y σ)))⁻¹ σ := by
  obtain ⟨c, hc, hl⟩ := h.exists_low
  exact (h.rho_deriv _).of_local_left_inverse h.th_cont.continuousAt (hc.trans_le (hl _)).ne' (Eventually.of_forall h.rho_th)

theorem rho_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ rho W T y r := by
  have := h.rho_mono.monotone hr; rwa [rho_zero] at this

theorem th_mem {s : ℝ} {σ : ℝ} (hσ : σ ∈ Icc 0 (rho W T y s)) : th W T y σ ∈ Icc 0 s := by
  refine ⟨?_, ?_⟩
  · have := h.th_mono.monotone hσ.1; rwa [h.th_zero] at this
  · have := h.th_mono.monotone hσ.2; rwa [h.th_rho] at this

theorem mm_cont {V : Angle} (hV : Continuous V) : Continuous fun s : ℝ => mm (bet W T y b₀ s) (y (cl T s)) (V (cl T s).toNNReal) := by
  have h1 : Continuous fun s : ℝ => y (cl T s) := h.cont_y.comp_continuous cont_cl cl_mem
  have h2 : Continuous fun s : ℝ => V (cl T s).toNNReal := hV.comp (continuous_real_toNNReal.comp cont_cl)
  refine (h.bet_cont.add h2).add (continuous_const.mul (continuous_iff_continuousAt.2 fun s => ?_))
  have h3 : Continuous fun s : ℝ => 1 - y (cl T s) * cis (-V (cl T s).toNNReal) := continuous_const.sub (h1.mul (continuous_cis'.comp h2.neg))
  exact ContinuousAt.comp (f := fun s : ℝ => 1 - y (cl T s) * cis (-V (cl T s).toNNReal))
    (Complex.continuousAt_arg (slit (norm_mul_cis (h.y_lt (cl_mem s)) _))) h3.continuousAt

theorem Wn_cont : Continuous (Wn W T y b₀) := (h.mm_cont h.cont).comp (h.th_cont.comp NNReal.continuous_coe)

theorem Wn_rho {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) : Wn W T y b₀ (rho W T y s).toNNReal = mm (bet W T y b₀ s) (y s) (W s.toNNReal) := by
  unfold Wn
  rw [Real.coe_toNNReal _ (h.rho_nonneg hs.1), h.th_rho]
  simp only [cl_eq hs]

omit h in
theorem _root_.IGBlueprint.Lib.N49_1Fin.maps_Mb {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) (b : ℝ) : ‖Mb b a z‖ < 1 := by
  have h2 : ‖conj a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz.le).trans_lt ha
  have h1 : 0 < ‖1 - conj a * z‖ := norm_pos_iff.2 (ne_one h2)
  unfold Mb
  rw [norm_div, norm_mul, norm_cis, one_mul, div_lt_one h1, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have ha' : Complex.normSq a < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hz' : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have : Complex.normSq (1 - conj a * z) - Complex.normSq (z - a) = (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  nlinarith [mul_pos (sub_pos.2 ha') (sub_pos.2 hz')]

/-- **Flow lines go to flow lines.** -/
theorem sol_new {s : ℝ≥0} (hs : s ≤ T) {z : ℂ} {x : ℝ → ℂ} (hx : DiskSol W s z x) :
    DiskSol (Wn W T y b₀) (rho W T y s).toNNReal (Mb b₀ ζ z)
      (fun σ => Mb (bet W T y b₀ (th W T y σ)) (y (th W T y σ)) (x (th W T y σ))) := by
  have hsT : (s:ℝ) ≤ T := by exact_mod_cast hs
  have hr0 : 0 ≤ rho W T y s := h.rho_nonneg s.coe_nonneg
  have hm : ∀ σ ∈ Icc (0:ℝ) (rho W T y s).toNNReal, th W T y σ ∈ Icc (0:ℝ) s := fun σ hσ => by
    rw [Real.coe_toNNReal _ hr0] at hσ; exact h.th_mem hσ
  refine ⟨?_, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · simp only [h.th_zero, bet_zero, h.sol.1, hx.1]
  · have h1 := hm σ hσ
    exact mem_ball_zero_iff.2 (maps_Mb (h.y_lt ⟨h1.1, h1.2.trans hsT⟩) (mem_ball_zero_iff.1 (hx.2.1 h1)) _)
  · have h1 := hm σ hσ
    set r := th W T y σ
    have h1T : r ∈ Icc (0:ℝ) T := ⟨h1.1, h1.2.trans hsT⟩
    have hp : pv W T y r = y r * cis (-W r.toNNReal) := by unfold pv; rw [cl_eq h1T]
    have k1 := mob_deriv (S := Icc 0 (s:ℝ)) (s := r) (w := W r.toNNReal) (x := x) (y := y) (b := bet W T y b₀)
      (hx.2.2 r h1) ((h.sol.2.2 r h1T).mono (Icc_subset_Icc_right hsT)) (by rw [← hp]; exact (h.bet_deriv r).hasDerivWithinAt)
      (h.y_lt h1T) (mem_ball_zero_iff.1 (hx.2.1 h1)).le (fun e => by
        have := norm_mul_cis (mem_ball_zero_iff.1 (hx.2.1 h1)) (-W r.toNNReal)
        rw [e, norm_one] at this; exact lt_irrefl _ this)
    have k2 := k1.scomp σ (h.th_deriv σ).hasDerivWithinAt hm
    refine k2.congr_deriv ?_
    have k3 : Wn W T y b₀ σ.toNNReal = mm (bet W T y b₀ r) (y r) (W r.toNNReal) := by
      have := h.Wn_rho (b₀ := b₀) h1T
      rwa [h.rho_th] at this
    obtain ⟨c, hc, hl⟩ := h.exists_low
    have k4 : ((rr (pv W T y r) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc.trans_le (hl r)).ne'
    show (rr (pv W T y r))⁻¹ • _ = Mb (bet W T y b₀ r) (y r) (x r) * radQ (Mb (bet W T y b₀ r) (y r) (x r) * cis (-Wn W T y b₀ σ.toNNReal))
    rw [k3, ← hp, Complex.real_smul, Complex.ofReal_inv, mul_assoc, inv_mul_cancel_left₀ k4]

end Old

end IGBlueprint.Lib.N49_1Fin
