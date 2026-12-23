import IGBlueprint.Lib.N72_7FinAcnMea
import IGBlueprint.Lib.N72_7FinCcgHdc
import IGBlueprint.Lib.N21_2PullRestrict

/-!
# Node 72.7, `CcpNear`: the chart `kc` near the corner

`kc` is `kh` after the Moebius map `jc z = z / (16 - 2 z)`. So the facts on `kh` of `AbsNear` carry over from the disc of radius `1/2` to the disc of radius `4`: `ct4` is the
coordinate of `kc` on the whole disc, `ca4` its argument.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N72_7Fin.Ccn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_2Fin (Sym lift_mono lift_congr)
open IGBlueprint.Lib.N6_3Nest (cdisk isCompact_cdisk)
open IGBlueprint.Lib.N72_7Fin.Acn
open IGBlueprint.Lib.N72_7Fin.Ccg (jb jb_pt jb_cont jb_inj jb_up jb_cl)

variable {z : ℂ} {ρ τ k : ℝ}

/-- The Moebius map of the corner. -/
def jc (z : ℂ) : ℂ := z / (16 - 2 * z)

theorem jc_den (h : ‖z‖ < 4) : 8 < ‖16 - 2 * z‖ := by
  have h1 := norm_sub_norm_le (16 : ℂ) (2 * z)
  rw [norm_mul] at h1
  norm_num at h1
  linarith

theorem jc_ne (h : ‖z‖ < 4) : 16 - 2 * z ≠ 0 := fun e => by have := jc_den h; rw [e, norm_zero] at this; linarith

theorem jc_lt (h : ‖z‖ < 4) : ‖jc z‖ < 1/2 := by
  have h1 := jc_den h
  unfold jc; rw [norm_div, div_lt_iff₀ (by linarith)]; linarith

theorem jc_im (z : ℂ) : (jc z).im = 16 * z.im / Complex.normSq (16 - 2 * z) := by
  unfold jc
  rw [Complex.div_im]
  have a1 : (16 - 2 * z).re = 16 - 2 * z.re := by simp
  have a2 : (16 - 2 * z).im = -(2 * z.im) := by simp
  rw [a1, a2]; ring

theorem jc_nonneg (h : 0 ≤ z.im) : 0 ≤ (jc z).im := by rw [jc_im]; exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

theorem jc_sym : Sym 4 jc where
  pos := by norm_num
  diff := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => 16 - 2 * z) z := by fun_prop
    exact (differentiableAt_id.div h1 (jc_ne (mem_ball_zero_iff.1 hz))).differentiableWithinAt
  inj := fun a ha b hb e => by
    have e : a / (16 - 2 * a) = b / (16 - 2 * b) := e
    rw [div_eq_div_iff (jc_ne (mem_ball_zero_iff.1 ha)) (jc_ne (mem_ball_zero_iff.1 hb))] at e
    linear_combination e / 16
  real := fun x _ => by rw [jc_im, Complex.ofReal_im, mul_zero, zero_div]
  up := fun _ _ hi => (jb_up hi).1
  zero := by unfold jc; rw [zero_div]

theorem jc_maps : MapsTo jc (ball 0 4) (ball 0 (1/2)) := fun _ hz => mem_ball_zero_iff.2 (jc_lt (mem_ball_zero_iff.1 hz))

/-- The argument of the derivative of `jc`. -/
def jl : ℂ → ℝ := jc_sym.exists_lift.choose

theorem jl_spec : Lift (ball 0 4) jc jl ∧ ∀ x : ℝ, |x| < 4 → jl x = 0 := jc_sym.exists_lift.choose_spec

/-! ### The chart -/

/-- The coordinate of `kc` on the disc. -/
def ct4 (ρ τ : ℝ) (z : ℂ) : ℂ := et ρ τ (jc z)

/-- Its argument. -/
def ca4 (ρ τ : ℝ) (z : ℂ) : ℝ := ea ρ τ (jc z) + jl z

theorem ct4_sym (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : Sym 4 (ct4 ρ τ) := by
  have h := comp_sym (K := et ρ τ) (T := jc) (et_sym h0 h1 hτ) jc_sym jc_maps
  exact h

theorem ca4_lift (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : Lift (ball 0 4) (ct4 ρ τ) (ca4 ρ τ) := by
  obtain ⟨⟨a1, a2⟩, -⟩ := jl_spec
  obtain ⟨b1, b2⟩ := ea_lift h0 h1 hτ
  have hs := et_sym h0 h1 hτ
  refine ⟨(b1.comp jc_sym.diff.continuousOn jc_maps).add a1, fun z hz => ?_⟩
  have h2 : HasDerivAt (ct4 ρ τ) (deriv (et ρ τ) (jc z) * deriv jc z) z := HasDerivAt.comp (h₂ := et ρ τ) z (hs.hasDerivAt (jc_maps hz)) (jc_sym.hasDerivAt hz)
  rw [h2.deriv]
  exact N4_5X.argOf_mul (b2 _ (jc_maps hz)) (a2 z hz)

theorem ca4_real (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {x : ℝ} (hx : |x| < 4) : ca4 ρ τ x = 0 := by
  have h2 : jc x = (((jc x).re : ℝ) : ℂ) := jc_sym.real_eq hx
  have h3 : |(jc x).re| < 1/2 := (Complex.abs_re_le_norm _).trans_lt (jc_lt (by rwa [Complex.norm_real]))
  unfold ca4
  rw [h2, ea_real h0 h1 hτ h3, jl_spec.2 x hx, add_zero]

theorem kc_kh (ρ τ : ℝ) (z : Sph) : kc ρ τ z = kh ρ τ (jb z) := rfl

theorem kc_ct (h : 0 ≤ z.im) (hz : ‖z‖ < 4) : kc ρ τ (pt z) = pt (ct4 ρ τ z) := by
  rw [kc_kh, jb_pt (jc_ne hz)]; exact kh_et (jc_nonneg h) (jc_lt hz)

theorem kc_coord (h : 0 ≤ z.im) (hz : ‖z‖ < 4) : localCoord (kc ρ τ) z = ct4 ρ τ z := congrArg value (kc_ct h hz)

theorem kc_cont (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : ContinuousOn (kc ρ τ) (closure half) := (kh_cont h0 h1 hτ).comp jb_cont.continuousOn fun _ hz => jb_cl hz

theorem kc_inj (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {r : ℝ} (hr : r < 4) : InjOn (kc ρ τ) (pt '' cdisk r) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
  have ha' := ha.2.trans_lt hr
  have hb' := hb.2.trans_lt hr
  rw [kc_ct ha.1 ha', kc_ct hb.1 hb'] at e
  exact congrArg pt ((ct4_sym h0 h1 hτ).inj (mem_ball_zero_iff.2 ha') (mem_ball_zero_iff.2 hb') (OnePoint.coe_injective e))

/-- The argument in `CorReads` is `ca4`. (ADAPTED COPY of `Acn.arg_unique`.) -/
theorem arg_unique (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {b : ℂ → ℝ} (hb : Lift H (localCoord (kc ρ τ)) b)
    (h : Tendsto b (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0)) : EqOn b (ca4 ρ τ) (H ∩ ball 0 2) := by
  set U : Set ℂ := H ∩ ball 0 2 with hU
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hUo : IsOpen U := hH.inter isOpen_ball
  have hUc : Convex ℝ U := (convex_halfSpace_im_gt 0).inter (convex_ball 0 2)
  have l1 : Lift U (ct4 ρ τ) b := lift_congr hUo (lift_mono hb inter_subset_left) fun z hz => kc_coord (le_of_lt hz.1) ((mem_ball_zero_iff.1 hz.2).trans (by norm_num))
  have l2 := lift_mono (ca4_lift h0 h1 hτ) (inter_subset_right.trans (ball_subset_ball (by norm_num)) : U ⊆ _)
  have hc : ∀ z ∈ U, ∀ z' ∈ U, b z - ca4 ρ τ z = b z' - ca4 ρ τ z' := fun z hz z' hz' =>
    N4_1Gap.lifts_sub_const hUc.isPreconnected l1.1 l2.1 (v := deriv (ct4 ρ τ)) (fun t ht => ⟨l1.2 t ht, l2.2 t ht⟩) hz hz'
  have h2 : Tendsto (ca4 ρ τ) (𝓝[U] (0 : ℂ)) (𝓝 0) := by
    have := ((ca4_lift h0 h1 hτ).1.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).tendsto
    have e : ca4 ρ τ 0 = 0 := by simpa using ca4_real h0 h1 hτ (x := 0) (by norm_num)
    rw [e] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto b (𝓝[U] (0 : ℂ)) (𝓝 0) := by
    rw [Complex.ofReal_zero] at h
    exact h.mono_left (nhdsWithin_mono _ inter_subset_left)
  have hne : (𝓝[U] (0 : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    have hp : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
    have hn : ‖((min (ε / 2) 1 : ℝ) : ℂ) * Complex.I‖ = min (ε / 2) 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hp.le]
    refine ⟨((min (ε / 2) 1 : ℝ) : ℂ) * Complex.I, ⟨?_, ?_⟩, ?_⟩
    · show 0 < (((min (ε / 2) 1 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]; exact hp
    · rw [mem_ball_zero_iff, hn]; exact (min_le_right _ _).trans_lt (by norm_num)
    · rw [dist_zero_left, hn]; exact (min_le_left _ _).trans_lt (by linarith)
  intro z hz
  have h4 : Tendsto (fun z' => b z' - ca4 ρ τ z') (𝓝[U] (0 : ℂ)) (𝓝 (b z - ca4 ρ τ z)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with z' hz' using hc z hz z' hz')
  have h5 := tendsto_nhds_unique h4 (h3.sub h2)
  linarith

/-! ### The field in the chart -/

/-- The window in which the curve is read: the half disc of radius `3/2`. -/
abbrev mw : Window := hCap (3/2)

theorem mw_pts : points mw = halfDisk (3/2) := N5_2Fin.points_hCap (3/2)

theorem mw_sub : points mw ⊆ ball (0 : ℂ) 4 := by rw [mw_pts]; exact inter_subset_right.trans (ball_subset_ball (by norm_num))

theorem mw_im {z : ℂ} (h : z ∈ points mw) : 0 < z.im := by rw [mw_pts] at h; exact h.1

theorem cw_pts : points capWin = ball 0 2 ∩ H := rfl

theorem mw_cw : mw ≤ capWin := fun z hz => by
  have h : z ∈ halfDisk (3/2) := by rw [← mw_pts]; exact hz
  exact ⟨ball_subset_ball (by norm_num) h.2, h.1⟩

theorem cw_hw : capWin ≤ hWin := fun _ hz => hz.2

/-- The outward field `g` in the coordinate `ct4`, on `mw`. -/
def rc (k ρ τ : ℝ) (g : HField) : Fld mw := coordField mw (ct4 ρ (ct ρ τ)) (ca4 ρ (ct ρ τ)) (chi k) g

theorem rc_meas (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℝ) : Measurable fun q : HField × ℝ => rc k ρ q.2 q.1 := by
  have hs := fun τ => ct4_sym h0 h1 (ct_good ρ τ)
  have hl := fun τ => ca4_lift h0 h1 (ct_good ρ τ)
  have hC : Measurable fun τ : ℝ => ((ct ρ τ : ℝ) : ℂ) := Complex.measurable_ofReal.comp (ct_meas ρ)
  refine N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := mw) (fun τ => ct4 ρ (ct ρ τ)) (fun τ z => -chi k * ca4 ρ (ct ρ τ) z)
    (fun τ => (hs τ).diff.mono mw_sub) (fun τ => (hs τ).inj.mono mw_sub) (fun τ z hz => (hs τ).up z (mw_sub hz) (mw_im hz)) (fun z _ => ?_)
    (fun τ => continuousOn_const.mul ((hl τ).1.mono mw_sub)) fun z _ => ?_
  · exact measurable_const.div (measurable_const.sub (hC.mul_const _))
  · refine measurable_const.mul (Measurable.add_const (measurable_const.sub (measurable_const.mul (Complex.measurable_arg.comp (measurable_const.sub (hC.mul_const _))))) _)

/-- **What `CorReads` says on the smaller window.** -/
theorem reads_eq (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {F : Fld capWin} {g : HField} (h : CorReads k ρ τ F g) :
    restrictField mw F = rc k ρ τ (centeredOut k g) := by
  obtain ⟨b, hb, hl, rfl⟩ := h
  have he := arg_unique h0 h1 hτ hb (hl 0 ⟨by norm_num, by norm_num⟩)
  have hs := ct4_sym h0 h1 hτ
  have hsub : points capWin ⊆ ball (0:ℂ) 4 := fun z hz => ball_subset_ball (by norm_num) hz.1
  have hcw : ∀ z ∈ points capWin, z ∈ H ∩ ball (0:ℂ) 2 := fun z hz => ⟨hz.2, hz.1⟩
  have e : coordField capWin (localCoord (kc ρ τ)) b (chi k) (centeredOut k g) = coordField capWin (ct4 ρ τ) (ca4 ρ τ) (chi k) (centeredOut k g) :=
    N14_1.pullAdd_congrOn (fun z hz => kc_coord (le_of_lt (hcw z hz).1) (mem_ball_zero_iff.1 (hsub hz))) (fun z hz => congrArg (-chi k * ·) (he (hcw z hz))) _
  rw [e]
  unfold rc; rw [ct_eq hτ]
  exact N21_2.restrictField_pullAdd (U := hWin) mw_cw (hs.diff.mono hsub) (hs.inj.mono hsub) (fun z hz => hs.up z (hsub hz) (hcw z hz).1)
    (continuousOn_const.mul ((ca4_lift h0 h1 hτ).1.mono hsub)) _

end IGBlueprint.Lib.N72_7Fin.Ccn
