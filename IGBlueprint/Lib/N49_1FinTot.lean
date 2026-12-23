import IGBlueprint.Lib.N49_1FinCha
import IGBlueprint.Lib.N21_1DiskLog
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N24_5J
import IGBlueprint.Lib.N24_5I

/-!
# Node 49.1: the field of a cut in one step

`tot a` is the real lift of the angle of the chart `ff a` which the definitions of the fields choose. `field_eq`: the field of the cut is the
coordinate change of `g` by `ff a` with this lift. `chartStep`: the step `ChartStep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace IGBlueprint.Lib.N49_1Fin

open IGBlueprint.Lib.N33_1Fin (dh hd dh_mem sub_star_ne sub_star_ne' one_sub_ne hasDerivAt_dh)

theorem argOf_pos {c x : ℝ} (hc : 0 < c) : ArgOf x ((c:ℂ) * cis x) := by
  have h1 : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  refine ⟨mul_ne_zero h1 (cis_ne x), ?_⟩
  rw [norm_mul, norm_cis, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]

theorem ArgOf.mul' {x x' : ℝ} {w w' : ℂ} (h : ArgOf x w) (h' : ArgOf x' w') : ArgOf (x + x') (w * w') := by
  have e : w * w' = ((‖w‖ * ‖w'‖ : ℝ) : ℂ) * cis (x + x') := by
    conv_lhs => rw [h.2, h'.2]
    rw [cis_add]; push_cast; ring
  rw [e]; exact argOf_pos (mul_pos (norm_pos_iff.2 h.1) (norm_pos_iff.2 h'.1))

theorem argOf_exp (l : ℂ) : ArgOf l.im (Complex.exp l) := by
  have : Complex.exp l = ((Real.exp l.re : ℝ) : ℂ) * cis l.im := by
    unfold cis; rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  rw [this]; exact argOf_pos (Real.exp_pos _)

theorem sq_eq (q : ℂ) : q ^ 2 = ((‖q‖ ^ 2 : ℝ) : ℂ) * cis (2 * q.arg) := by
  have h2 : q = ‖q‖ * cis q.arg := (Complex.norm_mul_exp_arg_mul_I q).symm
  conv_lhs => rw [h2]
  rw [two_mul, cis_add]; push_cast; ring

theorem cis_half : cis (π/2) = Complex.I := by unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I

theorem sub_star_eq (u : ℂ) : u - star u = ((2 * u.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [two_mul]

/-- The angle of the derivative of `dh u`. -/
theorem argOf_dh {u p : ℂ} (hu : u ∈ H) (hp : 1 - p ≠ 0) : ArgOf (π/2 - 2 * (1 - p).arg) ((u - star u) / (1 - p) ^ 2) := by
  have h1 : 0 < u.im := hu
  have h2 : 0 < ‖1 - p‖ := norm_pos_iff.2 hp
  have h3 : ((‖1 - p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have e : (u - star u) / (1 - p) ^ 2 = ((2 * u.im / ‖1 - p‖ ^ 2 : ℝ) : ℂ) * cis (π/2 - 2 * (1 - p).arg) := by
    have h4 := cis_ne (2 * (1 - p).arg)
    rw [sq_eq, sub_star_eq, sub_eq_add_neg (π/2), cis_add, cis_neg, cis_half, Complex.ofReal_div]
    field_simp
  rw [e]; exact argOf_pos (by positivity)

/-- **Two continuous lifts of one angle.** -/
theorem lift_uniq {c c' : ℂ → ℝ} (hc : ContinuousOn c H) (hc' : ContinuousOn c' H) (h : ∀ z ∈ H, cis (c z) = cis (c' z))
    {p : ℂ} (hp : p ∈ H) (h0 : c p = c' p) : EqOn c c' H := by
  intro z hz
  set L : ℝ → ℂ := fun t => p + ((projIcc (0:ℝ) 1 zero_le_one t : ℝ) : ℂ) * (z - p)
  have hL : ∀ t, L t ∈ H := fun t => by
    have h1 : (0:ℝ) < p.im := hp
    have h2 : (0:ℝ) < z.im := hz
    obtain ⟨h3, h4⟩ := (projIcc (0:ℝ) 1 zero_le_one t).2
    set s := ((projIcc (0:ℝ) 1 zero_le_one t : ℝ))
    show 0 < (p + (s:ℂ) * (z - p)).im
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im]
    rcases h3.eq_or_lt with h5 | h5
    · rw [← h5]; linarith
    · nlinarith
  have hLc : Continuous L := continuous_const.add ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_projIcc)).mul continuous_const)
  have h5 : L 0 = p := by show p + _ * _ = p; rw [projIcc_left]; simp
  have h6 : L 1 = z := by show p + _ * _ = z; rw [projIcc_right]; simp
  have key := N24_5.eq_of_cis_comp (hc.comp_continuous hLc hL) (hc'.comp_continuous hLc hL) (fun x => h _ (hL x)) (by
    show c (L 0) = c' (L 0); rw [h5, h0])
  have := congrFun key 1
  simp only [Function.comp_apply, h6] at this
  exact this

theorem argOf_cis {x y : ℝ} {w : ℂ} (h : ArgOf x w) (h' : ArgOf y w) : cis x = cis y :=
  mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h.1)) (h.2.symm.trans h'.2)

/-! ### The cut -/

variable {a : OneCut}

/-- The logarithm of the derivative of the inverse radial map. -/
def ld (a : OneCut) : ℂ → ℂ := logDeriv D (a.r.inv a.t) (-(a.t:ℝ))

/-- The angle of the chart of the cut. -/
def tot (a : OneCut) (z : ℂ) : ℝ := (π/2 - 2 * (1 - a.r.inv a.t (FF a z)).arg) + (ld a (FF a z)).im + a.α z

namespace Cu

variable (h : Cu a)
include h

theorem F_coord {z : ℂ} (hz : z ∈ H) : localCoord a.F z = FF a z := by
  show value (a.F (pt z)) = _
  rw [h.F_pt (le_of_lt hz)]; rfl

theorem α_eq {z : ℂ} (hz : z ∈ H) : a.α z = a.V - fullTurn - π/2 + 2 * (1 - hd a.v z).arg := by
  unfold OneCut.α
  have : localCoord (roundIn a.v) z = hd a.v z := by
    show value (roundIn a.v (pt z)) = _
    rw [N47_2Fin.roundIn_pt h.v_mem (le_of_lt hz)]; rfl
  rw [this]

theorem hd_lt {z : ℂ} (hz : z ∈ H) : ‖hd a.v z‖ < 1 := N47_2Fin.norm_hd_lt h.v_mem hz

theorem hd_cont : ContinuousOn (hd a.v) H :=
  (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) fun _ hz => h.ne_star hz

theorem α_cont : ContinuousOn a.α H := by
  have h1 : ContinuousOn (fun z => (1 - hd a.v z).arg) H := fun z hz =>
    (Complex.continuousAt_arg (slit (h.hd_lt hz))).comp_continuousWithinAt (f := fun z => 1 - hd a.v z) ((continuousOn_const.sub h.hd_cont) z hz)
  exact (continuousOn_const.add (h1.const_smul (2:ℝ))).congr fun z hz => by rw [h.α_eq hz]; rfl

theorem α_arg {z : ℂ} (hz : z ∈ H) : ArgOf (a.α z) (cis a.V * ((a.v - star a.v) / (z - star a.v) ^ 2)) := by
  have h0 := h.ne_star hz
  have h1 : (0:ℝ) < a.v.im := h.v_mem
  have h2 := sub_star_ne h.v_mem
  have hq := ne_one (h.hd_lt hz)
  have e1 : 1 - hd a.v z = (a.v - star a.v) / (z - star a.v) := by unfold hd; field_simp; ring
  have e2 : (a.v - star a.v) / (z - star a.v) ^ 2 = (1 - hd a.v z) ^ 2 / (a.v - star a.v) := by rw [e1]; field_simp
  have e3 : cis (a.α z) = cis a.V * cis (2 * (1 - hd a.v z).arg) * (-Complex.I) := by
    rw [h.α_eq hz, show a.V - fullTurn - π/2 + 2 * (1 - hd a.v z).arg = (a.V + 2 * (1 - hd a.v z).arg) + -(2*π + π/2) by unfold fullTurn; ring,
      cis_add, cis_add, cis_neg, cis_add, cis_two_pi, cis_half, one_mul, Complex.inv_I]
  have e : cis a.V * ((a.v - star a.v) / (z - star a.v) ^ 2) = ((‖1 - hd a.v z‖ ^ 2 / (2 * a.v.im) : ℝ) : ℂ) * cis (a.α z) := by
    rw [e2, sq_eq, sub_star_eq, e3, Complex.ofReal_div]
    have h4 : ((2 * a.v.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    have hI := Complex.I_ne_zero
    rw [mul_div_assoc', div_eq_iff (mul_ne_zero h4 hI)]
    field_simp
    rw [Complex.I_sq]; ring
  rw [e]; exact argOf_pos (div_pos (pow_pos (norm_pos_iff.2 hq) 2) (by positivity))

theorem lift : Lift H (localCoord a.F) a.α := by
  refine ⟨h.α_cont, fun z hz => ?_⟩
  have h1 : localCoord a.F =ᶠ[𝓝 z] FF a := eventually_of_mem (Cu.isOpen_H.mem_nhds hz) fun w hw => h.F_coord hw
  rw [h1.deriv_eq, (h.FF_deriv hz).deriv]; exact h.α_arg hz

theorem ld_spec : DifferentiableOn ℂ (ld a) D ∧ ld a 0 = Complex.ofReal (-(a.t:ℝ)) ∧ ∀ z ∈ D, Complex.exp (ld a z) = deriv (a.r.inv a.t) z :=
  N21_1Pair.radialInv_logDeriv_spec (RadSew.contW h.cW a.t)

theorem inv_comp_cont : ContinuousOn (fun z => a.r.inv a.t (FF a z)) H :=
  h.inv_diff.continuousOn.comp h.FF_diff.continuousOn fun _ hz => h.FF_mem hz

omit h in
theorem arg_cont {A : Set ℂ} {φ : ℂ → ℂ} (hφ : ContinuousOn φ A) (hA : MapsTo φ A D) : ContinuousOn (fun z => (1 - φ z).arg) A := fun z hz =>
  (Complex.continuousAt_arg (slit (mem_ball_zero_iff.1 (hA hz)))).comp_continuousWithinAt (f := fun z => 1 - φ z) ((continuousOn_const.sub hφ) z hz)

theorem tot_cont : ContinuousOn (tot a) H :=
  ((continuousOn_const.sub ((Cu.arg_cont h.inv_comp_cont fun _ hz => h.inv_lt (h.FF_lt hz)).const_smul (2:ℝ))).add
    (Complex.continuous_im.comp_continuousOn (h.ld_spec.1.continuousOn.comp h.FF_diff.continuousOn fun _ hz => h.FF_mem hz))).add h.α_cont

/-- `tot a` is a lift of the angle of the chart. -/
theorem tot_arg {z : ℂ} (hz : z ∈ H) : ArgOf (tot a z) (deriv (ff a) z) := by
  have hp := h.inv_lt (h.FF_lt hz)
  have d1 := hasDerivAt_dh (u := a.u) (one_sub_ne hp)
  have d2 := (h.inv_diff _ (h.FF_mem hz)).differentiableAt (RadGen.isOpen_D.mem_nhds (h.FF_mem hz))
  have d3 := (d1.comp _ d2.hasDerivAt).comp z (h.FF_deriv hz)
  have e : deriv (ff a) z = _ := d3.deriv
  rw [e, ← h.ld_spec.2.2 _ (h.FF_mem hz)]
  exact ArgOf.mul' (ArgOf.mul' (argOf_dh h.u (one_sub_ne hp)) (argOf_exp _)) (h.α_arg hz)

/-- **The field of the cut.** -/
theorem field_eq (K : ℝ) (g : HField) : a.field K g = pullAdd hWin (ff a) (fun z => -chi K * tot a z) g := by
  have hpts : points dWin = D := N33_1Fin.points_dWin
  have hH : points hWin = H := rfl
  have c1 : EqOn (localCoord (diskToHalf a.u)) (dh a.u) D := fun z hz => N33_1Fin.localCoord_diskToHalf hz
  have d1 : DifferentiableOn ℂ (dh a.u) D := fun z hz => (hasDerivAt_dh (one_sub_ne hz)).differentiableAt.differentiableWithinAt
  have b1 : ContinuousOn (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) D :=
    continuousOn_const.mul (continuousOn_const.sub ((Cu.arg_cont continuousOn_id fun _ hz => hz).const_smul (2:ℝ)))
  have b2 : ContinuousOn (fun z => -chi K * (ld a z).im) D :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn h.ld_spec.1.continuousOn)
  have hm : MapsTo (a.r.inv a.t) D D := fun z hz => h.inv_lt (mem_ball_zero_iff.1 hz)
  have e1 : diskTargetField K a.u g = pullAdd dWin (dh a.u) (fun z : ℂ => -chi K * (π/2 - 2 * (1 - z).arg)) g :=
    N14_1.pullAdd_congrOn (hpts ▸ c1) (fun _ _ => rfl) g
  have e2 : a.r.rechart 0 (chi K) 0 a.t (diskTargetField K a.u g) =
      pullAdd dWin (a.r.inv a.t) (fun z => -chi K * (ld a z).im) (diskTargetField K a.u g) :=
    N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => by simp only [ld]; ring) _
  have e3 : a.field K g = pullAdd hWin (FF a) (fun z => -chi K * a.α z) (a.r.rechart 0 (chi K) 0 a.t (diskTargetField K a.u g)) :=
    N14_1.pullAdd_congrOn (fun z hz => h.F_coord hz) (fun _ _ => rfl) _
  have hF : MapsTo (FF a) H D := fun z hz => h.FF_mem hz
  have k1 := N4_6FieldCompose.pullAdd_comp (U := dWin) (V := dWin) (W := hWin) (hpts ▸ h.inv_diff) (hpts ▸ h.inv_bij.injOn) (hpts ▸ hm)
    (hpts ▸ b2) (g := FF a) (b := fun z => -chi K * a.α z) h.FF_diff h.FF_inj (hpts ▸ hF) (continuousOn_const.mul h.α_cont)
  have k2 := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := dWin) (W := hWin) (hpts ▸ d1) (hpts ▸ N33_1Fin.injOn_dh h.u)
    (hpts ▸ fun z hz => dh_mem h.u hz) (hpts ▸ b1) (g := a.r.inv a.t ∘ FF a) (b := fun z => -chi K * (ld a (FF a z)).im + -chi K * a.α z)
    (h.inv_diff.comp h.FF_diff hF) (h.inv_bij.injOn.comp h.FF_inj hF) (hpts ▸ hm.comp hF)
    ((b2.comp h.FF_diff.continuousOn hF).add (continuousOn_const.mul h.α_cont)) g
  rw [e3, e2, e1, k1, k2]
  exact N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => by simp only [tot, Function.comp_apply]; ring) _

/-- The lift at the centre. -/
theorem tot_centre : tot a a.v = a.V - fullTurn := by
  have h0 : FF a a.v = 0 := by unfold FF hd; rw [sub_self, zero_div, mul_zero]
  have h1 : a.r.inv a.t 0 = 0 := radialInv_zero (RadSew.contW h.cW a.t)
  have h2 : hd a.v a.v = 0 := by unfold hd; rw [sub_self, zero_div]
  unfold tot
  rw [h0, h1, h.ld_spec.2.1, h.α_eq h.v_mem, h2, sub_zero, Complex.arg_one, Complex.ofReal_im]
  ring

end Cu

theorem Fine.cu {v : ℂ} {r : Radial} (hv : v ∈ H) (F : Fine v r) {T : ℝ≥0} (hs : (⟨v, r, 1, T⟩ : OneCut).separated) : Cu ⟨v, r, 1, T⟩ :=
  ⟨hs, hv, F.cW, F.valid.2 T (by rw [F.life]; exact ENNReal.coe_lt_top)⟩

theorem chartStep : ChartStep := fun v r T hv F hs => by
  have h := F.cu hv hs
  exact ⟨h.v_mem, h.F_zero, h.F_pole, h.lift, h.extended, h.f_centre, h.U_half⟩

end IGBlueprint.Lib.N49_1Fin
