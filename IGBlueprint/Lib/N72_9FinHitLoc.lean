import IGBlueprint.Lib.N72_8FinRidWin
import IGBlueprint.Lib.N72_8FinRidPsh
import IGBlueprint.Lib.N72_8FinRidTwn
import IGBlueprint.Lib.N33_1FinBase

/-!
# Node 72.9, `HitStep`: rides and the next sheet

`up`: the shift of the cover by one sheet, in the half-plane. `plane_up`: the field of the plane of the banks at the next sheet is the same field up to a constant.
`rides_up`: **a ride goes to a ride on the next sheet**, with the angle turned by the constant. `go_next`: where the
constant is a half turn, the left bank and the right bank on the next sheet go on together over the half-plane.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_9FinHit
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_8Fin.Goi
open IGBlueprint.Lib.N62_8Fin (Sample)

/-- The shift by one sheet. -/
def up (z : ℂ) : ℂ := z / (1 - 2 * π * z)

/-- The argument of its derivative. -/
def al (z : ℂ) : ℝ := 2 * ((up z).arg - z.arg)

theorem den {z : ℂ} (hz : z ∈ H) : (1 - 2 * π * z : ℂ) ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : 0 < z.im := hz
  simp at h1
  exact h2.ne' h1

theorem up_mem {z : ℂ} (hz : z ∈ H) : up z ∈ H := by
  have h2 : 0 < z.im := hz
  have h3 := Complex.normSq_pos.2 (den hz)
  show 0 < (up z).im
  have e : (up z).im = z.im / Complex.normSq (1 - 2 * π * z) := by
    unfold up
    rw [Complex.div_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
      Complex.ofReal_im]
    field_simp; ring
  rw [e]; positivity

theorem turn_up {z : ℂ} (hz : z ∈ H) : coverTurn (up z) = coverTurn z + 2 * π * Complex.I := by
  have := den hz
  have := ne0 hz
  unfold coverTurn up
  field_simp; ring

theorem shift_pt {z : ℂ} (hz : z ∈ H) : coverShift 1 (pt z) = pt (up z) := by
  have h0 := ne0 hz
  have h1 := den hz
  show exchange (translate ((fullTurn : ℂ) * ((1 : ℤ) : ℂ)) (exchange (pt z))) = _
  have h2 : -z⁻¹ + (fullTurn : ℂ) * ((1 : ℤ) : ℂ) ≠ 0 := fun h => h1 (by
    unfold fullTurn at h; push_cast at h; field_simp at h; linear_combination -h)
  rw [N33_1Fin.exchange_pt h0, show ∀ a z : ℂ, translate a (pt z) = pt (z + a) from fun _ _ => rfl, N33_1Fin.exchange_pt h2]
  congr 1
  unfold up
  rw [← inv_neg, ← one_div, div_eq_div_iff (neg_ne_zero.2 h2) h1]
  unfold fullTurn; push_cast; field_simp; ring

theorem up_deriv {z : ℂ} (hz : z ∈ H) : HasDerivAt up ((up z / z) ^ 2) z := by
  have h0 := ne0 hz
  have h1 := den hz
  have h2 : HasDerivAt (fun z : ℂ => 1 - 2 * π * z) (-(2 * π)) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * π : ℂ)).const_sub 1
  refine ((hasDerivAt_id z).div h2 h1).congr_deriv ?_
  unfold up; simp only [id]; field_simp; ring

theorem up_diff : DifferentiableOn ℂ up H := fun _ hz => (up_deriv hz).differentiableAt.differentiableWithinAt

theorem up_inj : InjOn up H := fun a ha b hb e => by
  have h1 := (turn_up ha).symm.trans ((congrArg coverTurn e).trans (turn_up hb))
  have h2 := ne0 ha
  have h3 := ne0 hb
  have h4 := add_right_cancel h1
  unfold coverTurn at h4
  rw [div_eq_div_iff h2 h3] at h4
  exact (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h4).symm

theorem lift_up : Lift H up al := by
  refine ⟨?_, fun z hz => ?_⟩
  · exact continuousOn_const.mul ((N57_2Fin.arg_contH.comp up_diff.continuousOn fun z hz => up_mem hz).sub N57_2Fin.arg_contH)
  · rw [(up_deriv hz).deriv]
    have h0 := ne0 hz
    have h1 := ne0 (up_mem hz)
    refine ⟨pow_ne_zero _ (div_ne_zero h1 h0), ?_⟩
    have a1 := Complex.norm_mul_exp_arg_mul_I z
    have a2 := Complex.norm_mul_exp_arg_mul_I (up z)
    have e : cis (al z) = (Complex.exp ((up z).arg * Complex.I) / Complex.exp (z.arg * Complex.I)) ^ 2 := by
      unfold cis al
      rw [← Complex.exp_sub, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [e]
    have a3 : up z / z = ((‖up z‖ / ‖z‖ : ℝ) : ℂ) * (Complex.exp ((up z).arg * Complex.I) / Complex.exp (z.arg * Complex.I)) := by
      conv_lhs => rw [show up z / z = (‖up z‖ * Complex.exp ((up z).arg * Complex.I)) / (‖z‖ * Complex.exp (z.arg * Complex.I)) by rw [a1, a2]]
      push_cast; rw [mul_div_mul_comm]
    rw [norm_pow, norm_div, Complex.ofReal_pow, ← mul_pow, ← a3]

theorem proj_up {z : ℂ} (hz : z ∈ H) : localCoord coneProjection (up z) = localCoord coneProjection z := by
  rw [proj_plane hz, proj_plane (up_mem hz), turn_up hz, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

variable {p : ConeProfile} {x : DiskPair}

/-- The constant of one sheet. -/
def jump (p : ConeProfile) : ℝ := 2 * π * (chi (dual p.K) + p.circular.strength p.K)

theorem corr_up {z : ℂ} (hz : z ∈ H) : corr p (up z) + jump p - chi (dual p.K) * al z = corr p z := by
  have e1 : (coverTurn (up z)).im = (coverTurn z).im + 2 * π := by rw [turn_up hz]; simp
  have e2 : (coverTurn (up z)).re = (coverTurn z).re := by rw [turn_up hz]; simp
  unfold corr jump al
  rw [e1, e2]; ring

theorem plane_up {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ H) {W : Window} (hW : points W ⊆ H) (hWi : InjOn (localCoord coneProjection) (points W))
    (hm : MapsTo up D (points W)) :
    plane p x (win D) = coordField (win D) up al (chi (dual p.K)) (shift (plane p x W) (jump p)) := by
  have hp : points (win D) = D := hD.interior_eq
  obtain ⟨g1, g2⟩ := proj_facts hW
  have hc := (corr_cont (p := p)).mono hW
  have e1 : shift (plane p x W) (jump p) = pullAdd W (localCoord coneProjection) (fun z => corr p z + jump p) (-x.2) :=
    (N28_2P3.pullAdd_const g1 hWi g2 hc (jump p) (-x.2)).symm
  rw [e1]
  show pullAdd _ _ _ _ = pullAdd _ up (fun z => -chi (dual p.K) * al z) _
  rw [N4_6FieldCompose.pullAdd_comp g1 hWi g2 (a := fun z => corr p z + jump p) (hc.add continuousOn_const) (by rw [hp]; exact up_diff.mono hDH) (by rw [hp]; exact up_inj.mono hDH) (by rw [hp]; exact hm)
    (by rw [hp]; exact continuousOn_const.mul (lift_up.1.mono hDH))]
  refine N21_2Fin.pullAdd_congr_window _ (fun z hz => (proj_up (hDH (hp ▸ hz))).symm) fun z hz => ?_
  rw [← corr_up (hDH (hp ▸ hz))]
  ring

variable {C : Set Sample} {k θ c : ℝ} {W : Window} {g : Fld W} {A B : Curve} {t : ℝ}

/-- A constant of the field goes into the angle of the ride. -/
theorem rides_const (h : Rides C k θ (shift g c) A t) (hk : chi k ≠ 0) : Rides C k (θ + c / chi k) g A t := by
  obtain ⟨v, X, h, φ, a, s₀, ρ, ε, κ, r⟩ := h
  have hp : points (win (ball (X.η s₀.toNNReal) ρ)) = ball (X.η s₀.toNNReal) ρ := isOpen_ball.interior_eq
  refine ⟨v, X, h, φ, a, s₀, ρ, ε, κ, { r with fld := ?_ }⟩
  have e : coordField (win (ball (X.η s₀.toNNReal) ρ)) φ a (chi k) (shift g c) = shift (coordField (win (ball (X.η s₀.toNNReal) ρ)) φ a (chi k) g) c := by
    unfold coordField
    have := N21_2Fin.pullAdd_shift (V := win (ball (X.η s₀.toNNReal) ρ)) (by rw [hp]; exact r.diff) (by rw [hp]; exact r.inj) (by rw [hp]; exact r.maps)
      (g := fun z => -chi k * a z) (g' := fun z => -chi k * a z) (by rw [hp]; exact continuousOn_const.mul r.lift.1) c 0 (fun z _ => by simp) g
    rwa [sub_zero] at this
  rw [r.fld, e, N21_2Fin.shift_shift]
  congr 1; field_simp; ring

/-- **A ride goes to the next sheet.** The curve `B` is the image of `A` near the time `t`, on the clock `κ`. -/
theorem rides_up {P : ℂ} {δ : ℝ} (hδ : 0 < δ) (hb : ball P δ ⊆ H) (hP : A.run t = pt P)
    (hr : ∀ W : Window, points W ⊆ ball P δ → P ∈ points W → Rides C (dual p.K) θ (plane p x W) A t) (hW : points W ⊆ H)
    (hWi : InjOn (localCoord coneProjection) (points W)) (hPW : up P ∈ points W) (hk : chi (dual p.K) ≠ 0) (ht : t ∈ Ioo (0 : ℝ) 1) {κ : ℝ → ℝ}
    (k1 : ContinuousOn κ (Icc 0 1)) (k2 : StrictMonoOn κ (Icc 0 1)) (k3 : MapsTo κ (Icc 0 1) (Icc 0 1))
    (k4 : ∀ v ∈ Icc (0 : ℝ) 1, B.run (κ v) = coverShift 1 (A.run v)) :
    Rides C (dual p.K) (θ + jump p / chi (dual p.K)) (plane p x W) B (κ t) := by
  have hPH : P ∈ H := hb (mem_ball_self hδ)
  obtain ⟨δ', hδ', h1⟩ := Metric.eventually_nhds_iff_ball.1 ((up_deriv hPH).continuousAt.eventually (W.isOpen.mem_nhds hPW))
  set D := ball P (min δ δ') with hD
  have hDo : IsOpen D := isOpen_ball
  have hDp : points (win D) = D := hDo.interior_eq
  have hDb : D ⊆ ball P δ := ball_subset_ball (min_le_left _ _)
  have hDH := hDb.trans hb
  have hm : MapsTo up D (points W) := fun z hz => h1 z (ball_subset_ball (min_le_right _ _) hz)
  have hPD : P ∈ D := mem_ball_self (lt_min hδ hδ')
  have h2 : t ∈ Ioo (t / 2) ((t + 1) / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsub : Icc (t / 2) ((t + 1) / 2) ⊆ Icc 0 1 := Icc_subset_Icc (by linarith [ht.1]) (by linarith [ht.2])
  refine rides_const (rides_push (hr (win D) (by rw [hDp]; exact hDb) (by rw [hDp]; exact hPD)) hDo (by rw [hDp]) (up_diff.mono hDH) (up_inj.mono hDH) hm
    ⟨lift_up.1.mono hDH, fun z hz => lift_up.2 z (hDH hz)⟩ ?_ (fun z hz => ?_) h2 (k1.mono hsub) (k2.monotoneOn.mono hsub) (fun v hv => ?_) fun v hv z hz e => ?_) hk
  · rw [show restrictField (win D) (plane p x (win D)) = plane p x (win D) from IGBlueprint.Lib.N21_2.restrictField_self _]
    exact plane_up hDo hDH hW hWi hm
  · rw [show z = P from OnePoint.coe_injective (hz.symm.trans hP)]; exact hPD
  · have hv' := hsub hv
    have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    exact ⟨(k3 i0).1.trans_lt (k2 i0 hv' (by linarith [hv.1, ht.1])), (k2 hv' i1 (by linarith [hv.2, ht.2])).trans_le (k3 i1).2⟩
  · rw [k4 v (hsub hv), e, shift_pt (hDH hz)]

/-- **The left bank and the right bank on the next sheet go on together.** -/
theorem go_next {p : ConeProfile} {x : DiskPair} {C : Set Sample} (hf : flowing (dual p.K)) (hC : N72_8Fin.Rig (dual p.K) C) (hk : chi (dual p.K) ≠ 0)
    (hj : jump p = π * chi (dual p.K)) {A R : Curve} (hA : A.Simple) {κ : ℝ → ℝ} (hB : (R.map (coverShift 1)).Simple)
    (k1 : ContinuousOn κ (Icc 0 1)) (k2 : StrictMonoOn κ (Icc 0 1)) (k3 : MapsTo κ (Icc 0 1) (Icc 0 1))
    (k4 : ∀ v ∈ Icc (0 : ℝ) 1, (R.map (coverShift 1)).run (κ v) = coverShift 1 (R.run v)) {t w : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (hcom : A.part 0 t = (R.map (coverShift 1)).part 0 (κ w)) {P : ℂ} (hP : P ∈ H) (hRP : R.run w = pt P)
    (rA : N72_8Fin.Rid C p x .left A t) (rR : N72_8Fin.Rid C p x .right R w) : N59_1Fin.Ahead A (R.map (coverShift 1)) t (κ w) := by
  have hwI := Ioo_subset_Icc_self hw
  have i0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hkw : κ w ∈ Ioo (0 : ℝ) 1 := ⟨(k3 i0).1.trans_lt (k2 i0 hwI hw.1), (k2 hwI i1 hw.2).trans_le (k3 i1).2⟩
  have hAP : A.run t = pt (up P) := by
    have h := congrArg Curve.finish hcom
    rw [N60_4Fin.part_finish, N60_4Fin.part_finish, k4 w hwI, hRP, shift_pt hP] at h
    exact h
  obtain ⟨δ, hδ, a1, a2, a3⟩ := rA (up P) (up_mem hP) hAP
  obtain ⟨δ', hδ', b1, -, b3⟩ := rR P hP hRP
  have hW : points (win (ball (up P) δ)) = ball (up P) δ := isOpen_ball.interior_eq
  have hPW : up P ∈ points (win (ball (up P) δ)) := by rw [hW]; exact mem_ball_self hδ
  refine N72_8Fin.Rid.twinStep _ hf C hC.carrier hC.rigid hC.reads Side.left.θ (win (ball (up P) δ)) (plane p x _) A _ hA hB t ht (κ w) hkw hcom
    (a3 _ hW.le hPW) ?_
  have h := rides_up (B := R.map (coverShift 1)) hδ' b1 hRP b3 (W := win (ball (up P) δ)) (by rw [hW]; exact a1) (by rw [hW]; exact a2) hPW hk hw k1 k2 k3 k4
  have e : Side.right.θ + jump p / chi (dual p.K) = Side.left.θ := by
    rw [hj, mul_div_cancel_right₀ _ hk]
    show -(1 : ℝ) * π / 2 + π = -(-1 : ℝ) * π / 2; ring
  rwa [e] at h

end IGBlueprint.Lib.N72_9FinHit
