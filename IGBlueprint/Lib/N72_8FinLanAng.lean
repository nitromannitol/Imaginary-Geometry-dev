import IGBlueprint.Lib.N72_8FinLanCht
import IGBlueprint.Lib.N72_4FinMaf
import IGBlueprint.Lib.N72_6FinCarFld
import IGBlueprint.Lib.N72_6FinGenVal
import IGBlueprint.Lib.N9_5FinGeo
import IGBlueprint.Lib.N29_1Z
import IGBlueprint.Lib.N34_5FinDskId
import IGBlueprint.Lib.N21_2FinPull

/-!
# Node 72.8, B1: over the window of a frame an angle of the list is right

`angStep : AngStep`. The inverse of `z ↦ -1 / G(exp(-i/z))` is the chart, where `G` is the inverse of the chart of the frame. The argument `ω` of the frame and the argument `Im(-i/z)` of
the cover differ by `2πj` near the point, and `2πj` times the strength is `j * (p.r - period)`: so the angle is `ang p s j j`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Lan

open IGBlueprint IGBlueprint.Lib
open Goi (plane corr corr_cont proj_facts proj_plane ne0)
open IGBlueprint.Lib.N72_6Fin.Car (turn_neg)

variable {p : ConeProfile}

theorem turn_deriv {z : ℂ} (hz : z ∈ H) : HasDerivAt coverTurn (Complex.I / z ^ 2) z := by
  have h0 := ne0 hz
  have := (hasDerivAt_inv h0).const_mul (-Complex.I)
  refine (this.congr_deriv (by field_simp)).congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  show -Complex.I / w = -Complex.I * w⁻¹
  rw [div_eq_mul_inv]

theorem turn_inj {z w : ℂ} (h : coverTurn z = coverTurn w) : z = w := by
  unfold coverTurn at h
  rw [div_eq_mul_inv, div_eq_mul_inv] at h
  exact inv_injective (mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h)

/-- The argument of the derivative of the projection. -/
theorem proj_arg {z : ℂ} (hz : z ∈ H) : ArgOf ((coverTurn z).im + (π / 2 - 2 * z.arg)) (deriv (localCoord coneProjection) z) := by
  have h1 : HasDerivAt (localCoord coneProjection) (Complex.exp (coverTurn z) * (Complex.I / z ^ 2)) z :=
    (turn_deriv hz).cexp.congr_of_eventuallyEq (eventuallyEq_of_mem (QuantumZipper.isOpen_H.mem_nhds hz) fun w hw => proj_plane hw)
  rw [h1.deriv]
  refine N4_5X.argOf_mul (N4_5X.argOf_exp _) ?_
  rw [div_eq_mul_inv, sub_eq_add_neg]
  refine N4_5X.argOf_mul ?_ (N27_1Fin.argOf_inv' ?_)
  · have := N27_1Fin.argOf_arg Complex.I_ne_zero
    rwa [Complex.arg_I] at this
  · rw [pow_two, two_mul]
    exact N4_5X.argOf_mul (N27_1Fin.argOf_arg (ne0 hz)) (N27_1Fin.argOf_arg (ne0 hz))

/-- **A ball at a point** in which the projection is injective, goes to the window of the frame, and the two arguments differ by a constant. -/
theorem ang_ball {O : Window} {ω : ℂ → ℝ} (hω : ContinuousOn ω (points O)) (hA : ∀ z ∈ points O, ArgOf (ω z) z) {P : ℂ} (hP : P ∈ H)
    (hO : localCoord coneProjection P ∈ points O) : ∃ δ > 0, ball P δ ⊆ H ∧ InjOn (localCoord coneProjection) (ball P δ) ∧
      MapsTo (localCoord coneProjection) (ball P δ) (points O) ∧ ∃ j : ℤ, ∀ z ∈ ball P δ, (coverTurn z).im = ω (localCoord coneProjection z) + 2 * π * j := by
  have hH := QuantumZipper.isOpen_H.mem_nhds hP
  have c1 : ContinuousAt coverTurn P := (turn_deriv hP).continuousAt
  have c2 : ContinuousAt (localCoord coneProjection) P := (c1.cexp).congr (eventuallyEq_of_mem hH fun w hw => (proj_plane hw).symm)
  have c3 : ContinuousAt (fun z => (coverTurn z).im - ω (localCoord coneProjection z)) P :=
    (Complex.continuous_im.continuousAt.comp c1).sub (ContinuousAt.comp (f := localCoord coneProjection) (hω.continuousAt (O.isOpen.mem_nhds hO)) c2)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 (((eventually_mem_set.2 hH).and (c1.eventually (ball_mem_nhds _ one_pos))).and
    ((c2.eventually (O.isOpen.mem_nhds hO)).and (c3.eventually (ball_mem_nhds _ one_pos))))
  refine ⟨δ, hδ, fun z hz => (h z hz).1.1, fun z hz w hw e => ?_, fun z hz => (h z hz).2.1, ?_⟩
  · rw [proj_plane (h z hz).1.1, proj_plane (h w hw).1.1] at e
    exact turn_inj (N29_1.exp_injOn_ball _ (h z hz).1.2 (h w hw).1.2 e)
  · have k : ∀ z ∈ ball P δ, ∃ j : ℤ, (coverTurn z).im = ω (localCoord coneProjection z) + 2 * π * j := fun z hz => by
      refine N72_4Fin.arg_int ?_ (hA _ (h z hz).2.1)
      rw [proj_plane (h z hz).1.1]; exact N4_5X.argOf_exp _
    obtain ⟨j, hj⟩ := k P (mem_ball_self hδ)
    refine ⟨j, fun z hz => ?_⟩
    obtain ⟨i, hi⟩ := k z hz
    have h1 := (h z hz).2.2
    rw [Real.dist_eq] at h1
    beta_reduce at h1
    rw [hi, hj, show ω (localCoord coneProjection z) + 2 * π * i - ω (localCoord coneProjection z) -
      (ω (localCoord coneProjection P) + 2 * π * j - ω (localCoord coneProjection P)) = 2 * π * ((i - j : ℤ) : ℝ) by push_cast; ring, abs_mul,
      abs_of_pos (by positivity)] at h1
    have h2 : i = j := by
      by_contra hne
      have h3 : (1 : ℝ) ≤ |((i - j : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      nlinarith [Real.pi_gt_three]
    rw [hi, h2]

/-- The change of the angle by `j` turns. -/
theorem ang_val (hp : p.good) (s : Side) (j : ℤ) : (s.θ - ang p s j j) * chi (dual p.K) = p.circular.strength p.K * (2 * π * j) := by
  have hK := N72_6Fin.Gen.K_pos hp
  have k1 := (N69_4Use.consts hp.1).2.2.2.2
  have hs := Real.sqrt_pos.2 hK
  have hl : lam p.K = π / Real.sqrt p.K := rfl
  have k3 : p.r = (p.c + 2) * lam p.K := by
    have := N17_1Fin.lam_pos hK
    unfold ConeProfile.c; field_simp; ring
  have k4 := N72_4Fin.chi_neg hK
  have k0 : chi (dual p.K) ≠ 0 := k1.ne'
  have k5 : 2 * π * (p.circular.strength p.K - chi p.K) = p.r := by
    rw [N72_6Fin.Gen.str_eq, k3, hl]; field_simp; ring
  have e : (s.θ - ang p s j j) * chi (dual p.K) = j * (p.r - period (dual p.K)) := by
    unfold ang; field_simp; ring
  rw [e, ← k5]; unfold period; rw [k4]; ring

/-- **The right angle on each sheet.** `ω` is the argument over the window of the frame. If the argument in the cover is `ω + 2πj`, then `ang p s j j` is right, for both sides `s`. -/
theorem cal_turn (hf : N72_3Fin.Fit p) {e : N72_2Fin.Frame} (he : e.Good p) : ∃ ω : ℂ → ℝ, ContinuousOn ω (points e.overlap) ∧ (∀ z ∈ points e.overlap, ArgOf (ω z) z) ∧
    ∀ (x : DiskPair) (s : Side), ∀ P ∈ H, localCoord coneProjection P ∈ points e.overlap → ∀ j : ℤ,
      (coverTurn P).im = ω (localCoord coneProjection P) + 2 * π * j → Cal p e x s (ang p s j j) P := by
  have hp : p.good := hf.1
  have hK := N72_6Fin.Gen.K_pos hp
  obtain ⟨-, -, hwm⟩ := he.window
  obtain ⟨hG1, hG2, hG3, hG4⟩ := he.hol
  obtain ⟨ω, hω, hA, -, hread⟩ := he.read
  refine ⟨ω, hω, hA, fun x s P hP hPo j₀ hj₀ => ?_⟩
  set π' := localCoord coneProjection with hπ'
  set G := localCoord (InverseOn e.chart (closure half)) with hG
  have hcp : ∀ z ∈ H, coneProjection (pt z) = pt (π' z) := fun z hz => by
    rw [hπ', proj_plane hz]; exact N72_6Fin.cone_pt (ne0 hz)
  have hGpt : ∀ y ∈ points e.overlap, InverseOn e.chart (closure half) (pt y) = pt (G y) ∧ G y ∈ H := fun y hy => by
    obtain ⟨w, hw, e1⟩ := hwm ⟨y, hy, rfl⟩
    have e2 : G y = w := by show value (InverseOn e.chart (closure half) (pt y)) = w; rw [← e1]; rfl
    rw [e2]; exact ⟨e1.symm, hw⟩
  obtain ⟨δ, hδ, bH, bi, bO, j, hj⟩ := ang_ball hω hA hP hPo
  obtain rfl : j = j₀ := by
    have h1 := (hj P (mem_ball_self hδ)).symm.trans hj₀
    exact_mod_cast mul_left_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0) (add_left_cancel h1)
  set B := ball P δ with hB
  have hBo : IsOpen B := isOpen_ball
  have hWp : points (win B) = B := hBo.interior_eq
  have dπ : DifferentiableOn ℂ π' B := by have := (proj_facts (W := win B) (by rw [hWp]; exact bH)).1; rwa [hWp] at this
  have hneg := N47_2FinLaw.conf_neginv
  set J : ℂ → ℂ := fun z => -(G (π' z))⁻¹ with hJ
  have hJH : ∀ z ∈ B, J z ∈ H := fun z hz => hneg.maps (hGpt _ (bO hz)).2
  have hJd : DifferentiableOn ℂ J B := hneg.hol.comp (hG1.comp dπ bO) fun z hz => (hGpt _ (bO hz)).2
  have hJi : InjOn J B := fun z hz w hw h => bi hz hw (hG2 (bO hz) (bO hw) (hneg.inj (hGpt _ (bO hz)).2 (hGpt _ (bO hw)).2 h))
  obtain ⟨F, F1, F2, F3⟩ := N30_1FinKoebe.lim_inverse hBo hJd hJi
  set D := J '' B with hD
  have hDo : IsOpen D := QuantumZipper.CA.isOpen_image_of_injOn' hBo hJd hJi
  have hDH : D ⊆ H := by rintro _ ⟨z, hz, rfl⟩; exact hJH z hz
  have hDp : points (win D) = D := hDo.interior_eq
  have hFi : InjOn F D := fun a ha b hb h => by rw [← (F2 a ha).2, ← (F2 b hb).2, h]
  have hFB : MapsTo F D B := fun w hw => (F2 w hw).1
  have hGw : ∀ w ∈ D, -w⁻¹ = G (π' (F w)) := fun w hw => by
    conv_lhs => rw [← (F2 w hw).2]
    show -(-(G (π' (F w)))⁻¹)⁻¹ = _
    rw [inv_neg, neg_neg, inv_inv]
  set α : ℂ → ℝ := fun w => -(e.θ (π' (F w)) + (coverTurn (F w)).im + π / 2 - 2 * (F w).arg - 2 * (π - w.arg)) with hα
  have cF : ContinuousOn F D := F1.continuousOn
  have cπF : ContinuousOn (fun w => π' (F w)) D := dπ.continuousOn.comp cF hFB
  have cθ : ContinuousOn (fun w => e.θ (π' (F w))) D := hG3.comp cπF fun w hw => bO (hFB hw)
  have cω : ContinuousOn (fun w => ω (π' (F w))) D := hω.comp cπF fun w hw => bO (hFB hw)
  have cH : ContinuousOn Complex.arg H := N57_2Fin.arg_contH
  have cA : ContinuousOn (fun w => (F w).arg) D := cH.comp cF fun w hw => bH (hFB hw)
  have cT : ContinuousOn (fun w => coverTurn (F w)) D :=
    ContinuousOn.comp (t := H) (fun z hz => (turn_deriv hz).continuousAt.continuousWithinAt) cF fun w hw => bH (hFB hw)
  have hαc : ContinuousOn α D := ((((cθ.add (Complex.continuous_im.comp_continuousOn cT)).add continuousOn_const).sub (continuousOn_const.mul cA)).sub
    (continuousOn_const.mul (continuousOn_const.sub (cH.mono hDH)))).neg
  refine ⟨D, F, α, win B, ⟨hDo, hDH, F1, hFi, by rwa [hWp], by rwa [hWp], by rwa [hWp], ⟨hαc, ?_⟩, ?_, ?_⟩, J P, ⟨P, mem_ball_self hδ, rfl⟩, F3 P (mem_ball_self hδ)⟩
  · intro w hw
    have hz := hFB hw
    have hne := (hGpt _ (bO hz)).2
    have dG : HasDerivAt G (deriv G (π' (F w))) (π' (F w)) := (hG1.differentiableAt (e.overlap.isOpen.mem_nhds (bO hz))).hasDerivAt
    have dp : HasDerivAt π' (deriv π' (F w)) (F w) := (dπ.differentiableAt (hBo.mem_nhds hz)).hasDerivAt
    have dF : HasDerivAt F (deriv F w) w := (F1.differentiableAt (hDo.mem_nhds hw)).hasDerivAt
    have dN : HasDerivAt N7_1F.J (deriv N7_1F.J (G (π' (F w)))) (G (π' (F w))) := (hasDerivAt_inv (ne0 hne)).neg.differentiableAt.hasDerivAt
    have h1 := (dN.comp (F w) (dG.comp (F w) dp)).comp w dF
    have h2 : HasDerivAt (fun w => w) 1 w := hasDerivAt_id w
    have h3 := (h1.congr_of_eventuallyEq (eventuallyEq_of_mem (hDo.mem_nhds hw) fun y hy => ((F2 y hy).2).symm)).unique h2
    have h4 : ArgOf (-(2 * (G (π' (F w))).arg) + (e.θ (π' (F w)) + ((coverTurn (F w)).im + (π / 2 - 2 * (F w).arg))))
        (deriv N7_1F.J (G (π' (F w))) * (deriv G (π' (F w)) * deriv π' (F w))) :=
      N4_5X.argOf_mul (N9_5Fin.argOf_J' (ne0 hne)) (N4_5X.argOf_mul (hG4 _ (bO hz)) (proj_arg (bH hz)))
    have h5 := N27_1Fin.argOf_inv' h4
    rw [← eq_inv_of_mul_eq_one_right h3, ← hGw w hw, N72_6Fin.Car.arg_ninv (hDH hw)] at h5
    convert h5 using 1
    simp only [hα]; ring
  · intro w hw
    have hz := hFB hw
    obtain ⟨h1, h2⟩ := hGpt _ (bO hz)
    unfold tof
    rw [hcp _ (bH hz), h1, N72_6Fin.Fib.exch_pt h2]
    exact congrArg pt (F2 w hw).2
  · set κ := chi (dual p.K) with hκ
    have hK' : chi p.K = -κ := by rw [hκ, N72_4Fin.chi_neg hK, neg_neg]
    set m : ℂ → ℝ := fun z => p.circular.strength p.K * ω z - p.b * Real.log ‖z‖ with hm
    have hmc : ContinuousOn m (points e.overlap) := (continuousOn_const.mul hω).sub (continuousOn_const.mul
      (continuousOn_id.norm.log fun z hz => norm_ne_zero_iff.2 (hA z hz).1))
    have hWD : win D ≤ hWin := fun w hw => hDH (by have : w ∈ points (win D) := hw; rwa [hDp] at this)
    have hOW : e.overlap ≤ dWin := he.sub
    have mF : MapsTo (fun w => π' (F w)) (points (win D)) (points e.overlap) := by rw [hDp]; exact fun w hw => bO (hFB hw)
    have dF' : DifferentiableOn ℂ (fun w => π' (F w)) (points (win D)) := by rw [hDp]; exact dπ.comp F1 hFB
    have iF' : InjOn (fun w => π' (F w)) (points (win D)) := by rw [hDp]; exact bi.comp hFi hFB
    have mG : MapsTo G (points e.overlap) (points hWin) := fun y hy => (hGpt y hy).2
    set β : ℂ → ℝ := fun w => κ * (2 * w.arg - π) + κ * e.θ (π' (F w)) with hβ
    have cβ : ContinuousOn β (points (win D)) := by
      rw [hDp]; exact (continuousOn_const.mul ((continuousOn_const.mul (cH.mono hDH)).sub continuousOn_const)).add (continuousOn_const.mul cθ)
    have cχ : ContinuousOn (fun z => chi p.K * e.θ z) (points e.overlap) := continuousOn_const.mul hG3
    have f1 : pullAdd e.overlap G (fun z => chi p.K * e.θ z) (-(e.field x.2)) = restrictField e.overlap (-x.2) + regular e.overlap (fun z => -m z) := by
      rw [N34_5FinDsk.pull_neg hG1 hG2 mG cχ]
      have := hread x.2
      unfold coordField at this
      simp only [neg_mul] at this
      rw [this]
      refine N25_2.fld_ext fun φ => ?_
      have h1 : ∀ h : DiskField, restrictField e.overlap h φ = h (asTest dWin φ) := fun h => N2_3R.restrictField_apply hOW h φ
      show -(restrictField e.overlap x.2 φ + regular e.overlap m φ) = restrictField e.overlap (-x.2) φ + regular e.overlap (fun z => -m z) φ
      rw [h1, h1, N25_2.regular_apply (hmc.locallyIntegrableOn e.overlap.isOpen.measurableSet), N25_2.regular_apply (f := fun z => -m z) (hmc.neg.locallyIntegrableOn e.overlap.isOpen.measurableSet)]
      simp only [neg_mul, integral_neg]
      show _ = -(x.2 _) + _
      ring
    have f2 : restrictField (win D) (out p e x) = pullAdd (win D) (fun w => π' (F w)) (fun w => β w - m (π' (F w))) (-x.2) := by
      have cb : ContinuousOn (fun z : ℂ => chi (dual p.K) * (2 * z.arg - π)) (points hWin) :=
        continuousOn_const.mul ((continuousOn_const.mul cH).sub continuousOn_const)
      unfold out centeredOut
      rw [N21_2.restrictField_pullAdd (U := hWin) (V := hWin) hWD hneg.hol hneg.inj hneg.maps cb]
      simp only [sub_eq_add_neg]
      rw [← N72_4Fin.pull_reg (m := fun z => -m z) hOW dF' iF' mF cβ hmc.neg, ← f1, N4_6FieldCompose.pullAdd_comp hG1 hG2 mG cχ dF' iF' mF cβ]
      refine N14_1.pullAdd_congrOn (fun w hw => ?_) (fun w hw => ?_) _
      · rw [hDp] at hw; exact hGw w hw
      · simp only [hβ, hK']; ring
    have cc : ContinuousOn (fun w => corr p (F w) + -κ * α w) (points (win D)) := by
      rw [hDp]; exact (corr_cont.comp cF fun w hw => bH (hFB hw)).add (continuousOn_const.mul hαc)
    have f3 : pullAdd (win D) F (fun w => -κ * α w) (plane p x (win B)) = pullAdd (win D) (fun w => π' (F w)) (fun w => corr p (F w) + -κ * α w) (-x.2) := by
      obtain ⟨g1, g2⟩ := proj_facts (W := win B) (by rw [hWp]; exact bH)
      unfold plane
      rw [N4_6FieldCompose.pullAdd_comp g1 (by rwa [hWp]) g2 (by rw [hWp]; exact corr_cont.mono bH) (by rwa [hDp]) (by rwa [hDp]) (by rwa [hDp, hWp])
        (by rw [hDp]; exact continuousOn_const.mul hαc)]
      rfl
    unfold coordField
    rw [ang_val hp, N21_2.pullAdd_shift_window (by rwa [hDp]) (by rwa [hDp]) (by rwa [hDp, hWp]) (by rw [hDp]; exact continuousOn_const.mul hαc), f3, f2]
    have f4 := N21_2Fin.pullAdd_shift dF' iF' (fun w hw => hOW (mF hw)) cc 0 (-(p.circular.strength p.K * (2 * π * j)))
      (g' := fun w => β w - m (π' (F w))) (fun w hw => ?_) (-x.2)
    · rw [zero_sub, neg_neg] at f4
      rw [← f4, show shift (-x.2) 0 = -x.2 from N25_2.fld_ext fun φ => by rw [N25_2Pin.shift_apply]; ring]
    · rw [hDp] at hw
      have hz := bH (hFB hw)
      have h1 : Real.log ‖π' (F w)‖ = (coverTurn (F w)).re := by rw [hπ', proj_plane hz, Complex.norm_exp, Real.log_exp]
      have h2 := hj _ (hFB hw)
      simp only [hβ, hm, hα, corr, h1, h2, period, ← hκ]
      ring

/-- **`AngStep`.** -/
theorem angStep : AngStep := by
  intro p hf e he x s P hP hPO
  obtain ⟨ω, -, hA, h⟩ := cal_turn hf he
  have hPo : localCoord coneProjection P ∈ points e.overlap := by
    have h1 : pt (localCoord coneProjection P) ∈ e.O ∩ disc := by
      rw [proj_plane hP]
      refine ⟨N72_6Fin.cone_pt (ne0 hP) ▸ hPO, _, ?_, rfl⟩
      show _ ∈ ball (0 : ℂ) 1
      rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_zero, Real.exp_lt_exp]; exact turn_neg hP
    rw [← he.inter] at h1
    obtain ⟨y, hy, e1⟩ := h1
    exact OnePoint.coe_injective e1 ▸ hy
  obtain ⟨j, hj⟩ := N72_4Fin.arg_int (z := localCoord coneProjection P) (by rw [proj_plane hP]; exact N4_5X.argOf_exp _) (hA _ hPo)
  exact ⟨j, j, h x s P hP hPo j hj⟩

end IGBlueprint.Lib.N72_8Fin.Lan
