import IGBlueprint.Lib.N42_2_MoveWord
import IGBlueprint.Lib.N27_4_PocketLaw
import IGBlueprint.Lib.N7_3FinConn
import IGBlueprint.Lib.N14_1LocalField

/-!
Node 42.2, the almost sure prefix of the move statement, first part.  Words fitting the same
wall data have the same graph, and the field of the moved wall data is the field retargeted at
`-x⁻¹`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N42_2

open IGBlueprint IGBlueprint.Lib

private theorem cum_heights422 {k : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered)
    (hv : v.ordered) {F : Set ℝ} (hF : F.Finite) (h : ∀ y ∉ F, w.heights k y = v.heights k y)
    (s : Side) {r : ℝ} (hr : 0 ≤ r) : w.cum s r = v.cum s r := by
  have hfin : ((fun z : ℝ => s.sign * z) ⁻¹' (F ∪ N7_3Fin.spots w s ∪ N7_3Fin.spots v s)).Finite :=
    ((hF.union (Finset.finite_toSet _)).union (Finset.finite_toSet _)).preimage
      fun a _ b _ e => mul_left_cancel₀ (N7_3Fin.sign_ne s) e
  have hne : ∀ᶠ z in 𝓝[>] r, z ∉ (fun z : ℝ => s.sign * z) ⁻¹'
      (F ∪ N7_3Fin.spots w s ∪ N7_3Fin.spots v s) := by
    have h1 := (hfin.sdiff (t := {r})).isClosed.isOpen_compl.mem_nhds
      (x := r) (fun h => h.2 rfl)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hzr hzF
    exact hz ⟨hzF, ne_of_gt hzr⟩
  obtain ⟨z, h1, h2, h3, h4⟩ := ((N7_3Fin.cum_right_cont hw s r).and
    ((N7_3Fin.cum_right_cont hv s r).and (hne.and self_mem_nhdsWithin))).exists
  have hz : 0 < z := hr.trans_lt h4
  have hss : s.sign * (s.sign * z) = z := by rw [← mul_assoc, N7_3Fin.sign_sq, one_mul]
  simp only [mem_preimage, mem_union, not_or, Finset.mem_coe] at h3
  have h5 := h _ h3.1.1
  rw [N7_3Fin.heights_cum hw s (by rw [hss]; exact hz) (N7_3Fin.not_spot h3.1.2),
    N7_3Fin.heights_cum hv s (by rw [hss]; exact hz) (N7_3Fin.not_spot h3.2), hss, h1, h2] at h5
  have h6 := mul_left_cancel₀ (mul_ne_zero (N7_3Fin.sign_ne s) (N7_3Fin.lam_pos hk).ne') h5
  linarith

/-- Two words fitting the same wall data have the same coupled law. -/
theorem paired_fits422 (K : ℝ) (hK : 0 < K) (b : Steps) (v v' : Word) (h : Fits422 K v b)
    (h' : Fits422 K v' b) : paired K v = paired K v' := by
  have hv : v.ordered := h.1.1
  have hv' : v'.ordered := h'.1.1
  set c : ℝ := -π * chi (dual K) with hc
  set F : Finset ℝ := b.changes ∪ (v.outerSteps K).changes ∪ (v'.outerSteps K).changes with hF
  have hout : ∀ y ∉ F, (v.outerSteps K).value y = (v'.outerSteps K).value y := by
    intro y hy
    simp only [hF, Finset.mem_union, not_or] at hy
    rw [← h.2.2 y hy.1.1 hy.1.2, ← h'.2.2 y hy.1.1 hy.2]
  have hwall : ∀ z ∉ insert (0 : ℝ) (F.image fun y => -y⁻¹), v.heights K z = v'.heights K z := by
    intro z hz
    rw [Finset.mem_insert, not_or] at hz
    have hy : -z⁻¹ ∉ F := fun hy => hz.2 (Finset.mem_image.2 ⟨_, hy, by
      rw [inv_neg, inv_inv, neg_neg]⟩)
    have he := hout _ hy
    change -(v.heights K (-(-z⁻¹)⁻¹)) + (if -z⁻¹ < 0 then -c else c)
      = -(v'.heights K (-(-z⁻¹)⁻¹)) + (if -z⁻¹ < 0 then -c else c) at he
    rw [inv_neg, inv_inv, neg_neg] at he
    exact neg_injective (add_right_cancel he)
  exact N27_4.paired_eq_of_cum hK hv hv' fun s r hr =>
    cum_heights422 hK hv hv' (Finset.finite_toSet _)
      (fun y hy => hwall y (by simpa only [Finset.mem_coe] using hy)) s hr

/-- Words fitting the same wall data have the same graph. -/
theorem graphPath_fits422 (K : ℝ) (hK : 0 < K) (b : Steps) (v v' : Word) (h : Fits422 K v b)
    (h' : Fits422 K v' b) : graphPath K v = graphPath K v' := by
  unfold graphPath
  congr 1
  funext G
  unfold FieldGraph
  rw [paired_fits422 K hK b v v' h h']

private theorem neg_pullAdd422 {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ}
    (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hm : MapsTo f (points V) (points U)) (hb : ContinuousOn b (points V)) (h : Fld U) :
    pullAdd V f (fun z => -b z) (-h) = -(pullAdd V f b h) := by
  obtain ⟨P, hPs, hP, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb
  obtain ⟨Q, hQs, hQ, -, hQj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm hb.neg
  refine ContinuousLinearMap.ext fun φ => ?_
  have hQP : Q φ = P φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hne : deriv f z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn V.isOpen hd hi hz
      exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
        ((hQj φ z hz).trans (hPj φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hQs φ h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hPs φ h'))]
  change pullAdd V f (-b) (-h) φ = -(pullAdd V f b h φ)
  rw [hQ, hP, hQP]
  have e : (∫ z, (-b) z * φ z) = -∫ z, b z * φ z := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Pi.neg_apply, neg_mul]
  change -(h (P φ)) + ∫ z, (-b) z * φ z = -(h (P φ) + ∫ z, b z * φ z)
  rw [e, neg_add]

/-- Moving the recentred field and exchanging again is one change of coordinates. -/
theorem signed_move422 (k x : ℝ) (g : HField) :
    signedIn k (moveField hWin (x : ℂ) 0 (centeredOut k g)) =
      pullAdd hWin (fun z => N7_1F.J (N7_1F.J z + x))
        (fun z => -(chi k * (2 * (N7_1F.J z + x).arg - π) + 0)
          + chi k * (π - 2 * z.arg)) g := by
  have hd : DifferentiableOn ℂ N7_1F.J (points hWin) := N7_1F.differentiableOn_J
  have hi : InjOn N7_1F.J (points hWin) := N7_1F.injOn_J
  have hm : MapsTo N7_1F.J (points hWin) (points hWin) := N7_1F.mapsTo_J
  have htd : DifferentiableOn ℂ (fun w : ℂ => w + x) (points hWin) :=
    (differentiable_id.add_const (x : ℂ)).differentiableOn
  have hti : InjOn (fun w : ℂ => w + x) (points hWin) := fun a _ b _ h => add_right_cancel h
  have htm : MapsTo (fun w : ℂ => w + x) (points hWin) (points hWin) := by
    intro z hz
    change 0 < (z + (x : ℂ)).im
    have hz' : 0 < z.im := hz
    simpa using hz'
  have hc : ContinuousOn (fun z : ℂ => chi k * (2 * z.arg - π)) (points hWin) := by
    refine ((continuousOn_angle k 0).neg).congr fun z _ => ?_
    simp [angleMean]
    ring
  have hb : ContinuousOn (fun z : ℂ => chi k * (π - 2 * z.arg)) (points hWin) := by
    refine hc.neg.congr fun z _ => ?_
    change _ = -(chi k * (2 * z.arg - π))
    ring
  have h1 : moveField hWin (x : ℂ) 0 (centeredOut k g) =
      pullAdd hWin (N7_1F.J ∘ fun w : ℂ => w + x)
        (fun z => chi k * (2 * (z + x).arg - π) + 0) (-g) := by
    exact N4_6FieldCompose.pullAdd_comp hd hi hm hc htd hti htm continuousOn_const (-g)
  have hcd : DifferentiableOn ℂ (N7_1F.J ∘ fun w : ℂ => w + x) (points hWin) := hd.comp htd htm
  have hci : InjOn (N7_1F.J ∘ fun w : ℂ => w + x) (points hWin) := hi.comp hti htm
  have hcm : MapsTo (N7_1F.J ∘ fun w : ℂ => w + x) (points hWin) (points hWin) := hm.comp htm
  have hcc : ContinuousOn (fun z : ℂ => chi k * (2 * (z + x).arg - π) + 0) (points hWin) :=
    (hc.comp htd.continuousOn htm).add continuousOn_const
  have h2 : -(moveField hWin (x : ℂ) 0 (centeredOut k g)) =
      pullAdd hWin (N7_1F.J ∘ fun w : ℂ => w + x)
        (fun z => -(chi k * (2 * (z + x).arg - π) + 0)) g := by
    rw [h1, ← neg_pullAdd422 hcd hci hcm hcc, neg_neg]
  change pullAdd hWin N7_1F.J (fun z => chi k * (π - 2 * z.arg))
    (-(moveField hWin (x : ℂ) 0 (centeredOut k g))) = _
  rw [h2]
  exact N4_6FieldCompose.pullAdd_comp hcd hci hcm hcc.neg hd hi hm hb g

private theorem arg_sum422 {z : ℂ} (hz : 0 < z.im) {x : ℝ} (hx : x ≠ 0) :
    (z + ((-x⁻¹ : ℝ) : ℂ)).arg
      = z.arg + ((x : ℂ) + N7_1F.J z).arg - (if x < 0 then π else 0) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  set u : ℂ := (x : ℂ) + N7_1F.J z with hu
  have huim : 0 < u.im := by
    have h1 : u.im = (-z⁻¹).im := by simp [hu, N7_1F.J]
    rw [h1, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 hz0)
  have hu0 : u ≠ 0 := fun h => by simp [h] at huim
  have ha : 0 < z.arg ∧ z.arg < π :=
    ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz.le)
      (fun h => hz.ne' (Complex.arg_eq_zero_iff.1 h.symm).2),
      Complex.arg_lt_pi_iff.2 (Or.inr hz.ne')⟩
  have hb : 0 < u.arg ∧ u.arg < π :=
    ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 huim.le)
      (fun h => huim.ne' (Complex.arg_eq_zero_iff.1 h.symm).2),
      Complex.arg_lt_pi_iff.2 (Or.inr huim.ne')⟩
  have he : z + ((-x⁻¹ : ℝ) : ℂ) = ((x⁻¹ : ℝ) : ℂ) * (z * u) := by
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    rw [hu]
    unfold N7_1F.J
    push_cast
    field_simp
  have hw : 0 < (z + ((-x⁻¹ : ℝ) : ℂ)).im := by simpa using hz
  have hwa : 0 ≤ (z + ((-x⁻¹ : ℝ) : ℂ)).arg ∧ (z + ((-x⁻¹ : ℝ) : ℂ)).arg ≤ π :=
    ⟨Complex.arg_nonneg_iff.2 hw.le, Complex.arg_le_pi _⟩
  have hang : ((z * u).arg : Real.Angle) = (z.arg + u.arg : ℝ) := by
    rw [Complex.arg_mul_coe_angle hz0 hu0, Real.Angle.coe_add]
  have key : ∀ t : ℝ, t ∈ Ioc (-π) π → ((z + ((-x⁻¹ : ℝ) : ℂ)).arg : Real.Angle) = t →
      (z + ((-x⁻¹ : ℝ) : ℂ)).arg = t := by
    intro t ht h
    have h' := congrArg Real.Angle.toReal h
    rwa [Complex.arg_coe_angle_toReal_eq_arg, Real.Angle.toReal_coe_eq_self_iff.2 ht] at h'
  -- the sum of the two arguments lies in `(0, 2π)`; compare modulo a full turn
  rcases lt_or_gt_of_ne hx with hx' | hx'
  · rw [if_pos hx']
    refine key _ ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2, Real.pi_pos]⟩ ?_
    have hxi : x⁻¹ < 0 := inv_lt_zero.2 hx'
    have h1 : (z + ((-x⁻¹ : ℝ) : ℂ)).arg = (((-x⁻¹ : ℝ) : ℂ) * -(z * u)).arg := by
      rw [he]
      push_cast
      ring_nf
    rw [h1, Complex.arg_real_mul _ (by linarith : (0 : ℝ) < -x⁻¹),
      Complex.arg_neg_coe_angle (mul_ne_zero hz0 hu0), hang, Real.Angle.coe_sub,
      sub_eq_add_neg, Real.Angle.neg_coe_pi]
  · rw [if_neg (not_lt.2 hx'.le), sub_zero]
    have h1 : (z + ((-x⁻¹ : ℝ) : ℂ)).arg = (z * u).arg := by
      rw [he, Complex.arg_real_mul _ (inv_pos.2 hx')]
    have h2 : ((z + ((-x⁻¹ : ℝ) : ℂ)).arg : Real.Angle) = (z.arg + u.arg : ℝ) := by
      rw [h1, hang]
    have h3 : z.arg + u.arg ≤ π := by
      by_contra hlt
      have h4 : ((z + ((-x⁻¹ : ℝ) : ℂ)).arg : Real.Angle) = (z.arg + u.arg - 2 * π : ℝ) := by
        rw [h2, Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]
      have h5 := key _ ⟨by linarith [not_le.1 hlt], by linarith [ha.2, hb.2]⟩ h4
      linarith [ha.2, hb.2, hwa.1]
    exact key _ ⟨by linarith [ha.1, hb.1, Real.pi_pos], h3⟩ h2

/-- The field of the moved wall data is the field retargeted at `-x⁻¹`. -/
theorem signed_target422 (K x : ℝ) (hK : 0 < K) (hx : x ≠ 0) (g : HField) :
    signedIn (dual K) (moveField hWin (x : ℂ) 0 (centeredOut (dual K) g))
      = targetField K (-x⁻¹) g := by
  rw [signed_move422]
  unfold targetField coordField
  have hmap : ∀ z ∈ points hWin, N7_1F.J (N7_1F.J z + x) = localCoord (targetMap (-x⁻¹)) z := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hz0 : z ≠ 0 := N7_1F.ne_zero_of_mem hz
    have hne : z ≠ -((-x⁻¹ : ℝ) : ℂ) := fun h => by
      rw [h] at hz'
      simp at hz'
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have e1 : targetMap (-x⁻¹) (pt z)
        = pt (((-x⁻¹ : ℝ) : ℂ) * z / (((-x⁻¹ : ℝ) : ℂ) + z)) := by
      change (if z = -((-x⁻¹ : ℝ) : ℂ) then pole else _) = _
      exact if_neg hne
    unfold localCoord
    rw [Function.comp_apply, Function.comp_apply, e1]
    change _ = ((-x⁻¹ : ℝ) : ℂ) * z / (((-x⁻¹ : ℝ) : ℂ) + z)
    have h2 : ((-x⁻¹ : ℝ) : ℂ) + z ≠ 0 := fun h => hne (by
      linear_combination h)
    have h3 : N7_1F.J z + (x : ℂ) ≠ 0 := by
      intro h
      refine h2 ?_
      unfold N7_1F.J at h
      push_cast
      field_simp at h ⊢
      linear_combination h
    unfold N7_1F.J at h3 ⊢
    push_cast at h2 ⊢
    field_simp at h2 h3 ⊢
  refine N14_1.pullAdd_congrOn hmap (fun z hz => ?_) g
  have hz' : 0 < z.im := hz
  have hsum := arg_sum422 hz' hx
  have hchi : chi (dual K) = -chi K := N72_10.chi_dual_eq_neg hK
  have hcomm : N7_1F.J z + (x : ℂ) = (x : ℂ) + N7_1F.J z := add_comm _ _
  change -(chi (dual K) * (2 * (N7_1F.J z + x).arg - π) + 0) + chi (dual K) * (π - 2 * z.arg)
    = -chi K * targetArgument (-x⁻¹) z
  unfold targetArgument
  have hif : (if -x⁻¹ < (0 : ℝ) then π else 0) = if x < 0 then 0 else π := by
    rcases lt_or_gt_of_ne hx with h | h
    · rw [if_pos h, if_neg]
      exact not_lt.2 (neg_nonneg.2 (inv_lt_zero.2 h).le)
    · rw [if_neg (not_lt.2 h.le), if_pos]
      exact neg_neg_of_pos (inv_pos.2 h)
  rw [hif, hcomm, hsum, hchi]
  split_ifs <;> ring

end IGBlueprint.Lib.N42_2
