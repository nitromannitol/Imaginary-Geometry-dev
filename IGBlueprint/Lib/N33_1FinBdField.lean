import IGBlueprint.Lib.N33_1FinBase
import IGBlueprint.Lib.N33_1FinBdWord
import IGBlueprint.Lib.N16_1FinMob
import IGBlueprint.Lib.N17_1FinWord
import IGBlueprint.Lib.N4_5J
import IGBlueprint.Lib.N4_6Unzip

/-!
# Node 33.1, the real targets: the field

The counterflow of `g` is coupled with the returned field `-g(-1/z) + a - 2 χ' arg z`. Moving `g` by the translation by
`-1/e` moves the returned field by the coordinate change of the target `e`: `field_move`. The constants agree on both sides of
the origin (`arg_target`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N33_1FinBd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N16_1Fin (mob mob_mob)
open InteractingSLE InteractingSLE.Sec7.StripSysField
open QuantumZipper (chiC)

/-! ### Transported test functions -/

theorem deriv_chart {c : Chart} (hc : c.IsConformal) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    deriv c.1 (c.2.1 w) * deriv c.2.1 w = 1 := by
  have hd1 : DifferentiableAt ℂ c.1 (c.2.1 w) :=
    hc.differentiableOn_fwd.differentiableAt (c.dom.isOpen.mem_nhds (hc.inv_mem_dom hw))
  have hd2 : DifferentiableAt ℂ c.2.1 w :=
    (hc.1 : DifferentiableOn ℂ c.2.1 QuantumZipper.H).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)
  have hid : HasDerivAt (c.1 ∘ c.2.1) 1 w := by
    refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
    filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with y hy
    exact hc.2.2 y hy
  exact (hd1.hasDerivAt.comp w hd2.hasDerivAt).unique hid

theorem push_inv {c : Chart} (hc : c.IsConformal) (φ : HTest) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    Chart.pushTest hc φ (c.2.1 w) * ‖deriv c.2.1 w‖ ^ 2 = φ w := by
  rw [Chart.pushTest_apply_of_mem hc φ (hc.inv_mem_dom hw), show c.1 (c.2.1 w) = w from hc.2.2 w hw,
    mul_right_comm, ← mul_pow, ← norm_mul, deriv_chart hc hw, norm_one, one_pow, one_mul]

/-- Two chains of conformal charts with the same composition transport the tests in the same way. -/
theorem push_comp {c₁ c₂ d₁ d₂ : Chart} (h1 : c₁.IsConformal) (h2 : c₂.IsConformal) (k1 : d₁.IsConformal)
    (k2 : d₂.IsConformal) (he : ∀ w ∈ QuantumZipper.H, c₂.2.1 (c₁.2.1 w) = d₂.2.1 (d₁.2.1 w))
    (hs : ∀ z ∈ QuantumZipper.H, ∃ w ∈ QuantumZipper.H, c₂.2.1 (c₁.2.1 w) = z) (φ : HTest) :
    Chart.pushTest h2 (Chart.pushTest h1 φ) = Chart.pushTest k2 (Chart.pushTest k1 φ) := by
  have key : ∀ {a b : Chart} (ha : a.IsConformal) (hb : b.IsConformal) {w : ℂ}, w ∈ QuantumZipper.H →
      Chart.pushTest hb (Chart.pushTest ha φ) (b.2.1 (a.2.1 w)) * ‖deriv (fun y => b.2.1 (a.2.1 y)) w‖ ^ 2 = φ w ∧
        deriv (fun y => b.2.1 (a.2.1 y)) w ≠ 0 := by
    intro a b ha hb w hw
    have hw' : a.2.1 w ∈ QuantumZipper.H := ha.2.1 hw
    have e : deriv (fun y => b.2.1 (a.2.1 y)) w = deriv b.2.1 (a.2.1 w) * deriv a.2.1 w := by
      have hd1 : DifferentiableAt ℂ b.2.1 (a.2.1 w) :=
        (hb.1 : DifferentiableOn ℂ b.2.1 QuantumZipper.H).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw')
      have hd2 : DifferentiableAt ℂ a.2.1 w :=
        (ha.1 : DifferentiableOn ℂ a.2.1 QuantumZipper.H).differentiableAt (QuantumZipper.isOpen_H.mem_nhds hw)
      exact (hd1.hasDerivAt.comp w hd2.hasDerivAt).deriv
    rw [e]
    refine ⟨?_, mul_ne_zero (right_ne_zero_of_mul_eq_one (deriv_chart hb hw'))
      (right_ne_zero_of_mul_eq_one (deriv_chart ha hw))⟩
    rw [norm_mul, mul_pow, ← mul_assoc, push_inv hb _ hw', push_inv ha φ hw]
  ext z
  by_cases hz : z ∈ QuantumZipper.H
  · obtain ⟨w, hw, rfl⟩ := hs z hz
    have e : deriv (fun y => c₂.2.1 (c₁.2.1 y)) w = deriv (fun y => d₂.2.1 (d₁.2.1 y)) w :=
      Filter.EventuallyEq.deriv_eq (by filter_upwards [QuantumZipper.isOpen_H.mem_nhds hw] with y hy using he y hy)
    obtain ⟨a1, a2⟩ := key h1 h2 hw
    have b1 := (key k1 k2 hw).1
    rw [← he w hw, ← e] at b1
    exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 a2)) (a1.trans b1.symm)
  · exact ((Chart.pushTest h2 _).zero_on_compl hz).trans ((Chart.pushTest k2 _).zero_on_compl hz).symm

/-! ### The map of a real target on the half-plane -/

variable {e : ℝ}

theorem mob_target (he : e ≠ 0) : N16_1Fin.Mob (targetMap e) := by
  rw [N33_1Fin.targetMap_eq he]; exact mob_mob _

theorem add_ne {z : ℂ} (hz : z ∈ H) : (e : ℂ) + z ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  have h2 : 0 < z.im := hz
  simp at h1
  exact h2.ne' h1

theorem coord_target {z : ℂ} (hz : z ∈ H) : localCoord (targetMap e) z = e * z / (e + z) := by
  have h1 : z ≠ -(e : ℂ) := fun h => add_ne (e := e) hz (by rw [h]; ring)
  change value (if z = -(e : ℂ) then pole else pt (e*z/(e+z))) = _
  rw [ite_eq_right h1]
  rfl

theorem conf_target (he : e ≠ 0) : (N4_5J.pchart (localCoord (targetMap e)) (targetArgument e)).IsConformal ∧
    InjOn (localCoord (targetMap e)) QuantumZipper.H := by
  have hm := mob_target he
  have hi : InjOn (localCoord (targetMap e)) QuantumZipper.H := fun z hz y hy h => by
    have h1 : targetMap e (pt z) = targetMap e (pt y) := by rw [(hm.at hz).1, (hm.at hy).1, h]
    exact OnePoint.coe_injective (hm.bij.1 h1)
  exact ⟨N4_5J.isConformal_pchart (fun z hz => (hm.hol z hz).differentiableWithinAt) (fun z hz => (hm.at hz).2) hi, hi⟩

/-- **The argument of the target map.** -/
theorem arg_target (he : e ≠ 0) {z : ℂ} (hz : z ∈ H) :
    -2 * z.arg = -2 * (localCoord (targetMap e) z).arg + targetArgument e z := by
  have hz' : 0 < z.im := hz
  have hm : 0 < (localCoord (targetMap e) z).im := ((mob_target he).at hz).2
  rw [coord_target hz] at hm ⊢
  have h1 : 0 < (z + e).im := by simpa using hz'
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz'
  have hze : z + (e : ℂ) ≠ 0 := by rw [add_comm]; exact add_ne hz
  have a1 : 0 < z.arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) fun h => by
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    exact hz'.ne' this
  have a2 := Complex.arg_lt_pi_iff.2 (Or.inr hz'.ne')
  have b1 : 0 < (z + e).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 h1.le) fun h => by
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    exact h1.ne' this
  have b2 := Complex.arg_lt_pi_iff.2 (Or.inr h1.ne')
  set c : ℝ := if e < 0 then Real.pi else 0 with hc
  have hexp : Complex.exp ((c : ℂ) * Complex.I) * (|e| : ℝ) = e := by
    by_cases h : e < 0
    · rw [hc, ite_eq_left h, Complex.exp_pi_mul_I, abs_of_neg h]; push_cast; ring
    · rw [hc, ite_eq_right h, abs_of_nonneg (not_lt.1 h)]; simp
  have hr : 0 < |e| * ‖z‖ / ‖z + e‖ := by
    have := norm_pos_iff.2 hz0
    have := norm_pos_iff.2 hze
    have := abs_pos.2 he
    positivity
  have key : (e : ℂ) * z / (e + z) =
      ((|e| * ‖z‖ / ‖z + e‖ : ℝ) : ℂ) * Complex.exp (((z.arg - (z + e).arg + c : ℝ) : ℂ) * Complex.I) := by
    have p1 := Complex.norm_mul_exp_arg_mul_I z
    have p2 := Complex.norm_mul_exp_arg_mul_I (z + e)
    have n2 : (‖z + e‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hze
    have e1 : Complex.exp (((z.arg - (z + e).arg + c : ℝ) : ℂ) * Complex.I) =
        Complex.exp (z.arg * Complex.I) / Complex.exp ((z + e).arg * Complex.I) * Complex.exp (c * Complex.I) := by
      rw [← Complex.exp_sub, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, add_comm (e : ℂ) z]
    nth_rw 1 [← hexp, ← p1]
    nth_rw 1 [← p2]
    push_cast
    field_simp
  have hang : z.arg - (z + e).arg + c ∈ Ioc (-Real.pi) Real.pi := by
    refine ⟨by rw [hc]; split_ifs <;> linarith [Real.pi_pos], ?_⟩
    by_cases h : e < 0
    · by_contra h3
      rw [hc, ite_eq_left h] at h3
      rw [key, hc, ite_eq_left h, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at hm
      have h4 : 0 < Real.sin (z.arg - (z + e).arg + Real.pi) := (mul_pos_iff_of_pos_left hr).1 hm
      rw [Real.sin_add_pi] at h4
      have h5 : 0 ≤ Real.sin (z.arg - (z + e).arg) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    · rw [hc, ite_eq_right h]; linarith
  have harg : ((e : ℂ) * z / (e + z)).arg = z.arg - (z + e).arg + c := by
    rw [key, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I, toIocMod_eq_self (Real.two_pi_pos)]
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring]
  rw [harg]
  unfold targetArgument
  rw [← hc]
  ring

theorem cont_targetArgument : ContinuousOn (targetArgument e) QuantumZipper.H := by
  unfold targetArgument
  refine continuousOn_const.mul (ContinuousOn.sub (fun z hz => ?_) continuousOn_const)
  have h : 0 < z.im := hz
  exact ((Complex.continuousAt_arg (Or.inr (by simpa using h.ne'))).comp
    (f := fun z : ℂ => z + e) (continuousAt_id.add continuousAt_const)).continuousWithinAt

/-! ### The field -/

theorem chi_neg {K : ℝ} (hK : 0 < K) : chiC (dual K) = -chi K := by
  have h1 := two_pi_chi hK
  have h2 := N17_1Fin.chi_crit hK
  have h3 : sleLambda K = Real.pi / Real.sqrt K := rfl
  have h4 : Real.pi * (chiC (dual K) + chi K) = 0 := by
    rw [h3] at h2
    unfold crit at h2
    linear_combination h2 + h1 / 2
  linarith [(mul_eq_zero.1 h4).resolve_left Real.pi_ne_zero]

/-- **The returned field of the recentred field is the field seen from the target.** -/
theorem field_move {K : ℝ} (hK : 0 < K) (he : e ≠ 0) (a : ℝ) (g : HField) :
    returnField a (chiC (dual K)) (Exist.flowField (-e⁻¹) 0 g) =
      targetField K e (returnField a (chiC (dual K)) g) := by
  obtain ⟨hc, hi⟩ := conf_target he
  have hr := isConformal_infinityReturnChart
  have hs := Exist.isConformal_shiftChart (-e⁻¹)
  have hce : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he
  show _ = pullAdd hWin (localCoord (targetMap e)) (fun z => -chi K * targetArgument e z) _
  rw [N4_5J.pullAdd_eq_pchart hc hi cont_targetArgument]
  ext φ
  have hpush : Chart.pushTest hs (Chart.pushTest hr φ) = Chart.pushTest hr (Chart.pushTest hc φ) := by
    refine push_comp hr hs hc hr (fun w hw => ?_) (fun z hz => ?_) φ
    · show -w⁻¹ + ((-e⁻¹ : ℝ) : ℂ) = -(localCoord (targetMap e) w)⁻¹
      have hw0 : w ≠ 0 := mem_H_ne_zero hw
      have h2 : (e : ℂ) + w ≠ 0 := add_ne hw
      rw [coord_target hw]
      push_cast
      field_simp
      ring
    · refine ⟨-(z - ((-e⁻¹ : ℝ) : ℂ))⁻¹, negInv_mem_H ?_, ?_⟩
      · show 0 < (z - ((-e⁻¹ : ℝ) : ℂ)).im
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact hz
      · show -(-(z - ((-e⁻¹ : ℝ) : ℂ))⁻¹)⁻¹ + ((-e⁻¹ : ℝ) : ℂ) = z
        rw [negInv_negInv]
        ring
  have hlift : ContinuousOn infinitySourceChart.2.2 QuantumZipper.H := continuousOn_infinitySourceChart_lift'
  have hcf : ContinuousOn (localCoord (targetMap e)) QuantumZipper.H := fun z hz =>
    ((mob_target he).hol z hz).continuousAt.continuousWithinAt
  have hint : ∫ w, infinitySourceChart.2.2 w * φ w =
      (∫ w, infinitySourceChart.2.2 (localCoord (targetMap e) w) * φ w) + ∫ w, targetArgument e w * φ w := by
    have i1 : Integrable fun w => infinitySourceChart.2.2 (localCoord (targetMap e) w) * φ w :=
      N37_3.integrable_mul_test (hlift.comp hcf hc.2.1) φ
    rw [← integral_add i1 (N37_3.integrable_mul_test cont_targetArgument φ)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    by_cases hw : w ∈ QuantumZipper.H
    · show infinitySourceChart.2.2 w * φ w = infinitySourceChart.2.2 (localCoord (targetMap e) w) * φ w +
        targetArgument e w * φ w
      rw [infinitySourceChart_lift, infinitySourceChart_lift, arg_target he hw]
      ring
    · have h0 : φ w = 0 := φ.zero_on_compl hw
      simp only [h0, mul_zero, add_zero]
  have hone : ∫ w, Chart.pushTest hc φ w = ∫ w, φ w := by
    have h := Chart.integral_mul_pushTest hc φ (fun _ => 1)
    simpa only [one_mul] using h
  have hl2 : ∫ w, infinitySourceChart.2.2 w * Chart.pushTest hc φ w =
      ∫ w, infinitySourceChart.2.2 (localCoord (targetMap e) w) * φ w := Chart.integral_mul_pushTest hc φ _
  rw [returnField_apply, Exist.flowField_apply, Chart.chartTransport_apply hc (N4_5J.locInt_lift hi cont_targetArgument),
    N4_5J.integral_lift hi, returnField_apply, hpush, hone, hl2, hint, chi_neg hK]
  ring

theorem measurable_targetField {K : ℝ} (he : e ≠ 0) : Measurable (targetField K e) := by
  obtain ⟨hc, hi⟩ := conf_target he
  have h : targetField K e = Chart.chartTransport hc 1 0 (-chi K) := by
    funext g
    exact N4_5J.pullAdd_eq_pchart hc hi cont_targetArgument _ g
  rw [h]
  exact Chart.measurable_chartTransport _ _ _ _

end IGBlueprint.Lib.N33_1FinBd
