import MoT.S03F1
import MoT.S03S2A
import MoT.Sk15Def
import MoT.S11ZGB

/-!
# 15.A52, part C: the field `G - θ log|z|` in the chart `1 - x/z` of the contact `x`

`fld_law`: the image of the model law by the chart is a pinned free field plus the function `gx`. The pin is the semicircle of radius `x` about
`1`, so it is off the half-disk of radius `1 - x` about `0`; the function is smooth off the point `1`, the old point `∞`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A52

open MoT.Anc MoT.Sk15 MoT.S03F1

variable {x : ℝ} {γ θ : ℝ}

/-! ## The pin -/

/-- The semicircle of radius `x` about `1`. -/
def pin (x : ℝ) : Measure ℂ := semi.map fun u => (x : ℂ) * u + 1

/-- The inverse of the affine map. -/
def aff (x : ℝ) (z : ℂ) : ℂ := (z - 1) / x

theorem meas_aff : Measurable fun u : ℂ => (x : ℂ) * u + 1 := (measurable_id.const_mul _).add_const _

theorem aff_sub (hx : 0 < x) (z u : ℂ) : z - (x * u + 1) = x * (aff x z - u) := by
  have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  unfold aff; field_simp; ring

theorem norm_x (hx : 0 < x) : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]

theorem star_aff (u : ℂ) : star ((x : ℂ) * u + 1) = x * star u + 1 := by simp

/-- `log (x t) = log x + log t` for the kernels, off the diagonal. -/
theorem kerC_aff (hx : 0 < x) {z u : ℂ} (h : aff x z ≠ u) : kerC z (x * u + 1) = kerC (aff x z) u - Real.log x := by
  unfold kerC
  rw [aff_sub hx, norm_mul, norm_x hx, Real.log_mul hx.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 h))]; ring

theorem kerC_star' (hx : 0 < x) {z u : ℂ} (h : aff x z ≠ star u) : kerC z (star (x * u + 1)) = kerC (aff x z) (star u) - Real.log x := by
  rw [star_aff]; exact kerC_aff hx h

theorem kerH_split (z w : ℂ) : kerH z w = kerC z w + kerC z (star w) := by unfold kerH kerC; ring

theorem kerH_aff (hx : 0 < x) {z u : ℂ} (h : aff x z ≠ u) (h' : aff x z ≠ star u) :
    kerH z (x * u + 1) = kerH (aff x z) u - 2 * Real.log x := by
  rw [kerH_split, kerH_split, kerC_aff hx h, kerC_star' hx h']; ring

/-- The unit semicircle has no atoms. -/
theorem semi_atom (z : ℂ) : ∀ᵐ u ∂semi, z ≠ u ∧ z ≠ star u := by
  have h : ∀ y : ℂ, ∀ᵐ w ∂circ, w ≠ y := fun y => by
    have : circ {y} = 0 := QuantumZipper.ZeroReg.circleUnif_singleton_zr 0 one_ne_zero y
    exact measure_eq_zero_iff_ae_notMem.1 this
  unfold semi QuantumZipper.foldedCircle
  have hm : MeasurableSet {u : ℂ | z ≠ u ∧ z ≠ star u} :=
    (measurableSet_eq_fun measurable_const measurable_id).compl.inter (measurableSet_eq_fun measurable_const continuous_star.measurable).compl
  refine (ae_map_iff QuantumZipper.measurable_foldH.aemeasurable hm).2 ?_
  filter_upwards [h z, h (star z)] with w h1 h2
  rcases foldH_cases w with e | e <;> rw [e]
  · exact ⟨h1.symm, fun h3 => h2 (by rw [h3, star_star])⟩
  · exact ⟨fun h3 => h2 (by rw [h3, star_star]), by rw [star_star]; exact h1.symm⟩

theorem aff_inv (hx : 0 < x) (u : ℂ) : aff x (x * u + 1) = u := by
  have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  unfold aff; field_simp; ring

theorem inv_aff (hx : 0 < x) (z : ℂ) : x * aff x z + 1 = z := by
  have : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  unfold aff; field_simp; ring

theorem cont_aff : Continuous (aff x) := (continuous_id.sub continuous_const).div_const _

theorem pot_pin (hx : 0 < x) (z : ℂ) : pot kerC (pin x) z = pot kerC semi (aff x z) - Real.log x := by
  unfold pot pin
  rw [integral_map meas_aff.aemeasurable (meas_kerC z).aestronglyMeasurable,
    integral_congr_ae ((semi_atom (aff x z)).mono fun u hu => kerC_aff hx hu.1), integral_sub (int_semi _) (integrable_const _)]
  simp

instance prob_pin : IsProbabilityMeasure (pin x) := (Measure.isProbabilityMeasure_map_iff meas_aff.aemeasurable).2 inferInstance

theorem int_pin (hx : 0 < x) (z : ℂ) : Integrable (kerC z) (pin x) := by
  refine (integrable_map_measure (meas_kerC z).aestronglyMeasurable meas_aff.aemeasurable).2 ?_
  exact ((int_semi (aff x z)).sub (integrable_const (Real.log x))).congr ((semi_atom (aff x z)).mono fun u hu => (kerC_aff hx hu.1).symm)

theorem isPin_pin (hx : 0 < x) : IsPin hWin (pin x) where
  prob := inferInstance
  bdd := ⟨x + 1, (ae_map_iff meas_aff.aemeasurable (measurableSet_le measurable_norm measurable_const)).2 (by
    filter_upwards [semi_norm] with u hu
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hu, norm_x hx]; simp)⟩
  mem := by
    have hcl : closure (points hWin) = {w : ℂ | 0 ≤ w.im} := Complex.closure_setOfPred_lt_im 0
    have h := semi_mem
    rw [hcl] at h ⊢
    refine (ae_map_iff meas_aff.aemeasurable (measurableSet_le measurable_const Complex.measurable_im)).2 ?_
    filter_upwards [h] with u hu
    have hu' : 0 ≤ u.im := hu
    simpa using mul_nonneg hx.le hu'
  int := int_pin hx
  cont := by
    rw [show pot kerC (pin x) = fun z => pot kerC semi (aff x z) - Real.log x from funext (pot_pin hx)]
    exact (semi_isPin.cont.comp cont_aff).sub continuous_const

theorem potH_pin (hx : 0 < x) (z : ℂ) : pot kerH (pin x) z = -(2 * Real.posLog ‖aff x z‖) - 2 * Real.log x := by
  have e : aff x (star z) = star (aff x z) := by simp [aff]
  have h := pot_kerH_semi (aff x z)
  rw [pot_kerH int_semi] at h
  rw [pot_kerH (int_pin hx), pot_pin hx, pot_pin hx, e]
  linarith

theorem pin_radius (hx : 0 < x) : ∀ᵐ w ∂pin x, ‖w - 1‖ = x := by
  refine (ae_map_iff meas_aff.aemeasurable (measurableSet_eq_fun (measurable_id.sub_const 1).norm measurable_const)).2 ?_
  filter_upwards [semi_norm] with u hu
  show ‖(x : ℂ) * u + 1 - 1‖ = x
  rw [add_sub_cancel_right, norm_mul, hu, norm_x hx, mul_one]

/-- The kernel pinned on the semicircle about `1`. -/
theorem pinKer_pin (hx : 0 < x) {z w : ℂ} (h : z ≠ w) (h' : z ≠ star w) :
    pinKer kerH (pin x) z w = kerH (aff x z) (aff x w) + 2 * (Real.posLog ‖aff x z‖ + Real.posLog ‖aff x w‖) := by
  have h0 : ∫ u, pot kerH (pin x) u ∂pin x = -(2 * Real.log x) := by
    rw [integral_congr_ae (g := fun _ => -(2 * Real.log x)) (by
      filter_upwards [pin_radius hx] with u hu
      rw [potH_pin hx, aff, norm_div, hu, norm_x hx, div_self hx.ne']; simp)]
    simp
  have h1 : aff x z ≠ aff x w := fun e => h (by rw [← inv_aff hx z, e, inv_aff hx])
  have h2 : aff x z ≠ star (aff x w) := fun e => h' (by rw [← inv_aff hx z, e, ← star_aff, inv_aff hx])
  have h3 := kerH_aff hx h1 h2
  rw [inv_aff hx] at h3
  unfold pinKer
  rw [h0, potH_pin hx, potH_pin hx, h3]; ring

/-! ## The chart -/

theorem from_eq (x : ℝ) (z : ℂ) : fromContact x z = ((0 : ℂ) * z + x) / (-1 * z + 1) := by
  unfold fromContact; congr 1 <;> ring

theorem one_sub_ne {z : ℂ} (hz : z ∈ points hWin) : 1 - z ≠ 0 := fun h => by
  have h1 : 0 < z.im := hz
  have h2 := congrArg Complex.im h
  simp at h2; exact h1.ne' h2

theorem conf_from (hx : 0 < x) : Conf (fromContact x) hWin hWin := by
  have hp : ∀ z ∈ points hWin, (-1 : ℂ) * z + 1 ≠ 0 := fun z hz => by
    rw [show (-1 : ℂ) * z + 1 = 1 - z by ring]; exact one_sub_ne hz
  have hD : (0 : ℂ) * 1 - x * -1 ≠ 0 := by
    rw [show (0 : ℂ) * 1 - x * -1 = x by ring]; exact Complex.ofReal_ne_zero.2 hx.ne'
  rw [show fromContact x = fun z => ((0 : ℂ) * z + x) / (-1 * z + 1) from funext (from_eq x)]
  refine conf_of_quot (p := fun z => -1 * z + 1) hD (diff_mob hp) (fun z hz w hw => mob_quot (hp z hz) (hp w hw)) fun z hz => ?_
  have hz' : 0 < z.im := hz
  show 0 < (((0 : ℂ) * z + x) / (-1 * z + 1)).im
  rw [← from_eq]
  unfold fromContact
  rw [Complex.div_im]
  have : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.2 (one_sub_ne hz)
  have e : ((x : ℂ)).im * (1 - z).re / Complex.normSq (1 - z) - ((x : ℂ)).re * (1 - z).im / Complex.normSq (1 - z) =
      x * z.im / Complex.normSq (1 - z) := by simp; ring
  rw [e]; positivity

/-- The chart is `-1/·` after the affine map. -/
theorem from_aff (hx : 0 < x) {z : ℂ} (hz : 1 - z ≠ 0) : fromContact x z = -(aff x z)⁻¹ := by
  have h1 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have h2 : z - 1 ≠ 0 := fun h => hz (by rw [← neg_sub, h, neg_zero])
  unfold fromContact aff; field_simp; ring

theorem log_inv_sub {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≠ b) :
    Real.log ‖-a⁻¹ - -b⁻¹‖ = Real.log ‖a - b‖ - Real.log ‖a‖ - Real.log ‖b‖ := by
  have e : -a⁻¹ - -b⁻¹ = (a - b) / (a * b) := by field_simp; ring
  rw [e, norm_div, norm_mul, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 h)) (mul_ne_zero (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)),
    Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]
  ring

/-- **The kernel of the model in the chart is the kernel pinned on the semicircle about `1`.** -/
theorem ker_from (hx : 0 < x) {z w : ℂ} (hz : z ∈ points hWin) (hw : w ∈ points hWin) (h : z ≠ w) :
    pinKer kerH semi (fromContact x z) (fromContact x w) = pinKer kerH (pin x) z w := by
  have hz0 : 0 < z.im := hz
  have hw0 : 0 < w.im := hw
  have h' : z ≠ star w := fun e => by
    have := congrArg Complex.im e
    simp at this; linarith
  have h1 : aff x z ≠ aff x w := fun e => h (by rw [← inv_aff hx z, e, inv_aff hx])
  have h2 : aff x z ≠ star (aff x w) := fun e => h' (by rw [← inv_aff hx z, e, ← star_aff, inv_aff hx])
  have ne0 : ∀ {y : ℂ}, y ∈ points hWin → aff x y ≠ 0 := fun {y} hy e => one_sub_ne hy (by
    have := inv_aff hx y; rw [e] at this; rw [← this]; ring)
  have ha := ne0 hz
  have hb := ne0 hw
  rw [pinKer_semi, pinKer_pin hx h h', from_aff hx (one_sub_ne hz), from_aff hx (one_sub_ne hw)]
  have e1 : star (-(aff x w)⁻¹) = -(star (aff x w))⁻¹ := by simp
  have p1 := fun a : ℂ => Real.posLog_sub_posLog_inv (x := ‖a‖)
  have q1 := p1 (aff x z)
  have q2 := p1 (aff x w)
  unfold kerH
  rw [e1, log_inv_sub ha hb h1, log_inv_sub ha (star_ne_zero.2 hb) h2, norm_neg, norm_neg, norm_inv, norm_inv, norm_star]
  linarith

/-- Transport of a Gaussian field by a chart, on all tests. -/
theorem comp_gauss {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {U V : Window} {K K' : ℂ → ℂ → ℝ} {f : ℂ → ℂ} (hf : Conf f V U)
    (hk : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ w → K (f z) (f w) = K' z w) {h : Ω → Fld U} (hh : IsGauss U K P h) :
    IsGauss V K' P fun ω => comp V f (h ω) := by
  refine ⟨hh.prob, (measurable_comp hf).comp_aemeasurable hh.meas, fun φ => ?_⟩
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  have e (ω : Ω) : comp V f (h ω) φ = h ω ψ := by
    unfold comp
    rw [hψ.apply hf.diff hf.inj hf.maps continuousOn_const]
    simp
  have hpush := fun u : ℂ → ℝ => hψ.integral hf.diff hf.inj hf.maps u
  simp only [e]
  rw [hh.char ψ]
  congr 1
  unfold pair
  have h1 : ∀ y, ∫ y', K y y' * ψ y * ψ y' = (∫ w, K y (f w) * φ w) * ψ y := by
    intro y
    rw [hpush fun y' => K y y' * ψ y, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  simp_rw [h1]
  rw [hpush fun y => ∫ w, K y (f w) * φ w]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((countable_singleton z).measure_zero volume)] with w hw
  by_cases hzV : z ∈ points V
  · by_cases hwV : w ∈ points V
    · rw [hk z hzV w hwV fun h => hw h.symm]; ring
    · rw [test_off φ hwV]; ring
  · rw [test_off φ hzV]; ring

/-! ## The field -/

/-- The free field pinned on the semicircle about `1`. -/
def Gx (x : ℝ) : Measure HField := gaussField hWin (pinKer kerH (pin x))

/-- The function in the chart: the logarithm at the old point `∞`. -/
def gx (γ θ x : ℝ) (z : ℂ) : ℝ := (Q γ - θ) * Real.log x + (θ - 2 * Q γ) * Real.log ‖1 - z‖

theorem gx_cont : ContinuousOn (gx γ θ x) (points hWin) :=
  continuousOn_const.add (continuousOn_const.mul
    (((continuous_const.sub continuous_id).norm.continuousOn).log fun z hz => norm_ne_zero_iff.2 (one_sub_ne hz)))

theorem comp_law (hx : 0 < x) : (gaussField hWin (pinKer kerH semi)).map (comp hWin (fromContact x)) = Gx x := by
  have h := isGauss_id.2 (isGaussField_pin Flat.half semi_isPin)
  exact (comp_gauss (conf_from hx) (fun z hz w hw e => ker_from hx hz hw e) h).map_eq

theorem prob_Gx (hx : 0 < x) : IsProbabilityMeasure (Gx x) := (isGaussField_pin Flat.half (isPin_pin hx)).1

theorem chg_from (hx : 0 < x) (G : HField) : chg γ hWin (fromContact x) (G + regular hWin fun z => -θ * Real.log ‖z‖) =
    comp hWin (fromContact x) G + regular hWin (gx γ θ x) := by
  have hc := conf_from hx
  have hl : ContinuousOn (fun z : ℂ => -θ * Real.log ‖z‖) (points hWin) :=
    continuousOn_const.mul (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 fun h => by
      have : 0 < z.im := hz
      rw [h] at this; simp at this)
  have hl' : ContinuousOn (fun z => -θ * Real.log ‖fromContact x z‖) (points hWin) := hl.comp hc.diff.continuousOn hc.maps
  rw [S03S2.chg_add γ hc G hl, S03S2.chg_eq γ hc, add_assoc, ← S03S2.reg_add (S03S2.loc_cont (hc.corr_cont γ)) (S03S2.loc_cont hl')]
  congr 1
  refine S03S2.reg_congr fun z hz => ?_
  have h1 := one_sub_ne hz
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx.ne'
  have hd : deriv (fromContact x) z = x / (1 - z) ^ 2 := by
    have h2 : HasDerivAt (fun z : ℂ => 1 - z) (-1) z := by simpa using (hasDerivAt_id z).const_sub 1
    have h3 := (h2.fun_inv h1).const_mul (x : ℂ)
    have e : fromContact x = fun z : ℂ => (x : ℂ) * (1 - z)⁻¹ := funext fun z => div_eq_mul_inv _ _
    rw [e, h3.deriv]; field_simp
  have hn := norm_ne_zero_iff.2 h1
  show corr γ (fromContact x) z + -θ * Real.log ‖fromContact x z‖ = gx γ θ x z
  unfold corr gx
  rw [hd]
  unfold fromContact
  rw [norm_div, norm_div, norm_pow, norm_x hx, Real.log_div hx.ne' (pow_ne_zero 2 hn), Real.log_div hx.ne' hn, Real.log_pow]
  push_cast; ring

/-- **The law of the field in the chart of the contact.** -/
theorem fld_law (hx : 0 < x) : (modelH θ).map (chg γ hWin (fromContact x)) = (Gx x).map fun h => h + regular hWin (gx γ θ x) := by
  have hc := conf_from hx
  have m1 := S11ZG.measurable_add_fld (U := hWin) (regular hWin fun z => -θ * Real.log ‖z‖)
  have m2 := S11ZG.measurable_add_fld (U := hWin) (regular hWin (gx γ θ x))
  have m3 : Measurable (chg γ hWin (fromContact x) : HField → HField) :=
    Lib.N25_6.measurable_pullAdd_window hc.diff hc.inj hc.maps (hc.corr_cont γ)
  unfold modelH
  rw [Measure.map_map m3 m1, ← comp_law hx, Measure.map_map m2 (measurable_comp hc)]
  congr 1
  funext G
  exact chg_from hx G

end MoT.S15A52
