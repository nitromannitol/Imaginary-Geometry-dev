import IGBlueprint.Lib.N43_2FinChd
import IGBlueprint.Lib.N43_1FinLoc
import IGBlueprint.Lib.N25_6FinCollar

/-!
# Node 43.2: the field of a constant height under `z ↦ -1/z`

`map_inv`: the image of the field of a constant height, with the correction of the argument, is the field of the steps `stp k M`,
which jump at `0` by `-period k`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N43_2Fin

open IGBlueprint IGBlueprint.Lib.N4_5L
open IGBlueprint.Lib.N25_6Fin (data data_valid data_mean)

variable {k : ℝ} {b : Steps}

/-- The inversion of the half-plane. -/
def J (z : ℂ) : ℂ := -z⁻¹

theorem J_J (z : ℂ) : J (J z) = z := by unfold J; rw [inv_neg, neg_neg, inv_inv]

theorem ne_zero_of_H {z : ℂ} (hz : z ∈ H) : z ≠ 0 := fun h => by
  have h1 : 0 < z.im := hz
  rw [h] at h1; simp at h1

theorem J_maps : MapsTo J H H := fun z hz => by
  have h1 : 0 < z.im := hz
  show 0 < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  exact div_pos h1 (Complex.normSq_pos.2 (ne_zero_of_H hz))

theorem J_diff : DifferentiableOn ℂ J H := fun _ hz =>
  (differentiableAt_inv (ne_zero_of_H hz)).neg.differentiableWithinAt

theorem J_inj : Function.Injective J := fun x y h => by rw [← J_J x, h, J_J]

/-- The argument of the derivative of the inversion. -/
def JA (z : ℂ) : ℝ := -2 * z.arg

theorem JA_cont : ContinuousOn JA H := fun _ hz =>
  (continuousAt_const.mul (Complex.continuousAt_arg (N25_6Fin.slit_of_H hz))).continuousWithinAt

theorem J_arg {z : ℂ} (hz : z ∈ H) : ArgOf (JA z) (deriv J z) := by
  have h0 := ne_zero_of_H hz
  have h1 : deriv J z = (z ^ 2)⁻¹ := by
    have := (hasDerivAt_inv h0).neg.deriv
    rw [neg_neg] at this
    exact this
  rw [h1]
  refine ⟨inv_ne_zero (pow_ne_zero 2 h0), ?_⟩
  have h2 : z = ‖z‖ * Complex.exp (z.arg * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm
  have h3 : cis (JA z) = (Complex.exp (z.arg * Complex.I) ^ 2)⁻¹ := by
    unfold cis JA
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1; push_cast; ring
  rw [h3, norm_inv, norm_pow]
  conv_lhs => rw [h2]
  push_cast
  rw [mul_pow, mul_inv]

theorem conf_J : N42_1Fin.Conf J := ⟨J_diff, J_inj.injOn, J_maps⟩

theorem conf_JJ : N43_1Fin.Conf hWin hWin J J JA where
  sc1 := N43_1Fin.half_sc
  sc2 := N43_1Fin.half_sc
  fd := J_diff
  bij := ⟨J_maps, J_inj.injOn, fun z hz => ⟨J z, J_maps hz, J_J z⟩⟩
  inv := ⟨fun z _ => J_J z, fun z _ => J_J z⟩
  acont := JA_cont
  arg _ hz := J_arg hz

theorem JA_J {z : ℂ} (hz : z ∈ H) : JA (J z) = 2 * z.arg - 2 * π := by
  have h1 : 0 < z.im := hz
  have h2 : (z⁻¹).im < 0 := by
    rw [Complex.inv_im, neg_div]
    exact neg_neg_of_pos (div_pos h1 (Complex.normSq_pos.2 (ne_zero_of_H hz)))
  have h3 : z.arg ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.1 h).2
    linarith
  unfold JA J
  rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h2, Complex.arg_inv, ite_eq_right h3]
  ring

/-- The steps with a jump by `-period k` at `0`. -/
def stp (k M : ℝ) : Steps := (data k).withHeight M

theorem stp_valid (k M : ℝ) : (stp k M).valid := fun y hy => (data_valid k y hy).mono fun z hz => by
  show (data k).value z + M = (data k).value y + M
  rw [hz]

theorem stp_mean (hk : 0 < k) (M : ℝ) : EqOn (((stp k M).word k 0 0).mean k) (fun w => period k / π * w.arg + M) H := by
  have h1 := N25_6Fin.mean_spec (data_valid k)
  obtain ⟨C, hC⟩ := h1.2.1
  have h2 : InteractingSLE.IsBoundedHarmonicExtension (stp k M).value ((stp k M).changes : Set ℝ) fun z => (data k).mean z + M :=
    ⟨fun z hz => (h1.1 z hz).add (InnerProductSpace.harmonicAt_const _), ⟨C + |M|, fun z hz =>
      (abs_add_le _ _).trans (by linarith [hC z hz])⟩, fun x hx => (h1.2.2 x hx).add_const _⟩
  have h3 := N42_1Fin.mean_eq (k := k) (w := (stp k M).word k 0 0) (stp k M).changes.finite_toSet h2 fun x hx hx' => by
    have h0 : x ≠ 0 := fun h => hx' ((N7_1H.mem_marks _ x).2 (Or.inl h))
    rw [N5_2Fin.heights_value hk (stp_valid k M) 0 0 h0 (by rw [add_zero]; exact hx), zero_mul, add_zero, add_zero]
  intro w hw
  rw [h3 hw]
  show (data k).mean w + M = _
  rw [data_mean k hw]

/-- The mean of a constant height. -/
theorem level_mean (hk : 0 < k) (hb : b.valid) {m : ℝ} (hm : ∀ x ∉ b.changes, b.value x = m) : EqOn b.mean (fun _ => m) H := by
  have h2 : InteractingSLE.IsBoundedHarmonicExtension (fun _ => m) (b.changes : Set ℝ) fun _ => m :=
    ⟨fun z _ => InnerProductSpace.harmonicAt_const _, ⟨|m|, fun _ _ => le_rfl⟩, fun _ _ => tendsto_const_nhds⟩
  have h3 := N42_1Fin.mean_eq (k := k) (w := b.word k 0 0) b.changes.finite_toSet h2 fun x hx hx' => by
    have h0 : x ≠ 0 := fun h => hx' ((N7_1H.mem_marks _ x).2 (Or.inl h))
    rw [N5_2Fin.heights_value hk hb 0 0 h0 (by rw [add_zero]; exact hx), zero_mul, add_zero, add_zero]
    exact hm x hx
  exact fun w hw => (N42_1Fin.mean_word hk hb hw).symm.trans (h3 hw)

/-- The image field, with a height `c`. -/
def inv (k c : ℝ) : HField → HField := pullAdd hWin J fun v => chi k * JA (J v) + c

theorem inv_cont (k c : ℝ) : ContinuousOn (fun v => chi k * JA (J v) + c) H :=
  (continuousOn_const.mul (JA_cont.comp J_diff.continuousOn J_maps)).add continuousOn_const

theorem measurable_inv (k c : ℝ) : Measurable (inv k c) := conf_J.meas_pull (inv_cont k c)

/-- **The law of the image field.** -/
theorem map_inv (hk : 0 < k) (hb : b.valid) {m : ℝ} (hm : ∀ x ∉ b.changes, b.value x = m) (c : ℝ) :
    b.law.map (inv k c) = (stp k (m + c - period k)).law := by
  have : IsProbabilityMeasure b.law := by rw [N40_1Fin.law_eq hk hb]; exact N7_1F.isProb_word _ _
  rw [N40_1Fin.law_eq hk (stp_valid k _)]
  have h0 : b.law.map (id : HField → HField) = (b.word k 0 0).field k := by
    rw [Measure.map_id, N40_1Fin.law_eq hk hb]
  refine N42_1Fin.map_eq_field (measurable_inv k c) fun φ => ?_
  have hpp : ∀ h : HField, inv k c h φ = h (conf_J.push φ) + ∫ z, (chi k * JA (J z) + c) * φ z := fun h =>
    conf_J.pull (inv_cont k c) h φ
  have h1 : ∀ h : HField, cis (inv k c h φ) = cis (∫ z, (chi k * JA (J z) + c) * φ z) * cis (h (conf_J.push φ)) := fun h => by
    rw [hpp, ← N42_1Fin.cis_add, add_comm]
  have h3 := N42_1Fin.char_of_map measurable_id h0 (conf_J.push φ)
  simp only [id] at h3
  simp only [h1]
  have h4 := conf_J.push_cov QuantumZipper.isOpen_H subset_rfl φ φ
  rw [show J '' QuantumZipper.H = IGBlueprint.H from conf_JJ.bij.image_eq] at h4
  rw [integral_const_mul, h3, N42_1Fin.charGaussian_eq, N42_1Fin.charGaussian_eq, ← mul_assoc, ← N42_1Fin.cis_add, conf_J.push_int, h4]
  congr 2
  have hi : ∀ {f : ℂ → ℝ}, ContinuousOn f H → Integrable fun z => f z * φ z := fun hf =>
    N4_6FieldCompose.integrable_mul_test (U := hWin) hf φ
  have hw0 : ContinuousOn ((b.word k 0 0).mean k) H := fun z hz =>
    ((N37_3.mean_spec k (b.word k 0 0)).1 z hz).1.continuousAt.continuousWithinAt
  have hw : ContinuousOn (fun z => ((b.word k 0 0).mean k) (J z)) H := hw0.comp J_diff.continuousOn J_maps
  rw [← integral_add (hi (inv_cont k c)) (hi hw)]
  simp only [← add_mul]
  refine N37_3K0.integral_eq_of_eqOn (fun z hz => ?_) φ
  show chi k * JA (J z) + c + ((b.word k 0 0).mean k) (J z) = _
  rw [stp_mean hk _ hz, N42_1Fin.mean_word hk hb (J_maps hz), level_mean hk hb hm (J_maps hz), JA_J hz]
  show _ = period k / π * z.arg + (m + c - period k)
  unfold period
  field_simp
  ring

end IGBlueprint.Lib.N43_2Fin
