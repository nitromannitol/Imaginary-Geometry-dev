import MoT.S03F3G
import MoT.S03F1D

/-!
# F3, part M: symmetries of the lateral fields
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S03F3
open S03F1

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

theorem push_eval {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (φ : Test V) :
    ∃ ψ : Test U, Lib.N21_2Fin.IsPush f V φ ψ ∧ ∀ h : Fld U, comp V f h φ = h ψ := by
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  refine ⟨ψ, hψ, fun h => ?_⟩
  unfold comp
  rw [hψ.apply hf.diff hf.inj hf.maps continuousOn_const]
  simp

/-- Pairings under a change of variables. -/
theorem pair_change {K K' : ℂ → ℂ → ℝ} {f : ℂ → ℂ} {φ ψ : ℂ → ℝ}
    (hpush : ∀ u : ℂ → ℝ, ∫ y, u y * ψ y = ∫ z, u (f z) * φ z)
    (hk : ∀ z w, φ z ≠ 0 → φ w ≠ 0 → z ≠ 0 → w ≠ 0 → z ≠ w → K (f z) (f w) = K' z w) :
    pair K ψ ψ = pair K' φ φ := by
  unfold pair
  have h1 : ∀ y, ∫ y', K y y' * ψ y * ψ y' = (∫ w, K y (f w) * φ w) * ψ y := by
    intro y
    rw [hpush fun y' => K y y' * ψ y, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  simp_rw [h1]
  rw [hpush fun y => ∫ w, K y (f w) * φ w]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
  rw [← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : ℂ), Measure.ae_ne volume z] with w hw hwz
  by_cases h1 : φ z = 0
  · rw [h1]; ring
  by_cases h2 : φ w = 0
  · rw [h2]; ring
  rw [hk z w h1 h2 hz hw hwz.symm]; ring

theorem comp_gauss {U V : Window} {K K' : ℂ → ℂ → ℝ} {f : ℂ → ℂ} (hf : Conf f V U)
    (hk : ∀ z ∈ points V, ∀ w ∈ points V, z ≠ 0 → w ≠ 0 → z ≠ w → K (f z) (f w) = K' z w)
    {h : Ω → Fld U} (hh : IsGauss U K P h) : IsGauss V K' P fun ω => comp V f (h ω) := by
  refine ⟨hh.prob, (measurable_comp hf).comp_aemeasurable hh.meas, fun φ => ?_⟩
  obtain ⟨ψ, hψ, he⟩ := push_eval hf φ
  simp only [he]
  rw [hh.char ψ, pair_change (f := f) (fun u => hψ.integral hf.diff hf.inj hf.maps u)
    fun z w h1 h2 h3 h4 h5 => hk z (by_contra fun h => h1 (test_off φ h)) w (by_contra fun h => h2 (test_off φ h)) h3 h4 h5]

/-- The Gaussian field itself. -/
theorem gauss_self {U : Window} {K : ℂ → ℂ → ℝ} (h : ∃ P, IsGaussField U K P) :
    IsGauss U K (gaussField U K) id := by
  refine isGauss_id.2 ?_
  unfold gaussField
  rw [dite_eq_left h]
  exact h.choose_spec

theorem lawOn_of_gauss {U V : Window} {K K' : ℂ → ℂ → ℝ} {F : Fld U → Fld V}
    (h : IsGauss V K' (gaussField U K) F) : HasLawOn (gaussField U K) F (gaussField V K') :=
  ⟨h.meas, h.map_eq⟩

/-! ## The kernels -/

theorem latC_smul {a : ℂ} (ha : a ≠ 0) {z w : ℂ} (hz : z ≠ 0) (hzw : z ≠ w) : latC (a * z) (a * w) = latC z w := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hm : 0 < max ‖z‖ ‖w‖ := lt_max_of_lt_left (norm_pos_iff.2 hz)
  unfold latC
  rw [← mul_sub, norm_mul, norm_mul, norm_mul, ← mul_max_of_nonneg _ _ ha'.le,
    Real.log_mul ha'.ne' (norm_ne_zero_iff.2 (sub_ne_zero.2 hzw)), Real.log_mul ha'.ne' hm.ne']
  ring

theorem latC_inv {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (hzw : z ≠ w) : latC z⁻¹ w⁻¹ = latC z w := by
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hm : 0 < max ‖z‖ ‖w‖ := lt_max_of_lt_left hz'
  have e1 : z⁻¹ - w⁻¹ = (w - z) / (z * w) := by field_simp
  have e2 : max ‖z⁻¹‖ ‖w⁻¹‖ = max ‖z‖ ‖w‖ / (‖z‖ * ‖w‖) := by
    rw [norm_inv, norm_inv, ← max_div_div_right (by positivity), max_comm]
    congr 1 <;> field_simp
  unfold latC
  rw [e1, e2, norm_div, norm_mul, norm_sub_rev w z,
    Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hzw)) (by positivity), Real.log_div hm.ne' (by positivity)]
  ring

theorem latC_star (z w : ℂ) : latC (star z) (star w) = latC z w := by
  unfold latC; rw [norm_star_sub, norm_star, norm_star]

theorem latC_neg (z w : ℂ) : latC (-z) (-w) = latC z w := by
  unfold latC; rw [norm_neg, norm_neg, neg_sub_neg, norm_sub_rev]

theorem latH_split (z w : ℂ) : latH z w = latC z w + latC z (star w) := latH_eq_latC

theorem half_ne {z w : ℂ} (hz : z ∈ points hWin) (hw : w ∈ points hWin) : z ≠ 0 ∧ z ≠ star w := by
  have hz' : 0 < z.im := hz
  have hw' : 0 < w.im := hw
  refine ⟨fun h => by simp [h] at hz', fun h => ?_⟩
  have : z.im = -w.im := by rw [h]; simp
  linarith

/-! ## Half-plane -/

theorem conf_smul {a : ℝ} (ha : 0 < a) : Conf (fun z => (a : ℂ) * z) hWin hWin := by
  refine ⟨(differentiable_id.const_mul _).differentiableOn, fun z _ w _ h => ?_, fun z hz => ?_⟩
  · exact mul_left_cancel₀ (by exact_mod_cast ha.ne') h
  · have hz' : 0 < z.im := hz
    show 0 < ((a : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; positivity

theorem conf_inv : Conf (fun z => -1 / z) hWin hWin := by
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun z hz => ?_⟩
  · exact (differentiableAt_const _ |>.div differentiableAt_id (half_ne hz hz).1).differentiableWithinAt
  · have hz0 := (half_ne hz hz).1
    have hw0 := (half_ne hw hw).1
    have h : -1 / z = -1 / w := h
    field_simp at h
    linear_combination h
  · have hz' : 0 < z.im := hz
    show 0 < (-1 / z).im
    have h0 : 0 < Complex.normSq z := Complex.normSq_pos.2 (half_ne hz hz).1
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]
    rw [neg_div, neg_neg]; positivity

theorem flip_eval (h : HField) (φ : HTest) :
    ∃ ψ : HTest, (∀ z, ψ z = φ (-star z)) ∧ flipFld h φ = h ψ := by
  let E : Window := ⟨{w | 0 < w.re}, isOpen_lt continuous_const Complex.continuous_re⟩
  have c1 : Conf (fun w => Complex.I * w) E hWin := by
    refine ⟨(differentiable_id.const_mul _).differentiableOn, fun z _ w _ h => mul_left_cancel₀ Complex.I_ne_zero h, fun z hz => ?_⟩
    have hz' : 0 < z.re := hz
    show 0 < (Complex.I * z).im
    simpa using hz'
  have c2 : Conf (fun z => -Complex.I * z) hWin E := by
    refine ⟨(differentiable_id.const_mul _).differentiableOn, fun z _ w _ h =>
      mul_left_cancel₀ (neg_ne_zero.2 Complex.I_ne_zero) h, fun z hz => ?_⟩
    have hz' : 0 < z.im := hz
    show 0 < (-Complex.I * z).re
    simpa using hz'
  have hE : MapsTo star (points E) (points E) := fun z hz => by
    have hz' : 0 < z.re := hz
    show 0 < (star z).re
    simpa using hz'
  have d1 : ∀ w : ℂ, deriv (fun w => Complex.I * w) w = Complex.I := fun w => by
    rw [deriv_const_mul _ differentiableAt_id]; simp
  have d2 : ∀ w : ℂ, deriv (fun w => -Complex.I * w) w = -Complex.I := fun w => by
    rw [deriv_const_mul _ differentiableAt_id]; simp
  have key : ∀ φ : HTest, ∃ ψ : HTest, (∀ z, ψ z = φ (-star z)) ∧
      ∀ h : HField, comp hWin (fun z => -Complex.I * z) (conjFld E (comp E (fun w => Complex.I * w) h)) φ = h ψ := by
    intro φ
    obtain ⟨ψ1, h1, e1⟩ := push_eval c2 φ
    have v1 : ∀ w ∈ points E, ψ1 w = φ (Complex.I * w) := fun w hw => by
      have h2 := h1.val (Complex.I * w) (c1.maps hw)
      rw [d2, norm_neg, Complex.norm_I, one_pow, mul_one] at h2
      rw [← h2]; congr 1
      rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    obtain ⟨ψ2, h2, e2⟩ := push_eval c1 (asTest E fun z => ψ1 (star z))
    refine ⟨ψ2, fun z => ?_, fun h => by rw [e1, conjFld_eval hE le_rfl, e2]⟩
    by_cases hz : z ∈ points hWin
    · have h3 := h2.val (-Complex.I * z) (c2.maps hz)
      rw [d1, Complex.norm_I, one_pow, mul_one, exists_flip hE le_rfl, v1 _ (hE (c2.maps hz))] at h3
      have e3 : Complex.I * (-Complex.I * z) = z := by
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      have e4 : Complex.I * star (-Complex.I * z) = -star z := by
        rw [star_mul', star_neg, Complex.star_def, Complex.conj_I, neg_neg, ← mul_assoc, Complex.I_mul_I]
        ring
      rw [e3, e4] at h3
      exact h3
    · rw [test_off ψ2 hz, test_off φ]
      intro h
      have h' : 0 < (-star z).im := h
      exact hz (by show 0 < z.im; simpa using h')
  have as : ∀ φ : HTest, ∀ ψ : HTest, (∀ z, ψ z = φ (-star z)) → asTest hWin (fun z => φ (-star z)) = ψ := by
    intro φ ψ hψ
    ext z
    rw [hψ z]
    exact Classical.epsilon_spec (p := fun χ : HTest => ∀ z, χ z = φ (-star z)) ⟨ψ, hψ⟩ z
  obtain ⟨ψ, h1, -⟩ := key φ
  refine ⟨ψ, h1, ?_⟩
  have hex : ∃ k : HField, ∀ φ : HTest, k φ = h (asTest hWin fun z => φ (-star z)) := by
    refine ⟨comp hWin (fun z => -Complex.I * z) (conjFld E (comp E (fun w => Complex.I * w) h)), fun φ => ?_⟩
    obtain ⟨ψ, h1, h2⟩ := key φ
    rw [h2, as φ ψ h1]
  rw [← as φ ψ h1]
  exact Classical.epsilon_spec hex φ

theorem integral_flip (u : ℂ → ℝ) : ∫ z, u (-star z) = ∫ z, u z := by
  rw [integral_star fun z => u (-z)]; exact integral_neg_eq_self u volume

theorem gauss_flip : IsGauss hWin latH (gaussField hWin latH) flipFld := by
  have hg := gauss_self latH_exists
  refine ⟨hg.prob, ?_, fun φ => ?_⟩
  · refine (Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_).aemeasurable
    obtain ⟨ψ, hψ, -⟩ := flip_eval 0 φ
    have e : (fun h => flipFld h φ) = fun h : HField => h ψ := by
      funext h
      obtain ⟨ψ', hψ', he⟩ := flip_eval h φ
      rw [he]; congr 1; ext z; rw [hψ, hψ']
    rw [e]; exact measurable_eval ψ
  · obtain ⟨ψ, hψ, -⟩ := flip_eval 0 φ
    have e : ∀ h, flipFld h φ = h ψ := by
      intro h
      obtain ⟨ψ', hψ', he⟩ := flip_eval h φ
      rw [he]; congr 1; ext z; rw [hψ, hψ']
    simp only [e]
    refine (hg.char ψ).trans ?_
    rw [pair_change (K' := latH) (f := fun z => -star z) (φ := φ) fun u => ?_]
    · intro z w _ _ _ _ _
      rw [latH_split, latH_split, latC_neg, latC_star, star_neg, latC_neg, latC_star]
    · rw [← integral_flip]
      simp only [hψ, star_neg, star_star, neg_neg]

theorem symm_half_aux :
    (∀ a : ℝ, 0 < a → HasLawOn (gaussField hWin latH) (comp hWin fun z => (a : ℂ) * z)
      (gaussField hWin latH)) ∧
    HasLawOn (gaussField hWin latH) flipFld (gaussField hWin latH) ∧
    HasLawOn (gaussField hWin latH) (comp hWin fun z => -1 / z) (gaussField hWin latH) := by
  have hg := gauss_self latH_exists
  refine ⟨fun a ha => lawOn_of_gauss (comp_gauss (conf_smul ha) ?_ hg), lawOn_of_gauss gauss_flip,
    lawOn_of_gauss (comp_gauss conf_inv ?_ hg)⟩
  · intro z hz w hw hz0 _ hzw
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have e : star ((a : ℂ) * w) = (a : ℂ) * star w := by simp
    rw [latH_split, latH_split, e, latC_smul ha' hz0 hzw, latC_smul ha' hz0 (half_ne hz hw).2]
  · intro z hz w hw hz0 hw0 hzw
    have e : ∀ z : ℂ, -1 / z = -z⁻¹ := fun z => by rw [neg_div, one_div]
    rw [latH_split, latH_split, e, e, star_neg, star_inv₀, latC_neg, latC_neg, latC_inv hz0 hw0 hzw,
      latC_inv hz0 (star_ne_zero.2 hw0) (half_ne hz hw).2]

/-! ## Plane -/

theorem mem_deleted (z : ℂ) : z ∈ points deletedPlane ↔ z ≠ 0 := by
  show z ∈ interior ({0}ᶜ : Set ℂ) ↔ _
  rw [isOpen_compl_singleton.interior_eq]; rfl

theorem symm_plane_aux :
    (∀ a : ℂ, a ≠ 0 → HasLawOn (gaussField ⊤ latC) (comp ⊤ fun z => a * z) (gaussField ⊤ latC)) ∧
    HasLawOn (gaussField ⊤ latC) (conjFld ⊤) (gaussField ⊤ latC) ∧
    HasLawOn (gaussField ⊤ latC) (fun Y => comp deletedPlane (fun z => 1 / z) (restrictField deletedPlane Y))
      ((gaussField ⊤ latC).map (restrictField deletedPlane)) := by
  have hg := gauss_self latC_exists
  refine ⟨fun a ha => lawOn_of_gauss (comp_gauss ?_ ?_ hg), lawOn_of_gauss ⟨hg.prob, ?_, fun φ => ?_⟩, ?_⟩
  · exact ⟨(differentiable_id.const_mul _).differentiableOn, fun z _ w _ h => mul_left_cancel₀ ha h, fun _ _ => trivial⟩
  · intro z _ w _ hz0 _ hzw
    exact latC_smul ha hz0 hzw
  · have hU : MapsTo star (points ⊤) (points ⊤) := fun _ _ => trivial
    refine (Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_).aemeasurable
    simp only [conjFld_eval hU le_rfl]
    exact measurable_eval _
  · have hU : MapsTo star (points ⊤) (points ⊤) := fun _ _ => trivial
    simp only [conjFld_eval hU le_rfl]
    refine (hg.char _).trans ?_
    rw [pair_change (K' := latC) (f := star) (φ := φ) fun u => ?_]
    · exact fun z w _ _ _ _ _ => latC_star z w
    · rw [← integral_star]
      simp only [exists_flip hU le_rfl, star_star]
  · have hr : IsGauss deletedPlane latC (gaussField ⊤ latC) (restrictField deletedPlane) :=
      hg.restrict (V := deletedPlane) le_top
    have hc : Conf (fun z => 1 / z) deletedPlane deletedPlane := by
      refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun z hz => ?_⟩
      · exact (differentiableAt_const _ |>.div differentiableAt_id ((mem_deleted z).1 hz)).differentiableWithinAt
      · have h : 1 / z = 1 / w := h
        rw [one_div, one_div] at h; exact inv_injective h
      · exact (mem_deleted _).2 (one_div_ne_zero ((mem_deleted z).1 hz))
    have h1 := comp_gauss (K' := latC) hc (fun z _ w _ hz0 hw0 hzw => by
      rw [one_div, one_div]; exact latC_inv hz0 hw0 hzw) hr
    exact ⟨h1.meas, h1.map_eq.trans hr.map_eq.symm⟩

end MoT.S03F3
