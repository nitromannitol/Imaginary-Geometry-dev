import MoT.S04C1A
import MoT.SrfGroup
import MoT.S03F3

/-!
# 4.C1a: the symmetries of the bead and of the sphere (text 06-levels 357 to 366)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04C1

open MoT.S06O2 MoT.SRO3

variable {γ : ℝ}

theorem beadMeasure_eq (γ c : ℝ) : beadMeasure γ c = beadLaw γ 2 c (gaussField hWin latH) := rfl

theorem sphereField_eq (γ W : ℝ) : sphereField γ W = beadLaw γ 1 (coneDrift γ W) (gaussField ⊤ latC) := rfl

theorem corr_neg_inv {z : ℂ} (hz : z ≠ 0) : corr γ (fun z => -1 / z) z = Q γ * (-2 * Real.log ‖z‖) := by
  have : HasDerivAt (fun z : ℂ => -1 / z) ((z ^ 2)⁻¹) z := by
    have h := (hasDerivAt_inv hz).neg
    rw [neg_neg] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun w => by simp [neg_div])
  unfold corr
  rw [this.deriv, norm_inv, norm_pow, Real.log_inv, Real.log_pow]
  push_cast; ring

theorem corr_inv {z : ℂ} (hz : z ≠ 0) : corr γ (fun z => 1 / z) z = Q γ * (-2 * Real.log ‖z‖) := by
  have : HasDerivAt (fun z : ℂ => 1 / z) (-(z ^ 2)⁻¹) z :=
    (hasDerivAt_inv hz).congr_of_eventuallyEq (Eventually.of_forall fun w => by simp)
  unfold corr
  rw [this.deriv, norm_neg, norm_inv, norm_pow, Real.log_inv, Real.log_pow]
  push_cast; ring

/-- Reversal of a bead by a chart `f` with `|f z| = 1/|z|`. -/
theorem reverse {U V : Window} {v : ℝ} (hv : 0 ≤ v) (c : ℝ) {f : ℂ → ℂ} (hf : Conf f V U) (h1 : ∀ z, ‖f z‖ = ‖z‖⁻¹)
    (h2 : ∀ z, z ≠ 0 → corr γ f z = Q γ * (-2 * Real.log ‖z‖)) (b : TwoSided) (hb : GoodTwo b) (Y : Fld U) (m : ℝ) :
    chg γ V f (beadOf γ c v ((b, Y), m)) = beadOf γ c v ((swap b, S03F1.comp V f Y), m) := by
  refine chg_rad hf (good_max hv c m hb) (good_max hv c m (good_swap hb)) (fun z _ hz => ?_) Y
  rw [h2 z hz, rad, rad, h1, Real.log_inv]
  show m + hat v c b _ - _ + _ = m + hat v c (swap b) _ - _
  rw [hat_swap hv c hb]; ring

theorem measurable_flip : Measurable Anc.flipFld := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := S03F3.flip_eval 0 φ
  have e : (fun h => Anc.flipFld h φ) = fun h : HField => h ψ := by
    funext h
    obtain ⟨ψ', hψ', he⟩ := S03F3.flip_eval h φ
    refine he.trans ?_
    congr 1; ext z; rw [hψ, hψ']
  rw [e]; exact S03F1.measurable_eval ψ

theorem measurable_conj : Measurable (S03F1.conjFld ⊤ : PlaneField → PlaneField) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [S03F1.conjFld_eval (fun _ _ => trivial : MapsTo star (points ⊤) (points ⊤)) le_rfl]
  exact S03F1.measurable_eval _

theorem conf_inv_plane : Conf (fun z => 1 / z) deletedPlane deletedPlane := by
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun z hz => ?_⟩
  · exact (differentiableAt_const _ |>.div differentiableAt_id ((S03F3.mem_deleted z).1 hz)).differentiableWithinAt
  · have h : 1 / z = 1 / w := h
    rw [one_div, one_div] at h; exact inv_injective h
  · exact (S03F3.mem_deleted _).2 (one_div_ne_zero ((S03F3.mem_deleted z).1 hz))

/-- The bead. -/
theorem symm_bead (γ c : ℝ) :
    HasLawOn (beadMeasure γ c) (chg γ hWin fun z => -1 / z) (beadMeasure γ c) ∧
    HasLawOn (beadMeasure γ c) Anc.flipFld (beadMeasure γ c) ∧
    ∀ b : ℝ, (beadMeasure γ c).map (fun h => shift h b) = ENNReal.ofReal (Real.exp (c * b)) • beadMeasure γ c := by
  have m1 : Measurable (chg γ hWin fun z => -1 / z : HField → HField) := measurable_chg γ S03F3.conf_inv
  refine ⟨⟨m1.aemeasurable, ?_⟩, ⟨measurable_flip.aemeasurable, ?_⟩, fun b => ?_⟩
  · rw [beadMeasure_eq, law_bead zero_le_two m1 (S03F1.measurable_comp S03F3.conf_inv) swap_law
      (reverse zero_le_two c S03F3.conf_inv (fun z => by rw [norm_div, norm_neg, norm_one, one_div]) fun z hz => corr_neg_inv hz),
      S03F3.symm_half.2.2.2]
  · rw [beadMeasure_eq, law_bead zero_le_two measurable_flip measurable_flip (MeasurePreserving.id _)
      (fun b hb Y m => flip_rad (good_max zero_le_two c m hb) Y)]
    exact congrArg _ S03F3.symm_half.2.1.2
  · rw [beadMeasure_eq, law_shift zero_le_two]
    congr 3; ring

/-- The sphere. -/
theorem symm_sphere (hγ : γ ∈ Ioo 0 2) (W : ℝ) :
    HasLawOn (sphereField γ W) (fun h => chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h))
      ((sphereField γ W).map (restrictField deletedPlane)) ∧
    HasLawOn (sphereField γ W) (S03F1.conjFld ⊤) (sphereField γ W) ∧
    (∀ a : ℂ, ‖a‖ = 1 → HasLawOn (sphereField γ W) (chg γ ⊤ (mulChart a)) (sphereField γ W)) ∧
    ∀ b : ℝ, (sphereField γ W).map (fun h => shift h b) = ENNReal.ofReal (Real.exp (W / γ * b)) • sphereField γ W := by
  have hv : (0 : ℝ) ≤ 1 := zero_le_one
  have hle : deletedPlane ≤ (⊤ : Window) := le_top
  have mr : Measurable (restrictField deletedPlane : PlaneField → Fld deletedPlane) := Lib.N2_3R.measurable_restrictField hle
  have m1 : Measurable (fun h : PlaneField => chg γ deletedPlane (fun z => 1 / z) (restrictField deletedPlane h)) :=
    (measurable_chg γ conf_inv_plane).comp mr
  refine ⟨⟨m1.aemeasurable, ?_⟩, ⟨measurable_conj.aemeasurable, ?_⟩, fun a ha => ?_, fun b => ?_⟩
  · rw [sphereField_eq, law_bead (T₀ := fun Y : PlaneField => S03F1.comp deletedPlane (fun z => 1 / z) (restrictField deletedPlane Y)) hv m1 ((S03F1.measurable_comp conf_inv_plane).comp mr) swap_law ?_,
      law_bead hv mr mr (MeasurePreserving.id _) fun b hb Y m => rest_rad hle (good_max hv _ m hb) Y]
    · exact congrArg _ S03F3.symm_plane.2.2.2
    · intro b hb Y m
      show chg γ deletedPlane _ (restrictField deletedPlane (radField γ _ Y)) = _
      rw [rest_rad hle (good_max hv _ m hb)]
      exact reverse hv _ conf_inv_plane (fun z => by rw [norm_div, norm_one, one_div]) (fun z hz => corr_inv hz) b hb _ m
  · rw [sphereField_eq, law_bead hv measurable_conj measurable_conj (MeasurePreserving.id _)
      (fun b hb Y m => conj_rad (good_max hv _ m hb) Y)]
    exact congrArg _ S03F3.symm_plane.2.1.2
  · have ha0 : a ≠ 0 := fun h => by simp [h] at ha
    have m2 : Measurable (chg γ ⊤ (mulChart a) : PlaneField → PlaneField) := measurable_chg γ (conf_mul_plane ha0)
    refine ⟨m2.aemeasurable, ?_⟩
    rw [sphereField_eq, law_bead hv m2 (S03F1.measurable_comp (conf_mul_plane ha0)) (MeasurePreserving.id _) fun b hb Y m => ?_]
    · exact congrArg _ (S03F3.symm_plane.1 a ha0).2
    · refine chg_rad (conf_mul_plane ha0) (good_max hv _ m hb) (good_max hv _ m hb) (fun z _ _ => ?_) Y
      have h1 : ‖mulChart a z‖ = ‖z‖ := by show ‖a * z‖ = _; rw [norm_mul, ha, one_mul]
      have h2 : corr γ (mulChart a) z = 0 := by
        have : deriv (mulChart a) z = a := by show deriv (fun z : ℂ => a * z) z = _; simp
        unfold corr; rw [this, ha, Real.log_one, mul_zero]
      rw [h2, rad, rad, h1, add_zero]
  · rw [sphereField_eq, law_shift hv]
    have := hγ.1.ne'
    congr 3; unfold coneDrift; field_simp

end MoT.S04C1
