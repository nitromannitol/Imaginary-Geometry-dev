import IGBlueprint.Lib.N76_1ScalarReadings
import MoT.S13C0D
import MoT.Sk08Def

/-!
# Section 8, join, part e: 8h from its three pieces; translations of the strip
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk08

open Anc6 Anc8

/-! ## Translations of the strip -/

theorem mem_strip {z : ℂ} : z ∈ points quantumStrip ↔ 0 < z.im ∧ z.im < π := by
  have h : IsOpen stripArea := (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)
  have : points quantumStrip = stripArea := h.interior_eq
  rw [this]; rfl

theorem add_mem_strip {z : ℂ} (hz : z ∈ points quantumStrip) (c : ℝ) : z + c ∈ points quantumStrip := by
  rw [mem_strip] at hz ⊢; simpa using hz

theorem conf_add (c : ℝ) : Conf (fun z : ℂ => z + c) quantumStrip quantumStrip where
  diff := (differentiable_id.add_const _).differentiableOn
  inj := (add_left_injective (c : ℂ)).injOn
  maps _ hz := add_mem_strip hz c

theorem slide_eq_chg (γ c : ℝ) (H : Fld quantumStrip) : slide c H = chg γ quantumStrip (fun z => z + c) H := by
  refine Lib.N21_2Fin.pullAdd_congr_window H (fun _ _ => rfl) fun z _ => ?_
  simp [corr]

theorem slide_slide (c d : ℝ) (H : Fld quantumStrip) : slide c (slide d H) = slide (c + d) H := by
  rw [slide_eq_chg 1, slide_eq_chg 1, slide_eq_chg 1, chg_comp 1 (conf_add d) (conf_add c)]
  congr 1; funext z; simp [add_assoc]

theorem slide_zero (H : Fld quantumStrip) : slide 0 H = H := by
  rw [slide_eq_chg 1]
  conv_rhs => rw [← chg_id 1 H]
  congr 1; funext z; simp

theorem chg_slide (γ c : ℝ) {U : Window} {F : ℂ → ℂ} (hF : Conf F quantumStrip U) (h : Fld U) :
    slide c (chg γ quantumStrip F h) = chg γ quantumStrip (fun z => F (z + c)) h := by
  rw [slide_eq_chg γ, chg_comp γ hF (conf_add c)]; rfl

theorem conf_log : Conf Complex.log hWin quantumStrip where
  diff z hz := (Complex.differentiableAt_log (Or.inr (ne_of_gt hz))).differentiableWithinAt
  inj z hz w hw e := by
    have h0 : ∀ z ∈ points hWin, z ≠ 0 := fun z hz h => by
      have : 0 < z.im := hz
      simp [h] at this
    rw [← Complex.exp_log (h0 z hz), ← Complex.exp_log (h0 w hw), e]
  maps z hz := by
    have hz' : 0 < z.im := hz
    rw [mem_strip, Complex.log_im]
    exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hz'.le) fun h => hz'.ne' ((Complex.arg_eq_zero_iff.1 h.symm).2),
      lt_of_le_of_ne (Complex.arg_le_pi z) fun h => hz'.ne' ((Complex.arg_eq_pi_iff.1 h).2)⟩

/-- A translation of the strip does not change the surface. -/
theorem bead_slide (γ c : ℝ) (H : Fld quantumStrip) : Bead.of γ (ofStrip γ (slide c H)) = Bead.of γ (ofStrip γ H) := by
  refine ((DBead.mk_eq_iff γ _ _).2 ⟨Real.exp c, Real.exp_pos c, Prod.ext ?_ (funext fun i => i.elim0)⟩).symm
  show chg γ hWin Complex.log (slide c H) = chg γ hWin (mulChart (Real.exp c : ℝ)) (chg γ hWin Complex.log H)
  rw [slide_eq_chg γ, chg_comp γ (conf_add c) conf_log, chg_comp γ conf_log (conf_mul_half (Real.exp_pos c))]
  refine S13C0.chg_congr H fun z hz => ?_
  have h0 : z ≠ 0 := fun h => by
    have : 0 < z.im := hz
    simp [h] at this
  show Complex.log z + c = Complex.log ((Real.exp c : ℝ) * z)
  rw [Complex.log_ofReal_mul (Real.exp_pos c) h0, Real.log_exp, add_comm]

/-! ## 8h -/

variable {D : Anc6.Frame} {Ω : Type} [mΩ : MeasurableSpace Ω] {R : Run D Ω}

/-- The field in the frame at time zero is observed at the initial zero. -/
theorem meas_field_zero {𝒪 : Filtration ℝ≥0 mΩ} (h𝒪 : ∀ t, 𝒪 t = R.obs t)
    (hs : IsStoppingTime 𝒪 fun ω => (R.stop 0 ω : WithTop ℝ≥0)) : Measurable[hs.measurableSpace] (R.field 0) := by
  intro B hB
  have h0 : MeasurableSet[𝒪 0] (R.field 0 ⁻¹' B) := by
    rw [h𝒪 0]; exact (le_sup_right.trans le_sup_left : MeasurableSpace.comap (R.field 0) inferInstance ≤ R.obs 0) _ ⟨B, hB, rfl⟩
  exact ⟨(le_iSup (fun t => (𝒪 t : MeasurableSpace Ω)) 0) _ h0, fun t => (𝒪.mono (zero_le : 0 ≤ t) _ h0).inter (hs t)⟩

end MoT.Sk08
