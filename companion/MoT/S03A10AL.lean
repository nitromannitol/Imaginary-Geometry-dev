import QuantumZipper.Proofs.Zipper.FieldLawler3Refl
import MoT.S03A10AJ
import MoT.S03A10AB
import MoT.S03A10AF

/-!
# A10a, part L: joint measurability in the field and the point
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S03A10A

open MoT.Anc MoT.S03A1A MoT.S03S2 MoT.Sk03

theorem meas_lg2 (γ ε : ℝ) (U : Window) : Measurable fun p : Fld U × ℂ => lg γ ε p.1 p.2 := by
  have h1 : Measurable fun p : Fld U × ℂ => (qArea γ p.1, p.2) := ((S03A2M.area_borel γ U).1.comp measurable_fst).prodMk measurable_snd
  exact (((meas_ball ε).comp h1).ennreal_toReal.log).const_mul _

theorem meas_ev3 (s : ℝ) (U : Window) : Measurable fun p : Fld U × ℂ => ev U rb ((s, p.2), p.1) := by
  have h1 : Measurable fun p : Fld U × ℂ => (((s, p.2), p.1) : (ℝ × ℂ) × Fld U) := (measurable_const.prodMk measurable_snd).prodMk measurable_fst
  exact Measurable.comp (g := ev U rb) (measurable_ev isMoll_rb U) h1

/-- The mean of the logarithm of the mass. -/
def E0 (γ : ℝ) {U : Window} (P : Measure (Fld U)) (ε : ℝ) (w : ℂ) : ℝ := ∫ h, lg γ ε h w ∂P

theorem meas_E0 (γ : ℝ) {U : Window} (P : Measure (Fld U)) [SFinite P] (ε : ℝ) : Measurable (E0 γ P ε) := by
  have h : StronglyMeasurable (Function.uncurry fun (w : ℂ) (h : Fld U) => lg γ ε h w) :=
    ((meas_lg2 γ ε U).comp measurable_swap).stronglyMeasurable
  exact h.integral_prod_right.measurable

/-- The truncated mean. -/
def eT (γ : ℝ) {U : Window} (P : Measure (Fld U)) (ε : ℝ) (w : ℂ) : ℝ := if |E0 γ P ε w| ≤ ε⁻¹ then E0 γ P ε w else 0

theorem meas_eT (γ : ℝ) {U : Window} (P : Measure (Fld U)) [SFinite P] (ε : ℝ) : Measurable (eT γ P ε) :=
  Measurable.ite (measurableSet_le (meas_E0 γ P ε).abs measurable_const) (meas_E0 γ P ε) measurable_const

theorem eT_ok (γ : ℝ) {U : Window} (P : Measure (Fld U)) [SFinite P] {ε : ℝ} (hε : 0 < ε) :
    Measurable (eT γ P ε) ∧ ∃ C, ∀ w, |eT γ P ε w| ≤ C := by
  refine ⟨meas_eT γ P ε, ε⁻¹, fun w => ?_⟩
  unfold eT
  split_ifs with h
  · exact h
  · rw [abs_zero]; positivity

end MoT.S03A10A
