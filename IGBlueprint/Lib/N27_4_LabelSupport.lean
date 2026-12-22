import IGBlueprint.Lib.N27_4_CutLaunch
import IGBlueprint.Lib.N27_4SingleFiber
import IGBlueprint.Lib.N27_4FiberBridge
import IGBlueprint.Lib.N27_4_CutFiber

/-! The conditional law given a label lives on its fiber (Node 27.4, card 129). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem label_support {P : Measure HField} [IsProbabilityMeasure P]
    {A B : HField → Window} {J : HField → HField}
    (ha : Measurable A) (hb : Measurable B) (hj : Measurable J)
    {D : HField → Prop} (hd : ∀ᵐ h ∂P, D h) :
    let R := fun h => ((A h, B h), J h)
    ∀ᵐ x ∂P, ∀ᵐ y ∂condDistrib id R P (R x),
      D y ∧ A y = A x ∧ B y = B x ∧ J y = J x := by
  intro R
  have hrm : Measurable R := (ha.prodMk hb).prodMk hj
  have hc : Measurable fun z : (Window × Window) × HField =>
      ((windowCode z.1.1, windowCode z.1.2), z.2) :=
    ((measurable_windowCode.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_windowCode.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd
  have hi : Function.Injective fun z : (Window × Window) × HField =>
      ((windowCode z.1.1, windowCode z.1.2), z.2) := by
    rintro ⟨⟨a1, b1⟩, j1⟩ ⟨⟨a2, b2⟩, j2⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [windowCode_injective h1, windowCode_injective h2, h3]
  have hfib := ae_of_ae_map hrm.aemeasurable (ae_fiber_eq_of_code (P := P) hrm hc hi)
  have hD := ae_of_ae_map hrm.aemeasurable (ae_ae_condDistrib_id hrm.aemeasurable hd)
  filter_upwards [hfib, hD] with x h1 h2
  filter_upwards [h1, h2] with y h3 h4
  exact ⟨h4, congrArg (fun z : (Window × Window) × HField => z.1.1) h3,
    congrArg (fun z : (Window × Window) × HField => z.1.2) h3,
    congrArg (fun z : (Window × Window) × HField => z.2) h3⟩

end IGBlueprint.Lib.N27_4
