import IGBlueprint.Lib.N30_3FinShProp
import IGBlueprint.Lib.N30_3FinShPlane

/-!
# Node 30.3, one ray under a translation of the field

`one_shift` proves `N30_3Fin.OneShift`, from the proper windows (`one_proper`) and the plane (`one_plane`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N30_3FinSh

open IGBlueprint IGBlueprint.Lib.N30_3Fin

/-- **One ray under a translation of the field.** -/
theorem one_shift : N30_3Fin.OneShift := by
  intro Ω _ P b p h γ z θ hp hf hP hh hl hs v c V hV hc F hF
  rcases N25_1Fin.bg_cases hf with ⟨hU, U, m, rfl, h1, h2, h3⟩ | ⟨hU, rfl⟩
  · simp only [turnF_proper hU, turnN_proper hU, add_zero]
    exact one_proper hp ⟨h1, h3, hU, h2⟩ hh
      (hl.trans (by unfold Background.law; exact ite_eq_right hU)) hs v c hV hc hF
  · rw [show around (Background.plane p.r).U z = ⊤ from N25_1Fin.around_top rfl z] at hV ⊢
    obtain ⟨O, hO, hVO, hOc⟩ := hc
    exact one_plane (O := ⟨O, hO⟩) hp hf hh hl hs v c hV hVO hOc hF

end IGBlueprint.Lib.N30_3FinSh
