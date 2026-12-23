import IGBlueprint.Lib.N72_1FinPts
import IGBlueprint.Lib.N72_1FinCom
import IGBlueprint.Lib.N72_1FinRul
import IGBlueprint.Lib.N72_1FinLaw
import IGBlueprint.Lib.N72_6FinWlkRea
import IGBlueprint.Lib.N72_6FinLcl
import IGBlueprint.Lib.N72_8FinAsm

/-!
# Node 72.1: the assembly

`one_of`: **72.1 for one profile** from the ground inputs of 72.3 and the four open parts of `N72_1FinPts`. `n72_1_of`: 72.1. `n72_1_of_parts`: 72.1 from the ground inputs and
the parts of 72.8 (`GoStep`, `StartStep`, `SeamStep`, `InnerStep`, `MirStep`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N72_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (markedLaw)
open IGBlueprint.Lib.N72_3Fin (shape banks)
open IGBlueprint.Lib.N72_8Fin (WalkTests Full)

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **72.1 for one profile.** -/
theorem one_of {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) (hG : GraphPart p) (hE : ExitPart p) (hQ : ClearPart p) (hS : StartPart p) :
    AEMeasurable (banks p) (markedLaw p) ∧
      (∀ T : WalkTests, Full (dual p.K) T → ∀ᵐ x ∂markedLaw p, Completed p T x) ∧
      Conditional (markedLaw p) (banks p) id (N72_6Fin.componentLaw p) := by
  have hsh := N72_8Fin.shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr
  have hZ := N72_8Fin.banks_aem_of_inputs hs h2 h3 h4 h25 h35 h42 h46 hp hr
  have hK := N72_8Fin.known_of_inputs hs h2 h3 h4 h25 h35 h42 h46 hp hr
  have hG' : N72_8Fin.GraphClause p := by
    by_cases hc : p.c < avoid p.K
    · exact hG hc
    · exact N72_8Fin.graphClause_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr (not_lt.1 hc)
  have hQ' : N72_6Fin.ClearAt p := by
    by_cases hc : p.c < avoid p.K
    · exact hQ hc
    · exact N72_8Fin.clearAt_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr (not_lt.1 hc)
  refine ⟨hZ, fun T hT => ?_, ?_⟩
  · have hcom : ∀ᵐ x ∂markedLaw p, p.r = p.a₀ → ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
        ((banks p x .left).part 0 t).map coneProjection = ((banks p x .right).part 0 v).map coneProjection := by
      by_cases h : p.r = p.a₀
      · exact (common_ae hp h hsh (hS h)).mono fun x hx _ => hx
      · exact ae_of_all _ fun x h' => (h h').elim
    filter_upwards [hsh, hG' T hT, hcom] with x a1 a2 a3
    exact ⟨a1, a2.1, a2.2, a3, backs a1⟩
  · exact law_one hp hr hK hsh hZ (N72_6Fin.Lcl.around_of hp (N72_8Fin.low hp hr) hsh hZ hE) (cells_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr)
      (N72_6Fin.readAt_of_clearAt hp hsh hQ')

/-- **72.1** from the ground inputs of 72.3 and the open parts. -/
theorem n72_1_of (hG : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → GraphPart p) (hE : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ExitPart p)
    (hQ : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ClearPart p) (hS : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → StartPart p) : Statement :=
  fun p hp hr => one_of hs h2 h3 h4 h25 h35 h42 h46 hp hr (hG p hp hr) (hE p hp hr) (hQ p hp hr) (hS p hp hr)

/-- **72.1** from the ground inputs of 72.3 and the parts of 72.8. -/
theorem n72_1_of_parts (s0 : N72_8Fin.GoStep) (s1 : N72_8Fin.StartStep) (s2 : N72_8Fin.SeamStep) (s3 : N72_8Fin.InnerStep) (s4 : N72_8Fin.MirStep) : Statement :=
  n72_1_of hs h2 h3 h4 h25 h35 h42 h46
    (fun _ hp hr _ => N72_8Fin.graphClause_of hs h2 h3 h4 h25 h35 h42 h46 s1 s2 s3 s4 hp hr)
    (fun _ hp hr => N72_8Fin.exitClause_of hs h2 h3 h4 h25 h35 h42 h46 s0 s1 s2 s3 s4 hp hr)
    (fun _ hp hr _ => N72_8Fin.clearAt_of (N72_8Fin.allSeen hs h2 h3 h4 h25 h35 h42 h46 s2 s3 s4 hp hr))
    (fun _ hp hr _ => N72_8Fin.starts hs h2 h3 h4 h25 h35 h42 h46 s1 hp hr)

end IGBlueprint.Lib.N72_1Fin
