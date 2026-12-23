import IGBlueprint.Lib.N72_8FinHelAsm
import IGBlueprint.Lib.N72_1FinAsm
import IGBlueprint.Lib.N72_6FinRdy
import IGBlueprint.Lib.N72_6FinClrAsm
import IGBlueprint.Lib.N72_6FinClrWid

/-!
# Node 72.8: 72.6 and 72.1 without `ClearAt`

`ClearAt` asks for a clear walk off countably many times, and a bank has none at its landings on the old lap. 72.6 and 72.1 use `ClearAt` for the heights in the cells only (`ReadStep`, `ReadAt`),
and these follow from the two parts `ShiftStep`, `AnchorStep` of `N72_6FinClrDefs` (`readStep_of_seam`).
`n72_6_of'`: 72.6 from `ReadStep` and the exit clause. `n72_1_of'`: 72.1 with `ReadAt` in place of `ClearPart`. `n72_6_of_parts'`, `n72_1_of_parts'`: both from the steps with `Held'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit)
open IGBlueprint.Lib.N72_6Fin (ReadStep ReadAt ShiftStep AnchorStep)
open IGBlueprint.Lib.N72_1Fin (GraphPart ExitPart StartPart Completed common_ae backs law_one cells_ae)

variable (hs : N46_2Fin.Split) (h2 : N34_5Fin.Open34_2) (h3 : N34_5Fin.Open34_3) (h4 : N34_5Fin.Open34_4) (h25 : N43_2Fin.R25.Repaired25_6)
  (h35 : N36_2Fin.Open35_3) (h42 : N47_2Fin.Open42_2) (h46 : N46_3Fin.Open46_1)
include hs h2 h3 h4 h25 h35 h42 h46

/-- **72.6** from the ground inputs, `ReadStep` and the exit clause. (ADAPTED COPY of `N72_6Fin.n72_6_of`.) -/
theorem n72_6_of' (hR : ReadStep) (hE : ∀ p, Fit p → ExitClause p) : N72_6Fin.Statement :=
  N72_6Fin.statement_of_parts hs h2 h3 h4 h25 h35 h42 h46 (measStep_of_inputs hs h2 h3 h4 h25 h35 h42 h46)
    (fun p hp hZ => N72_6Fin.Lcl.around_of hp.1 (N72_3Fin.low hp) (shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp.1 hp.2.1) hZ (hE p hp))
    (N72_6Fin.cellStep hs h2 h3 h4 h25 h35 h42 h46) hR N72_6Fin.fibreStep
    (N72_6Fin.Gra.graphStep_of_five hs h2 h3 h4 h25 h35 h42 h46 N72_6Fin.Gra.roughStep N72_6Fin.Gra.pastStep N72_6Fin.bankStep N72_6Fin.Gra.joinStep N72_6Fin.Mea.meanStep)
    (N72_6Fin.critStep hs h2 h3 h4 h25 h35 h42 h46)

/-- **72.1 for one profile**, with `ReadAt` in place of `ClearPart`. (ADAPTED COPY of `N72_1Fin.one_of`.) -/
theorem one_of' {p : ConeProfile} (hp : p.good) (hr : p.a₀ ≤ p.r) (hG : GraphPart p) (hE : ExitPart p) (hR : p.c < avoid p.K → ReadAt p) (hS : StartPart p) :
    AEMeasurable (banks p) (markedLaw p) ∧
      (∀ T : WalkTests, Full (dual p.K) T → ∀ᵐ x ∂markedLaw p, Completed p T x) ∧
      Conditional (markedLaw p) (banks p) id (N72_6Fin.componentLaw p) := by
  have hsh := shape_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr
  have hZ := banks_aem_of_inputs hs h2 h3 h4 h25 h35 h42 h46 hp hr
  have hK := known_of_inputs hs h2 h3 h4 h25 h35 h42 h46 hp hr
  have hG' : GraphClause p := by
    by_cases hc : p.c < avoid p.K
    · exact hG hc
    · exact graphClause_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr (not_lt.1 hc)
  have hR' : ReadAt p := by
    by_cases hc : p.c < avoid p.K
    · exact hR hc
    · exact N72_6Fin.readAt_wide hs h2 h3 h4 h25 h35 h42 h46 hp hr (not_lt.1 hc)
  refine ⟨hZ, fun T hT => ?_, ?_⟩
  · have hcom : ∀ᵐ x ∂markedLaw p, p.r = p.a₀ → ∃ t ∈ Ioo (0 : ℝ) 1, ∃ v ∈ Ioo (0 : ℝ) 1,
        ((banks p x .left).part 0 t).map coneProjection = ((banks p x .right).part 0 v).map coneProjection := by
      by_cases h : p.r = p.a₀
      · exact (common_ae hp h hsh (hS h)).mono fun x hx _ => hx
      · exact ae_of_all _ fun x h' => (h h').elim
    filter_upwards [hsh, hG' T hT, hcom] with x a1 a2 a3
    exact ⟨a1, a2.1, a2.2, a3, backs a1⟩
  · exact law_one hp hr hK hsh hZ (N72_6Fin.Lcl.around_of hp (low hp hr) hsh hZ hE) (cells_ae hs h2 h3 h4 h25 h35 h42 h46 hp hr) hR'

/-- **72.1**, with `ReadAt` in place of `ClearPart`. -/
theorem n72_1_of' (hG : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → GraphPart p) (hE : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → ExitPart p)
    (hR : ReadStep) (hS : ∀ p : ConeProfile, p.good → p.a₀ ≤ p.r → StartPart p) : N72_1Fin.Statement :=
  fun p hp hr => one_of' hs h2 h3 h4 h25 h35 h42 h46 hp hr (hG p hp hr) (hE p hp hr) (fun hc => hR p ⟨hp, hr, hc⟩) (hS p hp hr)

/-- **72.6** from the ground inputs, the steps with `Held'`, and `ShiftStep`, `AnchorStep` for the heights at the landings. -/
theorem n72_6_of_parts' (g1 : RidOfSeen) (s0 : GoStep') (s1 : SeamStep') (s2 : InnerStep') (s3 : MirStep') (r1 : ShiftStep) (r2 : AnchorStep) : N72_6Fin.Statement :=
  n72_6_of' hs h2 h3 h4 h25 h35 h42 h46 (N72_6Fin.readStep_of_seam hs h2 h3 h4 h25 h35 h42 h46 r1 r2)
    fun _ hp => exitClause'_of hs h2 h3 h4 h25 h35 h42 h46 g1 s0 s1 s2 s3 hp.1 hp.2.1

/-- **72.1** from the ground inputs, the steps with `Held'`, `InnerVisit`, the three parts of 72.7, and `ShiftStep`, `AnchorStep`. -/
theorem n72_1_of_parts' (g1 : RidOfSeen) (s0 : GoStep') (s1 : SeamStep') (s2 : InnerStep') (s3 : MirStep') (s4 : InnerVisit)
    (f1 : N72_7Fin.FootStep) (f2 : N72_7Fin.AboveStep) (f3 : N72_7Fin.CriticalStep) (r1 : ShiftStep) (r2 : AnchorStep) : N72_1Fin.Statement :=
  n72_1_of' hs h2 h3 h4 h25 h35 h42 h46
    (fun _ hp hr _ => graphClause'_of hs h2 h3 h4 h25 h35 h42 h46 f1 f2 f3 s4 hp hr)
    (fun _ hp hr => exitClause'_of hs h2 h3 h4 h25 h35 h42 h46 g1 s0 s1 s2 s3 hp hr)
    (N72_6Fin.readStep_of_seam hs h2 h3 h4 h25 h35 h42 h46 r1 r2)
    (fun _ hp hr _ => starts hs h2 h3 h4 h25 h35 h42 h46 (startStep hs h2 h3 h4 h25 h35 h42 h46) hp hr)

end IGBlueprint.Lib.N72_8Fin
