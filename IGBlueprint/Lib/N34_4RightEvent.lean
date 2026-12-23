import IGBlueprint.Lib.N34_4MarkEvent
import IGBlueprint.Lib.N34_4MarkMeasurable

/-! Node 34.4, `right_event` (piece of `tasks/34.4/MarkSampleRoot.lean`): the event that the
mark is on the right of the contour is null measurable. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint
open IGBlueprint.Lib.N34_3 (fp rayA)

variable {Ω : Type} [MeasurableSpace Ω]

theorem right_event (k : ℝ) (P : Measure Ω) (z : ℂ) (h : Ω → PlaneField) (L R : Ω → Ray)
    (H : Ω → PlaneField) (γ : Ω → Fin 2 → Ray) (S : Marked k P z h L R H γ)
    (h29_7 : type_of% @IGBlueprint.n29_7) (h29_8 : type_of% @IGBlueprint.n29_8)
    (w : ℂ) (hw : w ≠ z)
    (hm : ∀ᵐ a ∂P.map (rayA γ), ∃ f : Lens, f.based (fp k) (π/2) a ∧ f.scaled ∧
      w-z ∈ f.physical) :
    NullMeasurableSet {x | w ∈ points ((ordinaryContour k (h x)).openSide z .right)} P := by
  have g29 : Graphs29 := fun k α β P θ γ a b c d e h hc =>
    ((h29_8 k α β P θ γ a b c d e).1 h hc).2
  have b29 : Banks29 := fun p P θ h γ hp hk hg hd => (h29_7 p P θ h γ hp hk hg hd).2.1
  obtain ⟨Φ, hΦ⟩ := mark_measurable k P z h L R H γ S h29_7 h29_8 w hw hm
  obtain ⟨E, hE, he⟩ := mark_event k P z h L R H γ S b29 g29 w hw hm Φ hΦ
  have htri : AEMeasurable (triple k γ H) P := triple_aemeasurable k P H γ S.hk S.hc @g29
  have hrc : AEMeasurable (fun x => (rayA γ x, chordP k γ H Φ x)) P :=
    (measurable_fst.comp_aemeasurable htri).prodMk
      (measurable_fst.comp_aemeasurable (hΦ.1.comp_aemeasurable htri))
  exact (hrc.nullMeasurableSet_preimage hE).congr he.symm

end IGBlueprint.Lib.N34_4
