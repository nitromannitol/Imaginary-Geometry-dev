import IGBlueprint.Lib.N33_1FinDefs
import IGBlueprint.Lib.N19_1RepMain
import IGBlueprint.Lib.N19_2
import IGBlueprint.Lib.N19_3Fin

/-!
# Node 19.2 from the repaired form of 19.1

`fills`: the filling chord fills its closed domain. The reduction is `Lib.N19_2.fill_closure`; its input is node 19.1 in the
repaired form of the other group, `N19_1Rep.n19_1_rep`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N33_1Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 19.2.** -/
theorem fills : Fills19_2 := by
  intro K hK w hw U x y f hf
  refine IGBlueprint.Lib.N19_2.fill_closure (K := K) (by linarith) (arcOf := WideSplit.arc)
    (ordOf := WideSplit.order) ?_ (Filling := fun v => v.filling K) (fun v h => h.1) ?_ hw hf
  · exact measurable_fst.comp (measurable_snd.comp (comap_measurable _))
  · intro v hv s x hx hfree
    obtain ⟨A, hA, hae, hcond⟩ := N19_1Rep.n19_1_rep K hK v hv s x hx hfree
    refine ⟨A, hA, hae.mono fun c h => ⟨h.1.1, h.1.2.1, h.1.2.2.2.2.1, h.1.2.2.2.2.2.1, h.2.1,
      h.2.2.1⟩, ?_⟩
    obtain ⟨κ, hG, hR⟩ := hcond
    exact ⟨κ, hG, hR.mono fun a h i hi => by
      obtain ⟨v', hv', hl⟩ := h.1 i hi
      exact ⟨v', hv'.1, hl⟩⟩

/-- **Node 19.3**, in the form used for 33.1. -/
theorem reverses : Reverses19_3 := N19_3Fin.n19_3

end IGBlueprint.Lib.N33_1Fin
