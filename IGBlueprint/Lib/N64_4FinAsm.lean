import IGBlueprint.Lib.N64_4FinDefs
import IGBlueprint.Lib.N64_3FinFib
import IGBlueprint.Lib.N57_2FinInC

/-!
# Node 64.4: the assembly

`statement_of`: 64.4 from the steps of `N64_4FinDefs.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N64_4Fin

open IGBlueprint IGBlueprint.Lib

/-- **64.4 from the steps.** -/
theorem statement_of (hC : CurveStep) (hSp : SpotStep) (hN : NullStep) (hSh : ShoreStep) (hM : MeasStep) (h35 : Open35_3) (h57 : RootLift)
    (h63 : N63_7Fin.Goal) : Statement := by
  intro K w u hK hw hu
  have hor : ∀ s : Side, orient s .right = s := fun s => by cases s <;> rfl
  have hread : ∀ d : Fusion, intrinsicMap d (foot d) =
      Fusion.chart d (coverOut Complex.I (footOf (Fusion.side d) (rootBanks d.K (Fusion.side d) Complex.I (Fusion.unsigned d) (Fusion.side d)))) := fun d => by
    show Fusion.chart d (coverOut Complex.I ((Fusion.side d).toRight (foot d))) = _
    unfold foot matchTime rootedArm
    rw [hor]; rfl
  have h1 := N57_2Fin.avg_ae h35 hK hw hu (R := fun s h => ∀ e, Spots K s e (rootBanks K s Complex.I h e)) fun s => hSp K s hK
  have h2 : ∀ᵐ g ∂w.field K, intrinsicMap (fusedAt K w g u) (foot (fusedAt K w g u)) ∈ half := by
    refine N64_3Fin.fibreStep h35 K w hK hw u hu
      (fun g => volume {x : ℝ | Fusion.chart (fusedAt K w g u) (realPt x) ∉ half} = 0) _ (hSh h35 K w u hK hw hu) (hM h35 h57 h63 K w u hK hw hu) ?_
    intro g₀ hg₀
    filter_upwards [hN K _ hK _ hg₀] with U ⟨x, hx, hx'⟩ g _ ⟨_, _, _, hs, hc, _⟩ hU
    have hx : Fusion.chart (fusedAt K w g₀ u) (realPt x) ∈ half := not_not.1 hx
    rw [hread, ← hs, ← hc, hU]
    show Fusion.chart (fusedAt K w g₀ u) (coverOut Complex.I (footOf _ (rootBanks K _ Complex.I U _))) ∈ half
    rw [hx']; exact hx
  filter_upwards [h1, h2] with g a1 a2 using hC _ hK a1 a2

end IGBlueprint.Lib.N64_4Fin
