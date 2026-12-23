import IGBlueprint.Lib.N14_4FinStkAsm
import IGBlueprint.Lib.N14_4FinStkInn
import IGBlueprint.Lib.N14_4FinStkSid

/-!
# Node 14.4, step 5: the stack of flow lines is an ordered law

`stackLaw`: for `k < 4` the law of the stack is an ordered law. `stack_in`: the same in a strip chart.
`clause_two`: the second clause of node 14.4, from the uniqueness in the first one.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N14_4FinStk
open IGBlueprint

/-- **The law of the stack of flow lines is an ordered law.** -/
theorem stackLaw {k : ℝ} (hk : ordinary k) (h4 : k < 4) : StackLaw k :=
  stackLaw_of hk.1 (orderAll hk h4) (sides hk h4) (endL hk h4) (endR hk h4) (inner hk h4)

/-- **The stack in a strip chart.** -/
theorem stack_in {k : ℝ} (hk : ordinary k) (h4 : k < 4) {w : Word} (hw : w.legal) {n : ℕ} (hn : 2 ≤ n) {f : SphereMap}
    (hf : ContinuousOn f (closure half)) :
    OrderedIn f k w ((fld k w n).map fun h (i : Fin n) => (stackGraph k w h i).map f) := by
  have mS := stk_measurable hk.1 hw.1 n (k := k) (w := w)
  have hm : AEMeasurable (fun (a : Fin n → Curve) i => (a i).map f) ((fld k w n).map (stk k w n)) := by
    refine AEMeasurable.of_eval fun i => ?_
    refine AEMeasurable.comp_measurable (g := fun c : Curve => c.map f) ?_ (measurable_pi_apply i)
    rw [Measure.map_map (measurable_pi_apply i) mS]
    change AEMeasurable _ ((fld k w n).map fun h => stk k w n h i)
    rw [line_law hk.1 hw.1]
    exact N14_1.aemeasurable_map_chordal hk.1 (N14_1.ordered_more' hw.1 _ _) hf
  refine ⟨_, stackLaw hk h4 w hw n hn, hm, ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable hm mS.aemeasurable]; rfl

/-- **The second clause of node 14.4**, from the uniqueness in the first one. -/
theorem clause_two {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) {U : Region} {a b : Sph} {f : SphereMap} (hf : StripChart f U a b)
    {n : ℕ} (hn : 2 ≤ n) (hU : ∃! μ : Measure (Fin n → Curve), OrderedIn f k w μ) :
    k < 4 → ∀ μ : Measure (Fin n → Curve), OrderedIn f k w μ →
      let P := (w.more 0 (2 * (n - 1 : ℕ))).field k
      HasLawOn P (fun h i => (stackGraph k w h i).map f) μ ∧
      ∀ i : Fin n, PathOf k (w.stack i) P (fun h => shift h (-2 * i.val * lam k)) (fun h => stackGraph k w h i) := by
  intro h4 μ hμ P
  exact ⟨⟨N14_4.aemeasurable_stack_in hk.1 hw.1 n hf.1.1.2, hU.unique (stack_in hk h4 hw hn hf.1.1.2) hμ⟩,
    fun i => N14_4.pathOf_stack hk.1 hw.1 i⟩

end IGBlueprint.Lib.N14_4FinStk
