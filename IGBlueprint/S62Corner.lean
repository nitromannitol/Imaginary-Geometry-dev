import IGBlueprint.S62CornerData
import IGBlueprint.S25Interior
import IGBlueprint.Lib.N62_3Fin
import IGBlueprint.Lib.N63_8Fin
import IGBlueprint.Lib.N63_9Fin
import IGBlueprint.S63Graphs

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 62.3. Use the positive representative of (CRF1) here.
Containment concerns the actual radial trace, in the original
prime-end disk. Sufficiency follows only later in 63.8. -/
theorem n62_3 :
    bothHalves ∧
    ∀ᵐ h ∂cornerLaw,
      let a := cornerTest h
      let X := rootBranch (16/3) .right 0 (pt Complex.I) h
      a.c = lam 3 ∧ a.jumpLaw ∧
      (a.jumps = (0,lam 3) ∨ a.jumps = (lam 3,0)) ∧
      (a.jumps = (lam 3,0) → ¬ succeeds h .right) ∧
      ∀ e, (a.jump e = 0 → a.forwardWeight e = -2 ∧
          ∃ l r : ℝ, l < r ∧ realPt '' Ioo l r ⊆ (a.singleArc e).trace) ∧
        ((a.singleCompletion e).trace ⊆ X.trace → a.jump e = lam 3) := by
  exact Lib.N62_3Fin.statement_of @n25_6

/-- 63.8. Subtract the same period from all three heights. -/
theorem n63_8 :
    bothHalves ∧ cornerLaw {h | ¬ succeeds h .right} = 1/2 ∧
    (∀ᵐ h ∂cornerLaw,
      let a := cornerTest h
      let b := rootNative (16/3) .right Complex.I .right h
      b.jumpLaw ∧ b.c = 0 ∧ b.index = a.index-1 ∧ b.jumps = a.jumps ∧
      (succeeds h .right ↔ a.jumps = (0,lam 3)) ∧
      (succeeds h .left ↔ a.jumps = (lam 3,0)) ∧
      (∀ e, succeeds h e ↔ a.jump e = lam 3) ∧
      b.turns = 0 ∧ b.forwardWeight b.chosen = -1 ∧
      b.completed = rootPhysical (16/3) .right Complex.I h .right) := by
  exact (Lib.N63_8Fin.n63_8_of n63_7)

/-- 63.9. Separate positive probabilities. The two events have
the same underlying law, with no assertion of independence. -/
theorem n63_9 :
    ∀ e, 0 < Side.right.rootLaw 5 {h | fiveRootTest e h} := by
  exact (Lib.N63_9Fin.n63_9_of n63_7)

end IGBlueprint
