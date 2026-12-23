import IGBlueprint.Lib.N62_3FinAsm
import IGBlueprint.Lib.N62_3FinLaw
import IGBlueprint.Lib.N62_3FinWlk
import IGBlueprint.Lib.N62_3FinLin

/-!
# Node 62.3

`statement_of`: the node, from 25.6 alone, which gives that the ray lands. Node 57.2 is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Real Classical

namespace IGBlueprint.Lib.N62_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The fixed pair which `epsilon` gives when no pair has the shape. -/
def blank : BankPair := Classical.epsilon fun _ => False

theorem eps_blank {p : BankPair → Prop} (h : ¬ ∃ Z, p Z) : Classical.epsilon p = blank := by
  have h1 : p = fun _ => False := funext fun Z => eq_false fun hZ => h ⟨Z, hZ⟩
  rw [h1]; rfl

theorem core : Core (fun h => singleArc (cornerTest h)) (fun h => rootPhysical (16/3) .right Complex.I h .right)
    (rootBranch (16/3) .right 0 (pt Complex.I)) where
  walk h s hl := ⟨shift (N63_9Fin.viewed (cornerTest h) s) (s.sign*(cornerTest h).cornerShift s), congrArg (fun c : Curve => c.map ((cornerTest h).place s)) (ite_eq_right hl)⟩
  clear := lineStep
  bank := by
    refine ⟨(blank .right).map (coverOut (-Complex.I⁻¹)), fun h => ?_⟩
    by_cases hZ : ∃ Z, properShape (16/3) (Side.right.rootWord (16/3)) (-Complex.I⁻¹) (rootSigned (16/3) 0 h) Z
    · exact .inl (bankStep _ .right _ h I_mem hZ .right)
    · exact .inr (congrArg (fun Z : BankPair => (Z .right).map (coverOut (-Complex.I⁻¹))) (eps_blank hZ))

/-- **Node 62.3**, from 25.6. -/
theorem statement_of (h25_6 : N43_2Fin.R25.Repaired25_6) : Statement :=
  statement_iff.2 (text_of (landedStep h25_6) mirrorStep knownStep pointStep walkStep core)

end IGBlueprint.Lib.N62_3Fin
