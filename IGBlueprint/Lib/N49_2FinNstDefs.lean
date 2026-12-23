import IGBlueprint.S49RootData
import IGBlueprint.Lib.N49_2FinDefs

/-!
# Node 49.2: the clause which fixes the order of the rooted filling

The cut is made at the first time at which the gap of the mark of the root has moved by `ε` from its start (the start is `0` on the right
and `2π` on the left).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint.Side (rootCut)

/-- **The rooted filling is the plain filling in the domain of each of these cuts.** -/
def nestedPlain (K : ℝ) (s : Side) (G : HGraph) : Prop :=
  ∀ u ∈ H, ∀ ε ∈ Ioo 0 fullTurn, ∀ᵐ h ∂s.rootLaw K,
    let g := rootSigned K 0 h
    N49_1Fin.resolves (rootCut s K u ε g) K g ((G h).map exchange)

/-- The clauses of `IGBlueprint.rooted` other than `nestedPlain`. -/
def rootedO (K : ℝ) (s : Side) (G : HGraph) : Prop :=
  let P := s.rootLaw K
  let w := s.rootWord K
  Measurable G ∧ Recovers P G id ∧ w.branching K ∧ w.balance K = 0 ∧
  (∀ᵐ h ∂P, IsChord half pole pole (G h) ∧ (G h).trace = closure half) ∧
  (∀ z, inHalf z → ∀ᵐ h ∂P, (G h).denseVisits z) ∧
  (∀ x, HasLawOn P (rootSigned K x) (w.field K) ∧
    ∀ v ∈ closure half, ∀ᵐ h ∂P, (G h).projectsTo half v (rootBranch K s x v h)) ∧
  ∀ x : ℝ, ∀ a : ℝ, 0 < a → ∀ᵐ h ∂P,
    let F := translate x ∘ dilation a
    (G (pullAdd hWin (localCoord F) 0 h)).map F = G h

/-- **`rooted` is `rootedO` together with `nestedPlain`.** -/
theorem rooted_iff {K : ℝ} {s : Side} {G : HGraph} : IGBlueprint.rooted K s G ↔ rootedO K s G ∧ nestedPlain K s G :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨⟨h1, h2, h3, h4, h5, h6, h7, h9⟩, h8⟩,
    fun ⟨⟨h1, h2, h3, h4, h5, h6, h7, h9⟩, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

theorem nested_of_rooted {K : ℝ} {s : Side} {G : HGraph} (h : IGBlueprint.rooted K s G) : nestedPlain K s G := (rooted_iff.1 h).2

end IGBlueprint.Lib.N49_2Fin
