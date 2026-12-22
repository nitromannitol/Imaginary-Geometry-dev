import IGBlueprint.Lib.N4_1Seg

/-! The image of a cap misses the image of the edge of a larger cap (Node 27.4, card 168). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

def capBody (X : Launch) (C : Cap) := X.embed '' closure (onSphere C.inside)

def capRim (X : Launch) (C : Cap) := X.embed '' C.edge.trace

def middleRoom (X : Launch) (N : Nest) :=
  (closure half)ᶜ ∪ (capBody X N.middle \ capRim X N.middle)

theorem cap_buffer {N : Nest} {X : Launch} (hX : X.valid N)
    {A B : Cap} (hB : B.valid) (hab : A.within B)
    (hsub : onSphere B.inside ⊆ onSphere N.outer.inside) :
    IsCompact (capBody X A) ∧ Disjoint (capBody X A) (capRim X B) ∧
      IsClosed (capRim X B) := by
  have hL : ContinuousOn X.embed (closure (onSphere N.outer.inside)) := hX.2.2.1
  have hA1 : closure (onSphere A.inside) ⊆ closure (onSphere N.outer.inside) :=
    closure_mono (hab.2.2.1.trans hsub)
  have hB1 : B.edge.trace ⊆ closure (onSphere N.outer.inside) := by
    have h1 : B.edge.trace ⊆ frontier (onSphere B.inside) := by
      rw [N4_1.frontier_of_valid hB]
      exact subset_union_left
    exact (h1.trans frontier_subset_closure).trans (closure_mono hsub)
  have hBc : IsCompact B.edge.trace := N4_1.isCompact_trace B.edge
  refine ⟨isClosed_closure.isCompact.image_of_continuousOn (hL.mono hA1), ?_,
    (hBc.image_of_continuousOn (hL.mono hB1)).isClosed⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have h1 : q = p := hX.2.2.2.1 (hB1 hq) (hA1 hp) h
  rw [h1] at hq
  exact Set.disjoint_left.1 hab.2.2.2 hp hq

end IGBlueprint.Lib.N27_4
