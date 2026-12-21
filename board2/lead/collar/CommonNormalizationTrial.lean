import IGBlueprint.Lib.N61_1B
import IGBlueprint.Lib.N4_1CommonReferenceLaw
import IGBlueprint.Lib.N4_1OuterScaleRead

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE QuantumZipper ConformalImage
open IGBlueprint.Lib.N61_1
namespace IGBlueprint.Lib.N4_1

/-- Real dilation of the retained prefix and its inverse are exact,
including repeated force coordinates. -/
theorem prefixWord_normalize {w : Word} {nL nR : ℕ} (hL : nL≤w.left.length) (hR : nR≤w.right.length)
    (g : ℝ → ℝ) {c : ℝ} (hc : 0<c) :
    wdil c⁻¹ (prefixWord w hL hR g)=prefixWord w hL hR (fun y => g y/c) := by
  unfold wdil prefixWord
  congr 1 <;> rw [List.map_ofFn] <;> congr 1 <;> funext i <;> apply Prod.ext <;> dsimp
  all_goals first | rfl | rw [div_eq_mul_inv,mul_comm]

theorem prefixWord_normalization_ready {u : Word} (hu : u.ready) {c : ℝ} (hc : 0<c) :
    (wdil c u).ready := by
  refine ready_of (ordered_wdil hc hu.1) fun s => ?_
  rw [cum_wdil_zero hc]
  cases s with
  | left =>
    rw [←sum_filter_left]
    exact lt_of_not_ge (fun h => hu.2 (Or.inl h))
  | right =>
    rw [←sum_filter_right]
    exact lt_of_not_ge (fun h => hu.2 (Or.inr h))

/-- The common physical reference chart is the inverse dilation of
the other chart on the entire compact inner physical record. -/
theorem common_reference_chart_normalized {N : Nest} (hN : N.valid) {A B : Launch} {x : ℝ}
    {φ ψ : ℂ → ℂ} {c : ℝ} (hc : 0<c)
    (hchart : ∀ z∈closure (points N.inner.inside),targetInitialChart (B.wall x) ψ (localCoord B.embed z)=
      (c:ℂ)*targetInitialChart (A.wall x) φ (localCoord A.embed z)) :
    EqOn (targetPhysicalChart A x φ) (dilation c⁻¹ ∘ targetPhysicalChart B x ψ)
      (closure (onSphere N.inner.inside)) := by
  intro p hp
  have hn : p≠pole := fun he => hN.1.2.2.2.2.2.2.2 (he ▸ hp)
  rcases p with _ | z
  · exact (hn rfl).elim
  · have hz : z∈closure (points N.inner.inside) := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      exact hp
    have he : targetPhysicalChart B x ψ (pt z)=dilation c (targetPhysicalChart A x φ (pt z)) :=
      congrArg pt (hchart z hz)
    change targetPhysicalChart A x φ (pt z)=dilation c⁻¹ (targetPhysicalChart B x ψ (pt z))
    rw [he]
    exact (congrFun (dil_inv_comp hc.ne') _).symm

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.prefixWord_normalize
#print axioms IGBlueprint.Lib.N4_1.prefixWord_normalization_ready
#print axioms IGBlueprint.Lib.N4_1.common_reference_chart_normalized
