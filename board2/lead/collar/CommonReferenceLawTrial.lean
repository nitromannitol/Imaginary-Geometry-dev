import IGBlueprint.Lib.N4_1ReferenceDilation
import IGBlueprint.Lib.N4_1ReferenceSupport
import IGBlueprint.Lib.N4_1CommonTargetWords
import IGBlueprint.Lib.N4_1CommonBuffer

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

/-- Scaling the initial chart multiplies every retained force coordinate
and keeps its weight. -/
theorem prefixWord_dilate {w : Word} {nL nR : ℕ} (hL : nL≤w.left.length) (hR : nR≤w.right.length)
    (g : ℝ → ℝ) {c : ℝ} (hc : 0<c) :
    N61_1.wdil c (prefixWord w hL hR (fun y => g y/c))=prefixWord w hL hR g := by
  unfold N61_1.wdil prefixWord
  congr 1 <;> rw [List.map_ofFn] <;> congr 1 <;> funext i <;> apply Prod.ext <;> dsimp
  all_goals first | rfl | rw [mul_comm,div_mul_cancel₀ _ hc.ne']

/-- The common physical observation of a ready chordal reference is
invariant under a positive dilation of its chart and its force word. -/
theorem reference_law_dilate {N : Nest} {A B : Launch} (hN : N.valid) (hA : A.valid N) (hB : B.valid N)
    {x L R : ℝ} (hx : x∈Ioo N.inner.r N.middle.r)
    (hL : N.middle.l≤L) (hLi : L<N.inner.l) (hRi : N.inner.r<R) (hRx : R<x)
    {φ ψ : ℂ → ℂ}
    (hE : IsHPHull (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
    (hF : IsHPHull (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)))
    (hφ : IsMapOut (H \ Sec7.targetChange (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) φ)
    (hψ : IsMapOut (H \ Sec7.targetChange (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) ψ)
    {c : ℝ} (hc : 0<c)
    (hchart : ∀ z∈closure (points N.inner.inside), targetInitialChart (B.wall x) ψ (localCoord B.embed z)=
      (c:ℂ)*targetInitialChart (A.wall x) φ (localCoord A.embed z))
    {q : ℝ} (hq : 0<q) {w : Word} (hw : w.ready) :
    (chordal q (N61_1.wdil c w)).map (referenceRecord N (targetPhysicalChart B x ψ))=
      (chordal q w).map (referenceRecord N (targetPhysicalChart A x φ)) := by
  let K := closure (onSphere N.inner.inside)
  let F := targetPhysicalChart A x φ
  let G := targetPhysicalChart B x ψ
  obtain ⟨hFc,hFi,_,_⟩ := target_physical_chart hN hA hx hL hLi hRi hRx hE hφ
  obtain ⟨hGc,hGi,_,_⟩ := target_physical_chart hN hB hx hL hLi hRi hRx hF hψ
  have hd := N61_1.continuous_dilation hc.ne'
  have hdi : Function.Injective (dilation c) := Function.LeftInverse.injective (congrFun (N61_1.dil_inv_comp hc.ne'))
  have hEq : EqOn G (dilation c ∘ F) K := by
    intro p hp
    have hn : p≠pole := fun he => hN.1.2.2.2.2.2.2.2 (he ▸ hp)
    rcases p with _ | z
    · exact (hn rfl).elim
    · have hz : z∈closure (points N.inner.inside) := by
        rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
        exact hp
      exact congrArg pt (hchart z hz)
  have hm := (N17_2Chart.continuous_mapCurve hd).measurable
  rw [N61_1.chordal_wdil' hq hw.1 hc,Measure.map_map (measurable_referenceRecord hN hGc hGi) hm]
  apply Measure.map_congr
  filter_upwards [reference_cut_support hN hA hx hL hLi hRi hRx hE hφ hq hw] with a ha
  exact referenceRecord_map_injective hN hFc hFi hGc hGi hd hdi hEq ha

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.prefixWord_dilate
#print axioms IGBlueprint.Lib.N4_1.reference_law_dilate
