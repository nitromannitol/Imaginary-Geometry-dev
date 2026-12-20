import IGBlueprint.Lib.N5_3PairWindows
import IGBlueprint.Lib.N5_3NestedIndependent
import IGBlueprint.Lib.N5_3ExteriorLaw

set_option autoImplicit false
noncomputable section
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N6_6Region

/-- A final cell is either an untouched initial component or an actual
subcomponent of an active initial component. -/
def CellParts {c : Curve} (y : Curve) (side : Side) (i : AllDisks c) : Type :=
  if (allRepresentative i).side = side then AllDisks ((allRepresentative i).branch y) else Unit

abbrev CellLabels (c y : Curve) (side : Side) := Sigma (CellParts (c := c) y side)

def cellInner {c y : Curve} {side : Side} (i : AllDisks c)
    (hs : (allRepresentative i).side = side) (j : CellParts y side i) :
    AllDisks ((allRepresentative i).branch y) :=
  cast (if_pos hs) j

def innerLabel {c y : Curve} {side : Side} (i : AllDisks c)
    (hs : (allRepresentative i).side = side) (j : AllDisks ((allRepresentative i).branch y)) :
    CellParts y side i := cast (if_pos hs).symm j

def passiveLabel {c y : Curve} {side : Side} (i : AllDisks c)
    (hs : (allRepresentative i).side ≠ side) : CellParts y side i := cast (if_neg hs).symm ()

@[simp] theorem cellInner_innerLabel {c y : Curve} {side : Side} (i : AllDisks c)
    (hs : (allRepresentative i).side = side) (j : AllDisks ((allRepresentative i).branch y)) :
    cellInner i hs (innerLabel (side := side) i hs j) = j := by unfold cellInner innerLabel; exact eq_of_heq ((cast_heq _ _).trans (cast_heq _ _))

def cellRegion {c y : Curve} {side : Side} (l : CellLabels c y side) : Set Sph :=
  if hs : (allRepresentative l.1).side = side then
    (allRepresentative l.1).chart '' onSphere (allRepresentative (cellInner l.1 hs l.2)).dom
  else onSphere (allRepresentative l.1).dom

theorem cellRegion_cell {c y : Curve} {side : Side} (l : CellLabels c y side) :
    PairCell c y side (cellRegion l) := by
  by_cases hs : (allRepresentative l.1).side = side
  · rw [cellRegion,dif_pos hs]
    exact Or.inr ⟨_,_,(all_rep_info l.1).1,hs,(all_rep_info (cellInner l.1 hs l.2)).1,rfl⟩
  · rw [cellRegion,dif_neg hs]
    exact Or.inl ⟨_,(all_rep_info l.1).1,hs,rfl⟩

theorem countable_cell_parts {c y : Curve} {side : Side} (hc : c.Simple) (hy : Pasted c y side)
    (i : AllDisks c) : Countable (CellParts y side i) := by
  by_cases hs : (allRepresentative i).side = side
  · rw [CellParts,if_pos hs]
    obtain ⟨hB,h₀,h₁,hT,_⟩ := N6_6Branch.branch_geometry (all_rep_info i).1 hy.2.1
      (hy.2.2.2.1 _ (all_rep_info i).1 hs)
    exact countable_all_disks ⟨hB,h₀,h₁,hT⟩
  · rw [CellParts,if_neg hs]
    infer_instance

theorem cellRegion_cover {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hy : Pasted c y side) {z : Sph} (hz : z ∈ half \ (c.trace ∪ y.trace)) :
    ∃ l : CellLabels c y side, z ∈ cellRegion l := by
  obtain ⟨p,hp,hpz⟩ := exists_pocket_at hc ⟨hz.1,fun h => hz.2 (Or.inl h)⟩
  let i : AllDisks c := ⟨p.dom,p,hp,rfl⟩
  let P := allRepresentative i
  have hP := (all_rep_info i).1
  have hPz : z ∈ onSphere P.dom := by rw [(all_rep_info i).2]; exact hpz
  by_cases hs : P.side = side
  · obtain ⟨u,hu,he⟩ := branch_preimage_off hy hP hs hPz (fun h => hz.2 (Or.inr h))
    obtain ⟨hB,h₀,h₁,hT,_⟩ := N6_6Branch.branch_geometry hP hy.2.1 (hy.2.2.2.1 P hP hs)
    obtain ⟨q,hq,hqu⟩ := exists_pocket_at ⟨hB,h₀,h₁,hT⟩ hu
    let j : AllDisks (P.branch y) := ⟨q.dom,q,hq,rfl⟩
    refine ⟨⟨i,innerLabel i hs j⟩,?_⟩
    rw [cellRegion,dif_pos hs,cellInner_innerLabel,(all_rep_info j).2]
    exact ⟨u,hqu,he⟩
  · exact ⟨⟨i,passiveLabel i hs⟩,by rw [cellRegion,dif_neg hs]; exact hPz⟩

theorem cellRegion_realizes {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hy : Pasted c y side) (i : PairWindows c y side) :
    ∃ l : CellLabels c y side, cellRegion l = onSphere i.val := by
  obtain ⟨hreg,hsub,hcl⟩ := pairCell_region hc.1 hy i.property
  obtain ⟨z,hz⟩ := hreg.2.nonempty
  obtain ⟨l,hl⟩ := cellRegion_cover hc hy (hsub hz)
  obtain ⟨hreg',hsub',hcl'⟩ := pairCell_region hc.1 hy (cellRegion_cell l)
  refine ⟨l,Subset.antisymm
    (hreg'.2.isPreconnected.subset_of_closure_inter_subset hreg.1 ⟨z,hl,hz⟩ ?_)
    (hreg.2.isPreconnected.subset_of_closure_inter_subset hreg'.1 ⟨z,hz,hl⟩ ?_)⟩
  · exact (inter_subset_inter_right _ hsub').trans hcl
  · exact (inter_subset_inter_right _ hsub).trans hcl'

end IGBlueprint.Lib.N5_3
