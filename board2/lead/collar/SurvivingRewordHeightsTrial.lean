import IGBlueprint.Lib.N4_1SurvivingForceHeights

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex MeasureTheory
open IGBlueprint InteractingSLE QuantumZipper
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open N15_1M

theorem reword_boundary_data (a : Stage) (w : Word) (s : ℝ≥0) (q : ℝ) :
    (a.reword w s).heights q=forceBoundaryData q w.ρL w.ρR
      (fun i => a.toDrive.left w i s-a.W s) (fun i => a.toDrive.right w i s-a.W s) := by
  funext x
  unfold Word.heights forceBoundaryData
  have hL : (∑ i ∈ Finset.univ.filter (fun i => x<(a.reword w s).xL i), (a.reword w s).ρL i)=
      ∑ i ∈ Finset.univ.filter (fun i => x<a.toDrive.left w i s-a.W s),w.ρL i := by
    rw [Finset.sum_filter,Finset.sum_filter,←Equiv.sum_comp (finCongr (length_left_rw (a:=a) (w:=w) (t:=s)))]
    simp only [xL_rw,ρL_rw,finCongr_apply]
  have hR : (∑ i ∈ Finset.univ.filter (fun i => (a.reword w s).xR i≤x), (a.reword w s).ρR i)=
      ∑ i ∈ Finset.univ.filter (fun i => a.toDrive.right w i s-a.W s≤x),w.ρR i := by
    rw [Finset.sum_filter,Finset.sum_filter,←Equiv.sum_comp (finCongr (length_right_rw (a:=a) (w:=w) (t:=s)))]
    simp only [xR_rw,ρR_rw,finCongr_apply]
  rw [hL,hR]

theorem reword_boundary_marks (a : Stage) (w : Word) (s : ℝ≥0) :
    (a.reword w s).marks=forceJumpSet
      (fun i => a.toDrive.left w i s-a.W s) (fun i => a.toDrive.right w i s-a.W s) := by
  unfold Word.marks forceJumpSet
  have hL : range (a.reword w s).xL=range (fun i => a.toDrive.left w i s-a.W s) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨Fin.cast length_left_rw i,(xL_rw i).symm⟩
    · rintro ⟨i,rfl⟩
      refine ⟨Fin.cast length_left_rw.symm i,?_⟩
      rw [xL_rw,Fin.cast_cast,Fin.cast_refl] <;> rfl
  have hR : range (a.reword w s).xR=range (fun i => a.toDrive.right w i s-a.W s) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨Fin.cast length_right_rw i,(xR_rw i).symm⟩
    · rintro ⟨i,rfl⟩
      refine ⟨Fin.cast length_right_rw.symm i,?_⟩
      rw [xR_rw,Fin.cast_cast,Fin.cast_refl] <;> rfl
  rw [hL,hR]

end IGBlueprint.Lib.N4_1
#print axioms IGBlueprint.Lib.N4_1.reword_boundary_data
#print axioms IGBlueprint.Lib.N4_1.reword_boundary_marks
