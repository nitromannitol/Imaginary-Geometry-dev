import IGBlueprint.Lib.N3_2AdjacentPocketWord
import InteractingSLE.Spec.Zhan.WordsGroup

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE

/-- Two coincident marks have precisely the boundary data and jump set
of their summed force. This is an equality at every real point, so
also applies to every stopped characteristic-function clause. -/
theorem coincident_left_force_data (κ a b c : ℝ) (x y : ℝ) :
    forceBoundaryData κ (![a,b] : Fin 2→ℝ) (fun _ : Fin 1=>c)
      (fun _ : Fin 2=>x) (fun _ : Fin 1=>y) =
      forceBoundaryData κ (fun _ : Fin 1=>a+b) (fun _ : Fin 1=>c)
        (fun _ : Fin 1=>x) (fun _ : Fin 1=>y) := by
  funext z
  unfold forceBoundaryData
  by_cases hz : z<0
  · simp only [if_pos hz]
    by_cases h : z<x
    · simp [h,Fin.sum_univ_two,Fin.sum_univ_one]
      ring
    · simp [h]
  · simp [hz]

theorem coincident_right_force_data (κ a b c : ℝ) (x y : ℝ) :
    forceBoundaryData κ (fun _ : Fin 1=>a) (![b,c] : Fin 2→ℝ)
      (fun _ : Fin 1=>x) (fun _ : Fin 2=>y) =
      forceBoundaryData κ (fun _ : Fin 1=>a) (fun _ : Fin 1=>b+c)
        (fun _ : Fin 1=>x) (fun _ : Fin 1=>y) := by
  funext z
  unfold forceBoundaryData
  by_cases hz : z<0
  · simp [hz]
  · simp only [if_neg hz]
    by_cases h : y≤z
    · simp [h,Fin.sum_univ_two,Fin.sum_univ_one]
      ring
    · simp [h]

theorem coincident_left_jump_set (x y : ℝ) :
    forceJumpSet (fun _ : Fin 2=>x) (fun _ : Fin 1=>y) =
      forceJumpSet (fun _ : Fin 1=>x) (fun _ : Fin 1=>y) := by
  ext z
  simp [forceJumpSet,Set.range_const]

theorem coincident_right_jump_set (x y : ℝ) :
    forceJumpSet (fun _ : Fin 1=>x) (fun _ : Fin 2=>y) =
      forceJumpSet (fun _ : Fin 1=>x) (fun _ : Fin 1=>y) := by
  ext z
  simp [forceJumpSet,Set.range_const]

end IGBlueprint.Lib.N3_2
