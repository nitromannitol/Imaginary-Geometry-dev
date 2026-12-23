import IGBlueprint.Lib.N78_MvqFst
import IGBlueprint.Lib.N78_MvqMir

/-!
# Node 78.1, `CornerStep`: the result

The first cusp is `first_cusp`; the second one is the first one of the reflected lines.
-/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N78_Mvq

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib IGBlueprint.Lib.N78_Mva IGBlueprint.Lib.N78_Mvm

theorem cornerStep : CornerStep := by
  intro q _ Y L u t gY gL g M hTip hL hgY hgL sY sL
  refine ⟨first_cusp M hTip hL hgY hgL sY sL, mir_cusp ?_⟩
  have e1 : mT (Y.finiteTrace ∪ L.finiteTrace) = (N51_2Fin.mir Y).finiteTrace ∪ (N51_2Fin.mir L).finiteTrace := by rw [mir_tr, mir_tr]; rfl
  have e2 : N51_2Fin.mir (Y.part 0 u) = (N51_2Fin.mir Y).part 0 u := (N6_3.part_cmap N1_1.iso_mirror Y M.mem).symm
  rw [e1, e2, ← N51_2Fin.mir_run]
  refine first_cusp (gY := mg gY) (gL := mg gL) (merge_mir M) (fun σ hσ h => ?_) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨ψ, b, yl, yr, hT⟩ := hTip σ hσ fun v hv => half_mir.1 (h v hv)
    exact ⟨_, _, _, _, mir_tip hT⟩
  · rw [mir_tr]; exact mir_side hL
  · rw [← e1]; exact mir_side hgY
  · rw [← e1]; exact mir_side hgL
  · rw [← e1, mir_tr]; exact mir_same sY
  · rw [← e1, mir_tr]; exact mir_same sL

end IGBlueprint.Lib.N78_Mvq
