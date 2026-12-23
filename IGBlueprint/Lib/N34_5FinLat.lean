import IGBlueprint.Lib.N34_5FinLen

/-!
# Node 34.5, step `LateStep`: the later marks

For `8 ≤ dual k`, that is `k ≤ 2`, the open future of a mark is one disk (`Geo.one`), so it is the component of the target and
contains all later marks.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N34_5Fin

open IGBlueprint IGBlueprint.Lib.N28_4Fin

/-- **The later marks are in the disk of the target** if the future is connected. -/
theorem lateStep : LateStep := by
  intro k u q L R c hk hS hG h8 i j hij hj
  have h2 : k ≤ 2 := by
    have h3 := (le_div_iff₀ hk.1).1 (show 8 ≤ 16 / k from h8)
    linarith
  obtain ⟨h1, -, -, h4⟩ := lensStep k u q L R c hk hS hG i (hij.trans hj)
  have hSj : Sites q (q j) := ⟨hS.dense, hS.dy, mem_range_self j⟩
  rw [h4, sub_add_cancel, ((hG.one h2 i).2 _ h1).1]
  exact (hG.prj_act hSj i).1 hij

end IGBlueprint.Lib.N34_5Fin
