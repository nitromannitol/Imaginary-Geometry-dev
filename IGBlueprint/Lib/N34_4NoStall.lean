import IGBlueprint.Lib.N34_4Merge
import IGBlueprint.Lib.N27_5SitesRuns

/-! 34.4 `walk_cells`, step 3: a nontrivial curve is nowhere constant, so `merger_const` applies to
the branches. -/

set_option autoImplicit false
noncomputable section

open Set

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib

lemma noStall_of_nontrivial {c : Curve} (hc : c.Nontrivial) : NoStall c := by
  intro x y hx hxy hy h
  have hxm : x ∈ unitInterval := ⟨hx, hxy.le.trans hy⟩
  have hym : y ∈ unitInterval := ⟨hx.trans hxy.le, hy⟩
  obtain ⟨u, hu, hne⟩ := N27_5.rep_no_constant hc ⟨x, hxm⟩ ⟨y, hym⟩ hxy
  apply hne
  have h1 := h u ⟨hu.1, hu.2⟩
  rw [N17_2Window.run_eq, N17_2Window.run_eq, projIcc_of_mem zero_le_one u.2,
    projIcc_of_mem zero_le_one hxm] at h1
  exact h1

end IGBlueprint.Lib.N34_4
