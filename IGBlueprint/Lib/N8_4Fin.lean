import IGBlueprint.Lib.N8_4FinLast
import IGBlueprint.Lib.N7_3Fin

/-!
# Node 8.4: changing the bottom displacement

The first piece of the pass along the wall with changed bottom displacement at `a` is small and dies when
`a → 0` (`N8_4FinTwo`, `N8_4FinOne`). It leads to a state close to the initial state of the pass along the
wall itself, up to a neutral window behind the pass (`N8_4FinFst`). The truncated values of the double pass
are lower semicontinuous along such states (`N8_4FinUp`, `N8_4FinEnd`, `N8_4FinDn`), hence so are the means
of nonnegative tests, and the shields converge weakly (`N8_4FinLast`).
-/

set_option autoImplicit false
noncomputable section

open Filter Topology

namespace IGBlueprint.Lib.N8_4Fin

open IGBlueprint

/-- **Node 8.4**, changing the bottom displacement. -/
theorem n8_4 (k : ℝ) (hk : ordinary k) (M : Curve) (hm : Middle M)
    (u : Wall) (hu : u.valid) (h : u.bottom < 0) (a : ℕ → ℝ)
    (hc : ∀ n, 0 < a n ∧ ∀ i, a n < u.pos i) (ha : Tendsto a atTop (𝓝 0)) :
    u.shieldLimit (fun n => u.changeBottom (a n)) k .left M := by
  refine shield_bottom (fun v hv => N8_1Fin.base_of N7_3Fin.n7_3_of hk hv) hk hm hu h
    (fun j => ⟨(hc j).1, fun m hm' => ?_⟩) ha
  obtain ⟨i, rfl⟩ := List.get_of_mem hm'
  exact (hc j).2 i

end IGBlueprint.Lib.N8_4Fin
