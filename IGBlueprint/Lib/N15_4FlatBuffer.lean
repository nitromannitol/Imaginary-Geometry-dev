import IGBlueprint.Lib.N5_2PocketField

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric

namespace IGBlueprint.Lib.N15_4

open IGBlueprint

/-- Since both ends of the original closed base are free of marks,
its constant height persists on a strictly larger open base. -/
theorem larger_flat {D : Steps} (hD : D.valid) {x r c H₀ : ℝ} (hr : 0 < r) (hH : r < H₀)
    (hd : Disjoint (Icc (x-r) (x+r)) (D.changes : Set ℝ))
    (hh : ∀ y ∈ Icc (x-r) (x+r), D.value y = c) :
    ∃ R, r < R ∧ R < H₀ ∧ ∀ y ∈ Ioo (x-R) (x+R), D.value y = c := by
  have hl : x-r ∈ Icc (x-r) (x+r) := ⟨le_rfl,by linarith⟩
  have hu : x+r ∈ Icc (x-r) (x+r) := ⟨by linarith,le_rfl⟩
  have hnl := hD (x-r) (fun h=>disjoint_left.1 hd hl h)
  have hnu := hD (x+r) (fun h=>disjoint_left.1 hd hu h)
  obtain ⟨δl,hδl,hleft⟩ := Metric.eventually_nhds_iff.1 hnl
  obtain ⟨δu,hδu,hright⟩ := Metric.eventually_nhds_iff.1 hnu
  let ε := min (H₀-r) (min δl δu) / 2
  have hε : 0 < ε := half_pos (lt_min (sub_pos.2 hH) (lt_min hδl hδu))
  have hεH : ε < H₀-r := by dsimp [ε]; linarith [min_le_left (H₀-r) (min δl δu)]
  have hεl : ε < δl := by dsimp [ε]; linarith [(min_le_right (H₀-r) (min δl δu)).trans (min_le_left δl δu)]
  have hεu : ε < δu := by dsimp [ε]; linarith [(min_le_right (H₀-r) (min δl δu)).trans (min_le_right δl δu)]
  refine ⟨r+ε,by linarith,by linarith,?_⟩
  intro y hy
  by_cases hyl : y < x-r
  · rw [hleft (show dist y (x-r) < δl by rw [Real.dist_eq,abs_of_neg (sub_neg.2 hyl)]; linarith [hy.1]),hh _ hl]
  by_cases hyu : x+r < y
  · rw [hright (show dist y (x+r) < δu by rw [Real.dist_eq,abs_of_pos (sub_pos.2 hyu)]; linarith [hy.2]),hh _ hu]
  exact hh y ⟨le_of_not_gt hyl,le_of_not_gt hyu⟩

end IGBlueprint.Lib.N15_4
