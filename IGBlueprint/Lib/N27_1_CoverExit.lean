import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N25_1Root

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem CoverExit {U : Window} {z : ℂ} (he : Exhausts (around U z) (exhauster (around U z)))
    {C : Set ℂ} (hc : IsCompact C) (hu : C ⊆ points U) :
    ∃ n, ∀ w : ℂ, w+z ∈ C → w ∈ points (exhauster (around U z) n) := by
  set K := (fun q : ℂ => q - z) '' C with hKdef
  have hK : IsCompact K := hc.image (by fun_prop)
  have hsub : K ⊆ points (around U z) := by
    rintro w ⟨q, hq, rfl⟩
    by_cases hU : U = ⊤
    · simp only [around, if_pos hU]
      exact mem_univ _
    · have hopen : IsOpen {w : ℂ | w + z ∈ points U} := U.isOpen.preimage (by fun_prop)
      simp only [around, if_neg hU]
      show q - z ∈ interior {w : ℂ | w + z ∈ points U}
      rw [hopen.interior_eq]
      simpa using hu hq
  have hmono : Monotone fun n => points (exhauster (around U z) n) :=
    monotone_nat_of_le_succ fun n => subset_closure.trans (he.1 n).2.2
  have hcover : K ⊆ ⋃ n, points (exhauster (around U z) n) := by
    rw [he.2]; exact hsub
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => points (exhauster (around U z) n))
    (fun n => (exhauster (around U z) n).isOpen) hcover hmono.directed_le
  refine ⟨n, fun w hw => hn ⟨w + z, hw, ?_⟩⟩
  simp

end IGBlueprint.Lib.N27_1
