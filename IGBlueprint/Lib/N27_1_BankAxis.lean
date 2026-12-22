import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N25_6ChartObstruction
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N27_1_ComponentAvoid
import IGBlueprint.Lib.N27_1_FiniteCollar

/-! Node 27.1, card 79: near the origin contact the values stay on the real axis. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem BankAxis {K : Set ℂ} {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hu : IsComp (half \ pt '' cutSet K q d) U) (hf : Extended F half U)
    {y : ℝ} (hy : F (realPt y) = pt 0) (hc : IsCompact K) (hh : K ⊆ IGBlueprint.H)
    (hb : (seg q d 1).re ≠ 0) (hq : 0 < q.im) :
    ∀ᶠ t in 𝓝 y, ∃ r : ℝ, F (realPt t) = realPt r := by
  have h0 : (0 : ℂ) ∉ cutSet K q d := by
    rintro (h | ⟨t, _, he⟩)
    · have : (0 : ℝ) < (0 : ℂ).im := hh h
      simp at this
    · have him := congrArg Complex.im he
      rw [seg_im, Complex.zero_im] at him
      have ht1 : t = 1 := by
        rcases mul_eq_zero.1 him with h | h
        · linarith
        · exact absurd h hq.ne'
      rw [ht1] at he
      exact hb (by rw [he, Complex.zero_re])
  have hsub := ComponentAvoid (p := 0) hu hf.1.2.1.1
  have hUh : U ⊆ half := hsub.1.trans diff_subset
  filter_upwards [FiniteCollar hf hy (isCompact_cutSet hc q d) h0] with t ht
  obtain ⟨z, hz, he⟩ := ht
  have hfr : F (realPt t) ∈ frontier U :=
    N25_6.extended_half_maps_frontier hf hUh (N17_2Far.pt_real_mem t)
  rw [he] at hfr
  have hnot : pt z ∉ half := by
    rcases hsub.2 hfr with h | ⟨w, hw, e⟩
    · exact h
    · have : w = z := OnePoint.coe_injective e
      exact absurd (this ▸ hw) hz
  have hfh : pt z ∈ frontier half := by
    rw [N17_2Far.isOpen_half.frontier_eq]
    exact ⟨closure_mono hUh (frontier_subset_closure hfr), hnot⟩
  rcases N17_2Far.frontier_half_cases hfh with h | ⟨r, h⟩
  · exact absurd h (OnePoint.coe_ne_infty z)
  · exact ⟨r, he.trans h⟩

end IGBlueprint.Lib.N27_1
