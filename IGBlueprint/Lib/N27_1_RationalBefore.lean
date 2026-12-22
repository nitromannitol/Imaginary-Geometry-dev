import IGBlueprint.Lib.N27_1_FirstClear
import IGBlueprint.Lib.N27_1_KeepFoot
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- IG 27.1 card 223: a rational cut just before the first exit. -/
theorem RationalBefore {a : PlaneRay} {T : ℝ} {q : ℂ}
    (hq : q ∈ frontAt a T) (hn : q ≠ above a T)
    (hc : ∀ᶠ s in 𝓝[<] T, clearTail a s T)
    (hx : ∀ s : ℚ, (s : ℝ) < T → a.X s ∈ Ioo 0 fullTurn) :
    ∃ s : ℚ, (s : ℝ) < T ∧ a.X s ∈ Ioo 0 fullTurn ∧ clearTail a s T ∧
      q ∈ frontAt a s ∧ ∀ t ∈ Icc (s : ℝ) T, q ≠ above a t := by
  have h := hc.and (KeepFoot hq hn)
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
  obtain ⟨s, hls, hsT⟩ := exists_rat_btwn (show l < T from hl)
  obtain ⟨hclear, u, hus, hqu⟩ := hsub ⟨hls, hsT⟩
  have hqs : q ∈ frontAt a s :=
    Set.image_mono (Set.insert_subset_insert (Set.image_mono (Iic_subset_Iic.2 hus.le))) hqu
  refine ⟨s, hsT, hx s hsT, hclear, hqs, fun t ht heq => ?_⟩
  obtain ⟨p, hp, hpq⟩ := hqu
  have hpq' : p + Complex.I = q := hpq
  have hpt : p = a.η t := add_right_cancel (hpq'.trans heq)
  rcases hp with hp | ⟨v, hv, hvp⟩
  · exact (hclear t ht).1 (hpt.symm.trans hp)
  · exact (hclear t ht).2 v (lt_of_le_of_lt hv (lt_of_lt_of_le hus ht.1)) (hvp.trans hpt)

end IGBlueprint.Lib.N27_1
