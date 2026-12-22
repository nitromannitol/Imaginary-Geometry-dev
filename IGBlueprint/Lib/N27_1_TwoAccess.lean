import IGBlueprint.Lib.N27_1TipCut
import IGBlueprint.Lib.N27_1_OppositeCut
import IGBlueprint.Lib.N27_1_EscapeTrace
import IGBlueprint.Lib.N27_1_FreeCut
import IGBlueprint.Lib.N27_1_CloseComponent

/-! Node 27.1, card 59: the two accesses in one component of the cut slit window. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

/-- **One component reaches both the tip and `0`** (the replacement for T2). -/
theorem TwoAccess {K : Set ℂ} {p : ℂ} (hc : IsCompact K) (hi : Complex.I ∈ K)
    (hk : K ⊆ closedBall Complex.I (1/2)) (hp : p ∈ K) (ht : dist p Complex.I = 1/2) :
    ∃ (q : ℂ) (d : ℝ) (U : Set Sph), q ∈ K ∧ q ≠ p ∧ 0 < q.im ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, seg q d t ∉ K) ∧ (seg q d 1).re ≠ 0 ∧
      IsComp (half \ pt '' cutSet K q d) U ∧ pt p ∈ closure U ∧ pt 0 ∈ closure U := by
  obtain ⟨s, hs, hsp⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 ≤ s * p.re := by
    rcases le_total 0 p.re with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  obtain ⟨q, hqK, hqp, hqim, hfree, hside, hfoot⟩ := OppositeCut hc hi hk hp ht hs hsp
  obtain ⟨W, hW, hWs, hpW, h0W⟩ := EscapeTrace ht hs hsp
  obtain ⟨U, hU, hpU, h0U⟩ := CloseComponent (G := half \ pt '' cutSet K q (-6*s)) hW
    ((image_mono hWs).trans (FreeCut hk hside)) hpW h0W
  exact ⟨q, -6*s, U, hqK, hqp, hqim, hfree, hfoot, hU, hpU, h0U⟩

end IGBlueprint.Lib.N27_1
