import IGBlueprint.Lib.N27_1_TwoEnds
import IGBlueprint.Lib.N27_1_ComponentAvoid

/-! Node 27.1, card 73: the two ends at the tip and the origin. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib
open TipCut

theorem TipEnds {K : Set ℂ} {p q : ℂ} {d : ℝ} {U : Set Sph}
    (hu : IsComp (half \ pt '' cutSet K q d) U) (hc : IsCompact K) (hK : IsConnected K)
    (hl : SphereRiemann.LocConn K)
    (hH : K ⊆ IGBlueprint.H) (hpk : p ∈ K) (hq : q ∈ K)
    (hp : pt p ∈ closure U) (hz : pt 0 ∈ closure U) :
    ∃ (F : SphereMap) (x y : ℝ), Extended F half U ∧ x ≠ y ∧
      F (realPt x) = pt p ∧ F (realPt y) = pt 0 := by
  obtain ⟨g, hg⟩ := exists_cut_chart hc hK hl hq (hH hq) d hu
  have hsub := (ComponentAvoid (p := p) hu hg.1.2.1.1).1
  have hp' : pt p ∉ U := fun h => (hsub h).2 ⟨p, Or.inl hpk, rfl⟩
  have hz' : pt 0 ∉ U := fun h => by
    obtain ⟨y, hy, he⟩ := (hsub h).1
    have h0 : y = 0 := OnePoint.coe_injective he
    rw [h0] at hy
    have : (0 : ℝ) < (0 : ℂ).im := hy
    simp at this
  have hne : p ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < (0 : ℂ).im := hH hpk
    simp at this
  exact TwoEnds hg hp hp' hz hz' hne

end IGBlueprint.Lib.N27_1
