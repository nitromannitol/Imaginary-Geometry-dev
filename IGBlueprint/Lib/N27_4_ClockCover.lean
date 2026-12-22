import IGBlueprint.Lib.N27_4_FirstZero
import IGBlueprint.Lib.N27_4_CapBasics
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N27_4_ClockRead

/-!
# Node 27.4: countably many measurable clocks cover all returns
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem clocks_cover_returns {Ω : Type} [MeasurableSpace Ω]
    {G : Set Ω} (hG : MeasurableSet G) {a : Ω → Curve} (ha : Measurable a)
    {f : Ω → ℂ → ℂ} (hm : ∀ z ∈ H, Measurable (G.indicator fun ω => f ω z))
    (hc : ∀ ω ∈ G, ContinuousOn (f ω) H) {K : ℕ → Set ℂ} (hK : ∀ n, IsClosed (K n)) :
    ∃ T : ℕ × ℕ × ℚ → Ω → ℝ, (∀ i, Measurable (T i)) ∧
      (∀ i, ∀ x ∈ G, ∀ y ∈ G, a x = a y → EqOn (f x) (f y) H → T i x = T i y) ∧
      ∀ x ∈ G, (a x).Simple → halfChord (a x) → ∀ (n : ℕ) (k θ u : ℝ),
        u ∈ Ioo (0 : ℝ) 1 → (boundaryPassage k θ (a x)).returning u (f x '' (K n ∩ H)) →
          ∃ i, T i x = u := by
  choose T hT1 hT2 hT3 using fun i : ℕ × ℕ × ℚ =>
    measurable_compactClock hG ha hm hc
      (C := compactPiece (K i.1) i.2.1)
      (fun z hz => (((compactPiece_spec (hK i.1)).1 i.2.1).2 hz).2) i.2.2
  refine ⟨T, hT1, hT3, fun x hx hs hch n k θ u hu hr => ?_⟩
  obtain ⟨j, r, h⟩ := compactClock_covers (hK n) (hc x hx) hs hch hu hr
  exact ⟨(n, j, r), (hT2 (n, j, r) x hx).trans h⟩

end IGBlueprint.Lib.N27_4
