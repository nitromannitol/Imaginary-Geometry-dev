import IGBlueprint.Lib.N27_4_NestSpec

/-! A nest between the inner and the middle cap (Node 27.4, card 166). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem between_caps (n : MushroomNestSpec) :
    ∃ M : Nest, M.valid ∧ n.toNest.inner.within M.inner ∧
      M.middle.within n.toNest.middle ∧ M.outer.within n.toNest.middle := by
  have mid : ∀ a b : MushroomSpec, a.valid → b.valid → a.strictlyWithin b →
      ∃ c : MushroomSpec, c.valid ∧ a.strictlyWithin c ∧ c.strictlyWithin b := by
    intro a b ha hb hab
    obtain ⟨a1, a2, a3, a4, a5⟩ := ha
    obtain ⟨b1, b2, b3, b4, b5⟩ := hb
    obtain ⟨c1, c2, c3, c4, c5⟩ := hab
    refine ⟨⟨(a.δ + b.δ) / 2, (a.hNeck + b.hNeck) / 2, (a.L + b.L) / 2, (a.R + b.R) / 2,
      (a.hTop + b.hTop) / 2⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;> (dsimp only; push_cast; linarith)
  obtain ⟨c, hc, h1, h2⟩ := mid n.m₁ n.m₂ n.hv₁ n.hv₂ n.h12
  obtain ⟨a, ha, h3, h4⟩ := mid n.m₁ c n.hv₁ hc h1
  obtain ⟨b, hb, h5, h6⟩ := mid c n.m₂ hc n.hv₂ h2
  let s : MushroomNestSpec := ⟨a, c, b, ha, hc, hb, h4, h5⟩
  exact ⟨s.toNest, s.toNest_valid, MushroomSpec.toCap_within n.hv₁ ha h3,
    MushroomSpec.toCap_within hc n.hv₂ h2, MushroomSpec.toCap_within hb n.hv₂ h6⟩

end IGBlueprint.Lib.N27_4
