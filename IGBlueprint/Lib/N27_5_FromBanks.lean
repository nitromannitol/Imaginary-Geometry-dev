import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_5_PeriodBounds
import IGBlueprint.Lib.N27_5_ZeroResidue

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem from_banks {k s t : ℝ} (hk : flowing k) {O : Window} {h : Fld O}
    {T : GatePair → Set HField} {a b : Passage}
    (hi : a.sameIn b s t → a.matchedIn b k s t)
    (ho : a.sameIn b s t → a.matchedOut b k s t)
    (hn : ¬ a.sameIn b s t → RealizedPair k T h a b s t ∧ a.rule b k s t)
    (hr : ∀ u ∈ a.I, ∀ v ∈ b.I, s < u → v < t → a.piece s u = b.piece t v →
      ∃ c : ℝ, c-2*lam k = 0 ∧ c+2*lam k-period k = 0) :
    LocalRule k T h a b s t := by
  refine ⟨fun h => ⟨hi h, ho h⟩, hn, fun h0 => ?_, ?_⟩
  · by_cases h : a.sameIn b s t
    · exact Or.inl (ho h)
    · exact zero_residue hk (hn h).2 h0
  · rintro ⟨u, hu, v, hv, hsu, hvt, he⟩
    obtain ⟨c, h1, h2⟩ := hr u hu v hv hsu hvt he
    have := (period_bounds hk).2
    linarith
