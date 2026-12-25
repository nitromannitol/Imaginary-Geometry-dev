import MoT.S12R3B

/-! # Piece 12-R3: forced chords have area zero and are locally removable (text Lemma 12.1, chords)

The word is `Anc.LocRem`. Part A is deterministic (images of arcs, Baire), part B gives the countable cover of
the chord by arcs with summable shadows. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S12R3

/-- **12-R3** (text Lemma 12.1 for chords). Let `0 < k < 4` and `l, r > -2`. Almost surely the chord
`SLE_k(l; r)` of the half-plane from `0` to `∞` has area zero, and for every open patch `U` of the open
half-plane, every map which is continuous on `U`, and holomorphic and injective off the chord there, is
holomorphic and injective on `U`. -/
theorem chord_removable {k l r : ℝ} (hk : flowing k) (hl : -2 < l) (hr : -2 < r) :
    ∀ᵐ c ∂adjLaw k l r, volume c.finiteTrace = 0 ∧ Anc.LocRem H c.finiteTrace := by
  filter_upwards [chord_cov hk hl hr] with c ⟨h1, h2⟩
  have h0 : volume c.finiteTrace = 0 := by
    refine measure_mono_null (t := c.finiteTrace ∩ H ∪ {z : ℂ | z.im = 0}) (fun z hz => ?_)
      (measure_union_null h1.null Lib.N26_2.volume_im_eq_zero)
    rcases (h2 z hz).lt_or_eq with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr h.symm
  exact ⟨h0, locRem (Lib.ChartChoice.isClosed_finiteTrace c) h0 h1⟩

end MoT.S12R3
