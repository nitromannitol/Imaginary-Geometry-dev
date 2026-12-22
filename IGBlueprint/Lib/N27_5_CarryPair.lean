import IGBlueprint.Lib.N27_5_Completion

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem carry_pair {k s t r w : ℝ} {a b a' b' : Passage} {V O : Window}
    {h : Fld O} {T : GatePair → Set HField} (hv : V ≤ O)
    (hr : RealizedPair k T (restrictField V h) a' b' r w)
    (hf : (∀ (p q : Passage) (x y : ℝ),
      (p = a ∧ q = a' ∧ x = s ∧ y = r) ∨ (p = b ∧ q = b' ∧ x = t ∧ y = w) →
      ∃ I ∈ 𝓝 x, I ⊆ p.I ∧ ∃ f : ℝ → ℝ, f x = y ∧ StrictMonoOn f I ∧ ContinuousOn f I ∧
        (∀ i ∈ I, q.pos (f i) = p.pos i) ∧ ∀ i ∈ I, ∀ j ∈ I, i < j →
        p.offset + chi k * p.arg i j = q.offset + chi k * q.arg (f i) (f j))) :
    RealizedPair k T h a b s t := by
  obtain ⟨g, H', C, hg, ht, hc, he, ⟨u, ha⟩, ⟨v, hb⟩⟩ := hr
  exact completion (V := V) (O := O) (h := h) hv hg ht hc he ha hb hf

end IGBlueprint.Lib.N27_5
