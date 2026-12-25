import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_5_Reclock
import IGBlueprint.Lib.N27_5_EnlargeRead

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem completion {O V : Window} {k s t r w u v : ℝ} {h : Fld O}
    {a b a' b' : Passage} {T : GatePair → Set HField}
    {g : GatePair} {H' : HField} {C : GateChart} (hv : V ≤ O)
    (hg : g.valid k) (ht : H' ∈ T g) (hc : C.good V)
    (he : coordField C.cap C.map C.arg (chi k) (restrictField V h) = restrictField C.cap H')
    (ha : C.carries k a' r (g.first k H') u)
    (hb : C.carries k b' w (g.second k H') v)
    (hclock : ∀ (p q : Passage) (x y : ℝ),
      (p = a ∧ q = a' ∧ x = s ∧ y = r) ∨ (p = b ∧ q = b' ∧ x = t ∧ y = w) →
      ∃ I ∈ 𝓝 x, I ⊆ p.I ∧ ∃ f : ℝ → ℝ, f x = y ∧ StrictMonoOn f I ∧ ContinuousOn f I ∧
        (∀ i ∈ I, q.pos (f i) = p.pos i) ∧ ∀ i ∈ I, ∀ j ∈ I, i < j →
        p.offset + chi k * p.arg i j = q.offset + chi k * q.arg (f i) (f j)) :
    RealizedPair k T h a b s t := by
  obtain ⟨hc', heq⟩ := enlarge_read hv hc k h
  refine ⟨g, H', C, hg, ht, hc', heq.symm.trans he, ?_, ?_⟩
  · obtain ⟨I, hn, hi, f, hf, hm, hf', hp, he'⟩ :=
      hclock a a' s r (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    exact ⟨u, reclock ha hn hi hf hm hf' hp he'⟩
  · obtain ⟨I, hn, hi, f, hf, hm, hf', hp, he'⟩ :=
      hclock b b' t w (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    exact ⟨v, reclock hb hn hi hf hm hf' hp he'⟩
