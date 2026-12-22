import IGBlueprint.Lib.N27_1_PreContact
import IGBlueprint.Lib.N27_1_PastClosure
import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: assemble one trial from the contact data. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

theorem TrialAt {a b : Passage} {T s t : ℝ} (ht : T ∈ a.I) (hs : s < T)
    (hi : a.isolatedIn (a.I ∩ Iic T) s) (hb : b.fresh t)
    (he : a.pos s = b.pos t) {C : Set ℂ}
    (hc : b.pos '' (b.I ∩ Iio t) ⊆ C) (hd : Disjoint C (a.earlier T))
    {k : ℝ} {e : Side} {f : Flattening} (hf : f.straight a s)
    (hin : ∀ᶠ u in 𝓝[<] t, 0 < f.height e b u)
    {m n : ℤ} (hbr : f.branches e a b s t m n)
    (hgap : 0 = b.offset - a.offset + ((n-m : ℤ) : ℝ)*period k) {V : Set ℂ} (hv : closure C ⊆ V) :
    a.trial b k e T V := by

  obtain ⟨h1, h2⟩ := PreContact ht hs hi hb he hc hd
  exact ⟨s, t, h1, (PastClosure hb hc).trans hv,
    ⟨⟨hi.1, hb.1, he⟩, f, hf, ⟨hin.mono fun u hu => hu.le, hin.frequently⟩, m, n, hbr, hgap⟩, h2⟩

end IGBlueprint.Lib.N27_1
