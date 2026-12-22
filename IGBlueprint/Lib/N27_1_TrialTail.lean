import IGBlueprint.Lib.N27_1_CapSmall
import IGBlueprint.Lib.N27_1_TrialAt
import IGBlueprint.Lib.N27_1CollarRef

/-! 27.1: cap contacts give trials in shrinking balls. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

def capContact (a b : Passage) (k : ℝ) (e : Side) (T : ℝ) (C : Set ℂ) : Prop :=
  ∃ (s t : ℝ) (f : Flattening) (m n : ℤ),
    s < T ∧ a.isolatedIn (a.I ∩ Iic T) s ∧ b.fresh t ∧ a.pos s = b.pos t ∧
    b.pos '' (b.I ∩ Iio t) ⊆ C ∧ Disjoint C (a.earlier T) ∧ f.straight a s ∧
    (∀ᶠ u in 𝓝[<] t, 0 < f.height e b u) ∧ f.branches e a b s t m n ∧
    0 = b.offset - a.offset + ((n-m : ℤ) : ℝ)*period k

theorem TrialTail {xs ys : ℕ → ℝ} (hx : Tendsto xs atTop (𝓝 0)) (hy : Tendsto ys atTop (𝓝 0))
    (hp : ∀ n, 0 < ys n) {F : ℂ → ℂ} {p : ℂ}
    (hf : Tendsto F (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 p))
    {a : Passage} {b : ℕ → Passage} {T k : ℝ} {e : Side} (ht : T ∈ a.I)
    {S : ℕ → Prop} (hc : ∀ᶠ n in atTop, S n →
      capContact a (b n) k e T (capImage F (xs n) (ys n))) (j : ℕ) :
    ∀ᶠ n in atTop, S n → a.trial (b n) k e T (ball p (1 / ((j : ℝ) + 1))) := by

  have hr : 0 < 1 / ((j:ℝ)+1) := by positivity
  filter_upwards [CapSmall hx hy hp hf hr, hc] with n h1 h2 hS
  obtain ⟨s, t, f, m, l, hs, hi, hb, he, hcap, hd, hfl, hin, hbr, hgap⟩ := h2 hS
  exact TrialAt ht hs hi hb he hcap hd hfl hin hbr hgap h1

end IGBlueprint.Lib.N27_1
