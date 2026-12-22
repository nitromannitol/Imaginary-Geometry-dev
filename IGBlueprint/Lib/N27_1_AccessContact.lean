import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1_TrialDisk
import IGBlueprint.Lib.N27_1_ActualGap
import IGBlueprint.Lib.N27_1_AccessBank
import IGBlueprint.Lib.N27_1_CapSmall

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

theorem AccessContact {a : Passage} {T s : ℝ} {e : Side} (ha : a.isolatedIn (a.I ∩ Iic T) s)
    (ht : s < T) {z : ℕ → ℂ} (hz : a.approaching s e z)
    {F : ℂ → ℂ} (hf : accessAt F (a.earlier T) (a.pos s))
    {xs ys : ℕ → ℝ} (hx : Tendsto xs atTop (𝓝 0)) (hy : Tendsto ys atTop (𝓝 0))
    (hp : ∀ n, 0 < ys n)
    (hseed : ∀ᶠ n in atTop, F ((xs n : ℂ) + ys n * Complex.I) = z n)
    {U : Window} (hu : points U ∈ 𝓝 (a.pos s))
    {b : ℕ → Passage} {k : ℝ} {S : ℕ → Prop}
    (hgap : ∀ n (g : ℂ → ℂ) (L : ℂ → ℂ → ℝ),
      ContinuousOn g (closure trialDisk) → InjOn g (closure trialDisk) →
      MapsTo g (closure trialDisk) (points U) → Disjoint (g '' trialDisk) (a.earlier T) →
      readyBank a T e g L → markedSuccess (b n) k e g L →
      capContact a (b n) k e T (g '' trialDisk))
    (hread : ∀ᶠ n in atTop, let g := F ∘ (affChart (xs n) (ys n)).2.1
      ∀ L, readyBank a T e g L → S n → markedSuccess (b n) k e g L) :
    ∀ᶠ n in atTop, S n → capContact a (b n) k e T (capImage F (xs n) (ys n)) := by
  filter_upwards [AccessBank ha ht hz hf hx hy hp hseed hu, hread] with n h1 h2 hSn
  obtain ⟨hc, hi, hm, hd, L, hb⟩ := h1
  have h := hgap n _ L hc hi hm hd hb (h2 L hb hSn)
  rw [image_comp] at h
  exact h

end IGBlueprint.Lib.N27_1
