import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1_TrialDisk
import IGBlueprint.Lib.N27_1_ChosenBank
import IGBlueprint.Lib.N27_1_AccessShrink
import IGBlueprint.Lib.N27_1_AccessTrace

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

theorem AccessBank {a : Passage} {T s : ℝ} {e : Side} (ha : a.isolatedIn (a.I ∩ Iic T) s)
    (ht : s < T) {z : ℕ → ℂ} (hz : a.approaching s e z)
    {F : ℂ → ℂ} (hf : accessAt F (a.earlier T) (a.pos s))
    {xs ys : ℕ → ℝ} (hx : Tendsto xs atTop (𝓝 0)) (hy : Tendsto ys atTop (𝓝 0))
    (hp : ∀ n, 0 < ys n)
    (hseed : ∀ᶠ n in atTop, F ((xs n : ℂ) + ys n * Complex.I) = z n)
    {U : Window} (hu : points U ∈ 𝓝 (a.pos s)) :
    ∀ᶠ n in atTop, let g := F ∘ (affChart (xs n) (ys n)).2.1
      ContinuousOn g (closure trialDisk) ∧ InjOn g (closure trialDisk) ∧
      MapsTo g (closure trialDisk) (points U) ∧ Disjoint (g '' trialDisk) (a.earlier T) ∧
      ∃ L, readyBank a T e g L := by
  obtain ⟨f, hf0, hs⟩ := hz.2
  have hsh := AccessShrink hx hy hp hf
  have htr := AccessTrace hx hy hp hf hseed
  have hcb := ChosenBank (g := fun n => F ∘ (affChart (xs n) (ys n)).2.1) ha ht hf0 hs hsh htr
  filter_upwards [hcb, htr, hsh _ hu] with n h1 h2 h3
  intro g
  exact ⟨h2.1, h2.2.1, h3, h1.1, h1.2⟩

end IGBlueprint.Lib.N27_1
