import IGBlueprint.Lib.N27_1RefScale
import IGBlueprint.Lib.N27_1_TrialDisk
import IGBlueprint.Lib.N27_1_ClosedFit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open RefScale

def accessAt (F : ℂ → ℂ) (K : Set ℂ) (p : ℂ) : Prop :=
  F 0 = p ∧ ContinuousOn F (closure IGBlueprint.H) ∧ InjOn F (closure IGBlueprint.H) ∧
    DifferentiableOn ℂ F IGBlueprint.H ∧
    ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ closure IGBlueprint.H → (F w ∈ K ↔ w.im = 0)

theorem AccessShrink {xs ys : ℕ → ℝ} (hx : Tendsto xs atTop (𝓝 0)) (hy : Tendsto ys atTop (𝓝 0))
    (hp : ∀ n, 0 < ys n) {K : Set ℂ} {p : ℂ} {F : ℂ → ℂ} (hf : accessAt F K p) :
    ∀ V ∈ 𝓝 p, ∀ᶠ n in atTop,
      MapsTo (F ∘ (affChart (xs n) (ys n)).2.1) (closure trialDisk) V := by
  have h0 : (0 : ℂ) ∈ closure IGBlueprint.H := by
    rw [show closure IGBlueprint.H = {z : ℂ | 0 ≤ z.im} from Complex.closure_setOfPred_lt_im 0]
    simp
  have ht : Tendsto F (𝓝[closure IGBlueprint.H] (0 : ℂ)) (𝓝 p) := by
    have := (hf.2.1 0 h0).tendsto
    rwa [hf.1] at this
  intro V hV
  obtain ⟨W, hW, hWV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (ht hV)
  filter_upwards [ClosedFit hx hy hp hW] with n hn w hw
  exact hWV ⟨(hn hw).2, (hn hw).1⟩

end IGBlueprint.Lib.N27_1
