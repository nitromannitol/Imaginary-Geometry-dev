import IGBlueprint.Lib.N25_6GroundedRepresentative
import IGBlueprint.Lib.N25_6TerminalMatchBanks
import IGBlueprint.Lib.N22_1SeamPlateau
import IGBlueprint.Lib.N27_1_LocalOdd
import IGBlueprint.Lib.N27_1_CutPlateau

/-! 27.1: both grounded boundary limits of the conditional mean. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6
open scoped N25Bank

theorem BothGrounded {U A : Window} {b : PlaneRay} {s : ℝ} {p : Seed} {m : ℂ → ℝ}
    (hU : Greenian U) (hm : Harmonic (points U) m) (hA : points A = points U \ b.trace s)
    (hK : IsCompact (b.trace s)) (hKU : b.trace s ⊆ points U)
    {M : Fld U} (hM : b.grounded p m s M)
    {f : ℂ → ℂ} {y : ℝ} (hd : DifferentiableOn ℂ f IGBlueprint.H)
    (hi : InjOn f IGBlueprint.H) (hf : MapsTo f IGBlueprint.H (points A))
    (h0 : realEscape A f 0) (hy : realEscape A f y)
    {u v : ℂ} (hu : u ∈ b.trace s) (hv : v ∉ points U)
    (hfu : Tendsto f (𝓝[IGBlueprint.H] (0 : ℂ)) (𝓝 u))
    (hfv : Tendsto f (𝓝[IGBlueprint.H] (y : ℂ)) (𝓝 v)) :
    ∃ g : ℂ → ℝ, Harmonic (points A) g ∧ Represents M (points A) g ∧
      (∀ᶠ t : ℝ in 𝓝 0, Tendsto (fun z => g (f z) - b.mean p s (f z))
        (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0)) ∧
      (∀ᶠ t : ℝ in 𝓝 y, Tendsto (fun z => g (f z) - m (f z))
        (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 0)) := by

  obtain ⟨ψ, hψ, h1, h0'⟩ := CutPlateau hK hKU
  have hAU : A ≤ U := by
    show points A ⊆ points U
    rw [hA]
    exact diff_subset
  obtain ⟨g, hg, hrep, hodd1, hodd0⟩ :=
    grounded_common_banks p s hU.1 hU.2 hAU hA hm hK hKU hψ hM
  refine ⟨g, hg, hrep, ?_, ?_⟩
  · have hz : ∀ᶠ w in 𝓝[IGBlueprint.H] ((0 : ℝ) : ℂ), ψ (f w) = 1 := by
      have := hfu.eventually (h1 u hu)
      simpa only [Complex.ofReal_zero] using this
    exact LocalOdd hd hi hf h0 hz (fun hb hv' => hodd1 hb hv')
  · have hz : ∀ᶠ w in 𝓝[IGBlueprint.H] (y : ℂ), ψ (f w) = 0 := hfv.eventually (h0' v hv)
    exact LocalOdd hd hi hf hy hz (fun hb hv' => hodd0 hb hv')

end IGBlueprint.Lib.N27_1
