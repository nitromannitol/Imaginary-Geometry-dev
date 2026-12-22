import IGBlueprint.Lib.N25_6GroundedRepresentative
import IGBlueprint.Lib.N25_6TerminalMatchBanks
import IGBlueprint.Lib.N22_1SeamPlateau

/-! 27.1: escape at the base point persists to nearby real points. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6
open scoped N25Bank

def realEscape (A : Window) (f : ℂ → ℂ) (c : ℝ) : Prop :=
  ∀ᶠ t : ℝ in 𝓝 c, ∃ p ∉ points A, Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 p)

theorem BaseEscape {f : ℂ → ℂ} {c : ℝ} {A : Window} (he : realEscape A f c) :
    ∀ᶠ x : ℝ in 𝓝 0, ∀ L ⊆ points A, IsCompact L →
      ∀ᶠ z in 𝓝[IGBlueprint.H] (x : ℂ), f (z+c) ∉ L := by

  have ht : Tendsto (fun x : ℝ => x + c) (𝓝 0) (𝓝 c) :=
    (by fun_prop : Continuous fun x : ℝ => x + c).tendsto' 0 c (zero_add c)
  filter_upwards [ht.eventually he] with x ⟨p, hp, hlim⟩ L hL hLc
  have htr : Tendsto (fun z : ℂ => z + c) (𝓝[IGBlueprint.H] (x : ℂ))
      (𝓝[IGBlueprint.H] ((x+c : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun z : ℂ => z + c) (𝓝 (x : ℂ)) (𝓝 ((x+c : ℝ) : ℂ)) :=
        (by fun_prop : Continuous fun z : ℂ => z + c).tendsto' _ _ (by push_cast; rfl)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      show 0 < (z + (c : ℂ)).im
      rw [Complex.add_im, Complex.ofReal_im, add_zero]
      exact hz
  have hpL : p ∉ L := fun h => hp (hL h)
  exact (hlim.comp htr).eventually (hLc.isClosed.isOpen_compl.mem_nhds hpL)

end IGBlueprint.Lib.N27_1
