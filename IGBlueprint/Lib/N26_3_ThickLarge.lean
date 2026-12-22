import IGBlueprint.Lib.N26_3_ProperSample
import IGBlueprint.Lib.N26_3_ExitEscape

/-! 26.3: a thick proper domain has divergent capacities for every sampled ray. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem thick_large {Ω : Type} [MeasurableSpace Ω] (b : Background) (k : ℝ)
    (P : Measure Ω) (z : ℕ → ℂ) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → ℕ → Ray)
    (hd : denseList b.U z) (hs : SameField b k P z (fun _ => θ) h γ) (hu : b.U ≠ ⊤)
    (hb : thickBoundary b.U) :
    ∀ᵐ x ∂P, ∀ i, divergent b.U (geometries b.U z (γ x) i) := by
  rw [ae_all_iff]
  intro i
  have h1 := proper_sample hs.1 hs.2.1 hu (hs.2.2.2.2 i)
  obtain ⟨_, hE, _, hae⟩ := h1
  filter_upwards [hae] with x hx
  exact exit_escape hu (hd.1 ⟨i, rfl⟩) hb hE hx

end IGBlueprint.Lib.N26_3
