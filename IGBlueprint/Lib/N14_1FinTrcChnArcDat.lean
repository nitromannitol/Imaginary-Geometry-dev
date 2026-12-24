import IGBlueprint.Lib.N14_1FinTrcChnArcTwo
import IGBlueprint.Lib.N14_1FinTrcPok

/-!
# What the plane must give for the arcs

`ArcD s`: for each model and its box there are two disjoint cuts `β`, two functions `u`, `v` and a margin `σ₀`, so that `Frm` holds for the tests of the side `s`
with every distance `σ ≤ σ₀`. The cuts and the functions do not depend on `σ`, on the curves or on the words.
`arcsW_of : ArcD s → ArcsW s`, where `ArcsW` is `ArcsS` for a first chord with a way (`Way`; `ChainS` has this hypothesis), and `chainS_of_dat : ArcD s → ChainS s`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N14_1FinTrc
open IGBlueprint IGBlueprint.Lib.N14_1FinTst
open IGBlueprint.Lib.N14_1FinTrcFwd (Tfn)
open IGBlueprint.Lib.N9_3Fin (ext)

attribute [-instance] curveTopology

/-- **The plane part of the arcs**, for the side `s`. -/
def ArcD (s : Side) : Prop := ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
  ∃ (σ₀ E : ℝ) (β : Bool → ℝ → Sph) (u v : ℂ → ℝ), 0 < σ₀ ∧ Tfn u E ∧ Tfn v E ∧
    ∀ σ, 0 < σ → σ ≤ σ₀ → Frm s (inT s a θ (turn e γ) G σ) (outT s a θ (turn e γ) G σ) a β u v

/-- `ArcsS` with a way for the first chord. -/
def ArcsW (s : Side) : Prop := ∀ (L : ℕ) (B : ℝ), 0 < B →
  ∃ a₀ : ℝ, 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ θ, 0 < θ → θ < Real.pi / 8 → ∀ e γ, ModelIn a θ γ → ∀ G, Fits a θ G (turn e γ) →
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ, 0 < σ → σ ≤ σ₀ → ∃ (E B₁ ρ : ℝ) (u v : ℂ → ℝ), Tfn u E ∧ Tfn v E ∧ (∀ z, ‖fderiv ℝ v z‖ ≤ B₁) ∧
      (∀ z ∈ tsupport v, ‖z‖ ≤ ρ) ∧ (∀ p ∈ (outT s a θ (turn e γ) G σ).R, ext u p = 0) ∧ ∀ X Z d d',
        TwoS (OutS s) s (inT s a θ (turn e γ) G σ) a L B X Z d d' → ∀ c t c' t' ℓ ℓ',
          Aft d (outT s a θ (turn e γ) G σ).E c t ℓ → Aft d' (outT s a θ (turn e γ) G σ).E c' t' ℓ' →
          LowG (outT s a θ (turn e γ) G σ) ℓ → LowG (outT s a θ (turn e γ) G σ) ℓ' →
          crs (outT s a θ (turn e γ) G σ).E ℓ = crs (outT s a θ (turn e γ) G σ).E ℓ' → Way (outT s a θ (turn e γ) G σ) (d.after c t) →
            ∃ q q', Poks L B (d.after c t) q u v ∧ Poks L B (d'.after c' t') q' u v ∧ Match (d.after c t) (d'.after c' t') q q'

theorem arcsW_of {s : Side} (h : ArcD s) : ArcsW s := by
  intro L B _
  obtain ⟨a₀, b0, h⟩ := h
  refine ⟨a₀, b0, fun a ha θ i0 i1 e γ hγ G hG => ?_⟩
  obtain ⟨σ₀, E, β, u, v, s0, tu, tv, hf⟩ := h a ha θ i0 i1 e γ hγ G hG
  refine ⟨σ₀, s0, fun σ j0 j1 => ?_⟩
  obtain ⟨B₁, ρ, v1, v2⟩ := N14_1FinTrc.Tfn.bounds tv
  have hf := hf σ j0 j1
  have o1 : (lftT a σ (turn e γ) G).ok := lftT_ok hG
  have o2 := rayT_ok a i0 i1
  refine ⟨E, B₁, ρ, u, v, tu, tv, v1, v2, hf.uR, fun X Z d d' hT c t c' t' ℓ ℓ' hA hA' hℓ hℓ' hcr hw => ?_⟩
  cases s
  · exact arcs_two tu.cont hf o2 o1 hT hA hA' hℓ hℓ' hcr hw
  · exact arcs_two tu.cont hf o1 o2 hT hA hA' hℓ hℓ' hcr hw

/-- **The chain of cuts from the plane part.** -/
theorem chainS_of_dat {s : Side} (h : ArcD s) : ChainS s := by
  obtain ⟨K, -, h1⟩ := N14_1FinTrcPok.pocketK
  intro L B hB
  obtain ⟨a₀, b0, h⟩ := arcsW_of h L B hB
  refine ⟨L, B, hB, a₀, b0, fun a ha θ i0 i1 e γ hγ G hG => ?_⟩
  obtain ⟨σ₀, s0, h⟩ := h a ha θ i0 i1 e γ hγ G hG
  refine ⟨σ₀, s0, fun σ j0 j1 => ?_⟩
  obtain ⟨E, B₁, ρ, u, v, tu, tv, v1, v2, hu, h⟩ := h σ j0 j1
  refine ⟨K * E, B₁, ρ, fun X Z d d' hT c t c' t' ℓ ℓ' hA hA' hℓ hℓ' hcr hw => ?_⟩
  obtain ⟨q, q', p, p', hm⟩ := h X Z d d' hT c t c' t' ℓ ℓ' hA hA' hℓ hℓ' hcr hw
  obtain ⟨x, φ, φ', r, r', w⟩ := N14_1FinTrcLst.lastS L B E _ _ q q' u v hB tu p p' hm (way0_of hw p.good hu)
  obtain ⟨b, e1, l1, l2⟩ := h1 L B E B₁ ρ _ _ q u v x φ hB tu tv v1 v2 hu p r w
  obtain ⟨b', e2, l3, l4⟩ := h1 L B E B₁ ρ _ _ q' u v x φ' hB tu tv v1 v2 hu p' r' w
  exact ⟨b, x, b', e1, r.ends p.ends, e2, l1, l2, l4.symm, l3.symm⟩

end IGBlueprint.Lib.N14_1FinTrc
