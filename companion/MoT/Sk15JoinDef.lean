import MoT.Sk15JoinA
import MoT.Sk15JoinC
import MoT.S15O1
import MoT.S15B2
import MoT.S15B3
import MoT.S15O3

/-! # Definitions and lemmas for `Sk15Join` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

open MoT.Anc

/-- **The two sides contain all components**: exactly the statement of `anc_15_text_pieces`. -/
theorem join_15_text_pieces : ∀ (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂),
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d, IsCut γ r d → ∀ i l h c, r i = Option.some (l, h, c) → ∀ U, IsComp (half \ (c 0).trace) U →
      ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U := by
  intro γ W₁ W₂ hγ h₁ h₂
  filter_upwards [ae_curves_wedge hγ h₁ h₂ (ae_geom hγ h₁ h₂)] with r hg d hd i l h c hi U hU
  exact pieces_unique hd hi (hg i l h c hi) hU

/-- **Theorem 15.4**: exactly the statement of `anc_15_4`. -/
theorem join_15_4 : ∀ (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂),
    HasLawOn (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r)) ((wedge γ W₁).prod (wedge γ W₂)) ∧
    CutMatches γ (cutWedge γ W₁ W₂) ∧
    Recovers (cutWedge γ W₁ W₂) (fun r => (sector γ 0 r, sector γ 1 r)) (beads γ) ∧
    (∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ d, IsCut γ r d →
      ∃ (ℓ : ℕ → ℝ → ℝ≥0∞) (p₀ : ℕ → ℝ≥0∞ → Sph), InterfaceClock γ r d ℓ ∧
        LenRealization γ (fun s => (d s).out) {i | (r i).isSome} (fun i => ℓ i 0) (fun i => ℓ i 1) (fun s => (d s).idx) p₀
          (fun s m => ((d s).piece m).F) ∧
        (∀ i l h c, r i = Option.some (l, h, c) → ∀ u ∈ unitInterval, p₀ i (ℓ i u) = (c 0).run u) ∧
        ∀ I a b t p G, LenRealization γ (fun s => (d s).out) I a b t p G →
          ∃ e : ℕ → ℕ, BijOn e I {i | (r i).isSome} ∧ (∀ s m, ((d s).out m).isSome → e (t s m) = (d s).idx m) ∧
            ∀ i ∈ I, a i = ℓ (e i) 0 ∧ b i = ℓ (e i) 1 ∧ ∃ x : ℝ, 0 < x ∧
              (∀ l h c, r (e i) = Option.some (l, h, c) → ∀ u ∈ unitInterval, p i (ℓ (e i) u) = dilation x ((c 0).run u)) ∧
              ∀ s m, ((d s).out m).isSome → t s m = i → EqOn (G s m) (dilation x ∘ ((d s).piece m).F) half) ∧
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = Option.some (l, h, c) →
      QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧
      qArea γ h (c 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) h ∧
      ∀ h' : HField, NegSobolev (1 / 8) h' →
        restrictField (win (H \ (c 0).finiteTrace)) h' = restrictField (win (H \ (c 0).finiteTrace)) h → h' = h := by
  intro γ W₁ W₂ hγ h₁ h₂
  obtain ⟨b1, b2, b3⟩ := n15_B1 hγ h₁ h₂
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  refine ⟨b1, b2, b3, ?_, ?_⟩
  · filter_upwards [ae_curves_wedge hγ h₁ h₂ (ae_geom hγ h₁ h₂), MoT.S15B2.interface_clock hγ h₁ h₂, ae_extends hγ h₁ h₂,
      ae_curves_wedge hγ h₁ h₂ (MoT.S15B3.conformal_off_chord hk (l := W₁ - 2) (r := W₂ - 2) (by linarith) (by linarith))] with r hg hB2 hB5 hB3 d hd
    obtain ⟨hr, hB2⟩ := hB2
    obtain ⟨ℓ, hℓ, ho, hD⟩ := hB2 d hd
    obtain ⟨p₀, h1, h2⟩ := sample hd hr hg hℓ ho
    refine ⟨ℓ, p₀, hℓ, h1, h2, fun I a b t p G hL => ?_⟩
    obtain ⟨τ, hτ⟩ := hB5 d hd ℓ hℓ I a b t p G hL
    exact realization_unique hd hg hB3 hℓ hD hL hτ
  · filter_upwards [b2, ae_fields_wedge ((MoT.S15O3.fields hγ).1 _ (add_pos h₁ h₂)), S15O1.cutWedge_field γ W₁ W₂ hγ h₁ h₂]
      with r h1 h2 h3 i l h c hi
    obtain ⟨⟨d, hd⟩, hm⟩ := h1
    have h4 := (hm d hd).lost i l h c hi
    exact ⟨h4.1, h4.2, h2 i l h c hi, h3 i l h c hi (h2 i l h c hi)⟩

end MoT.Sk15
